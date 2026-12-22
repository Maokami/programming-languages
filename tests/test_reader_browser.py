import io
import json
import unittest
from unittest.mock import Mock, patch

from scripts import check_reader_browser as reader


class DevToolsTests(unittest.TestCase):
    def setUp(self):
        self.browser = Mock(stdin=io.BytesIO())
        self.pipe = reader.DevToolsPipe(self.browser)

    def requests(self):
        return [json.loads(chunk) for chunk in self.browser.stdin.getvalue().split(b'\0') if chunk]

    @patch.object(reader, 'sleep')
    def test_create_timeout_retries_once_and_ignores_late_reply(self, sleep):
        replies = [
            {'id': 1, 'result': {'targetId': 'late'}},
            {'id': 2, 'result': {'targetId': 'new'}},
            {'id': 3, 'result': {'sessionId': 'session'}},
            {'id': 4, 'result': {}},
            {'id': 5, 'result': {}},
        ]
        data = b''.join(json.dumps(reply).encode() + b'\0' for reply in replies)
        with patch.object(reader, 'select', side_effect=[([], [], []), ([1], [], [])]), \
                patch.object(reader.os, 'read', return_value=data):
            self.pipe.open_page('http://localhost/', 390, 844)
        sleep.assert_called_once_with(0.5)
        sent = self.requests()
        self.assertEqual([r['method'] for r in sent], [
            'Target.createTarget', 'Target.createTarget', 'Target.attachToTarget',
            'Emulation.setDeviceMetricsOverride', 'Page.navigate',
        ])
        self.assertEqual(sent[2]['params']['targetId'], 'new')
        self.assertEqual(sent[-1]['sessionId'], 'session')

    @patch.object(reader, 'sleep')
    def test_repeated_timeout_stops(self, sleep):
        with patch.object(reader, 'select', return_value=([], [], [])), \
                self.assertRaisesRegex(RuntimeError, 'Chrome did not respond to Target.createTarget'):
            self.pipe.open_page('http://localhost/', 390, 844)
        sleep.assert_called_once_with(0.5)
        self.assertEqual([r['id'] for r in self.requests()], [1, 2])

    def test_other_errors_do_not_retry(self):
        for reply, message, count in [
            (b'', 'closed the DevTools pipe', 1),
            (b'{"id":1,"error":"invalid"}\0', 'invalid', 1),
            (b'{"id":1,"result":{"targetId":"first"}}\0', 'did not respond to Target.attachToTarget', 2),
        ]:
            with self.subTest(message=message):
                browser = Mock(stdin=io.BytesIO())
                with patch.object(reader, 'select', side_effect=[([1], [], []), ([], [], [])]), \
                        patch.object(reader.os, 'read', return_value=reply), \
                        self.assertRaisesRegex(RuntimeError, message):
                    reader.DevToolsPipe(browser).open_page('http://localhost/', 390, 844)
                self.assertEqual(browser.stdin.getvalue().count(b'\0'), count)
