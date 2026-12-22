import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
from diagram_ids import DiagramParser


class DiagramTests(unittest.TestCase):
    def test_other_figures_do_not_share_the_diagram_namespace(self):
        DiagramParser().feed('<figure><svg><title id="other">Other</title></svg></figure>')

    def test_legacy_alias_only_outside_svg(self):
        figure = '<figure class="pl-figure" data-diagram="ch01-syntax">'
        alias = '<span id="ch01-syn-arrow"></span>'
        svg = '<svg><foreignObject><span id="{}"></span></foreignObject></svg>'
        DiagramParser().feed(figure + alias + svg.format("ch01-syntax-text") + "</figure>")
        for invalid in [
            svg.format("unscoped"), svg.format("ch01-syn-arrow"),
            '<span id="unscoped"></span>', '<svg><svg></svg>' + alias + '</svg>',
            '<svg><marker/></svg>',
        ]:
            with self.subTest(invalid=invalid), self.assertRaises(AssertionError):
                DiagramParser().feed(figure + invalid + "</figure>")
        with self.assertRaises(AssertionError):
            DiagramParser().feed(figure.replace("ch01-syntax", "ch01-syntax-2") + alias + "</figure>")
