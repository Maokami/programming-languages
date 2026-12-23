"""Add addressable passages to Verso's chapter HTML, before adding reader controls."""
from functools import lru_cache
import hashlib
from html import unescape
import json
from pathlib import Path
import re

# Verso emits paragraphs and code listings as complete p/pre elements.
ELEMENT = re.compile(r'<h[1-3]\b[^>]*\bid="(?P<section>[^"]+)"[^>]*>|'
                     r'<(?P<tag>p|pre)(?P<attrs>\s[^>]*|)>(?P<body>.*?)</(?P=tag)>', re.S)
LABEL = re.compile(r'<strong>\s*(Definition|Lemma|Theorem|Proposition|Corollary|Example|Exercise)'
                   r'\s+((?:A\.)?\d+(?:\.\d+)+)\b')
ANCHOR_CHAPTER = re.compile(r'^(?:ch(\d\d)|app-(a[1-7]))(?:-|$)')
RESULT_KEY = re.compile(r'(-p-(?:definition|lemma|theorem|proposition|corollary|example|exercise)-)([^-]+)-(\d+.*)$')

# Keep previously shared Chapter 1 links attached to the same result after
# reordering and unifying Chapter 1's counter. The proof-status list uses the same keys.
CH01_PUBLISHED_KEYS = {
    'example-1-4': 'example-1-1',
    'example-1-6': 'example-1-2',
    'theorem-1-7': 'theorem-1-3',
    'corollary-1-8': 'corollary-1-4',
    'definition-1-9': 'definition-1-4',
    'lemma-1-10': 'lemma-1-1',
    'corollary-1-11': 'corollary-1-2',
}

# Disambiguate new results whose natural section+number ID was already published
# for a different historical result that moved elsewhere.
DISAMBIGUATED_ANCHORS = {
    'ch08-s2-p-lemma-8-2': 'ch08-s2-p-lemma-8-2-cases',
    'ch08-notes-p-lemma-8-2': 'ch08-notes-p-lemma-8-2-cases',
    'ch10-s3-p-definition-10-5': 'ch10-s3-p-definition-10-5-triple',
    'ch11-s1-p-definition-11-1': 'ch11-s1-p-definition-11-1-guard',
    'ch11-s2-p-definition-11-2': 'ch11-s2-p-definition-11-2-invariant',
    'ch17-s3-p-theorem-17-8': 'ch17-s3-p-theorem-17-8-preservation',
    'ch17-notes-p-theorem-17-8': 'ch17-notes-p-theorem-17-8-preservation',
    'ch18-notes-p-lemma-18-4': 'ch18-notes-p-lemma-18-4-scoping',
    'ch23-s3-p-proposition-23-4': 'ch23-s3-p-proposition-23-4-letpoly',
    'ch23-notes-p-proposition-23-4': 'ch23-notes-p-proposition-23-4-letpoly',
    'ch23-notes-p-theorem-23-3': 'ch23-notes-p-theorem-23-3-let',
    'ch29-notes-p-theorem-29-3': 'ch29-notes-p-theorem-29-3-preservation',
    'ch30-s3-p-theorem-30-6': 'ch30-s3-p-theorem-30-6-fundamental',
    'ch30-notes-p-theorem-30-6': 'ch30-notes-p-theorem-30-6-fundamental',
    'ch35-notes-p-theorem-35-2': 'ch35-notes-p-theorem-35-2-adequacy',
}

# Historical 38-chapter (pre-Phase 3-B) slug ->
#   (target_slug, old_prefix, new_prefix, old_num, new_num, retired).
# Chapters 13..37 were reused for new/renumbered chapters; only chapter 38 remains retired.
HISTORICAL_CHAPTER_REDIRECTS = {
    'chapter-13': ('chapter-32', 'ch13', 'ch32', '13', '32', False),
    'chapter-14': ('appendix-a1', 'ch14', 'app-a1', '14', 'a-1', False),
    'chapter-15': ('appendix-a2', 'ch15', 'app-a2', '15', 'a-2', False),
    'chapter-16': ('appendix-a3', 'ch16', 'app-a3', '16', 'a-3', False),
    'chapter-17': ('appendix-a4', 'ch17', 'app-a4', '17', 'a-4', False),
    'chapter-18': ('appendix-a5', 'ch18', 'app-a5', '18', 'a-5', False),
    'chapter-19': ('appendix-a6', 'ch19', 'app-a6', '19', 'a-6', False),
    'chapter-20': ('appendix-a7', 'ch20', 'app-a7', '20', 'a-7', False),
    'chapter-21': ('chapter-13', 'ch21', 'ch13', '21', '13', False),
    'chapter-22': ('chapter-14', 'ch22', 'ch14', '22', '14', False),
    'chapter-23': ('chapter-15', 'ch23', 'ch15', '23', '15', False),
    'chapter-24': ('chapter-17', 'ch24', 'ch17', '24', '17', False),
    'chapter-25': ('chapter-18', 'ch25', 'ch18', '25', '18', False),
    'chapter-26': ('chapter-19', 'ch26', 'ch19', '26', '19', False),
    'chapter-27': ('chapter-20', 'ch27', 'ch20', '27', '20', False),
    'chapter-28': ('chapter-22', 'ch28', 'ch22', '28', '22', False),
    'chapter-29': ('chapter-23', 'ch29', 'ch23', '29', '23', False),
    'chapter-30': ('chapter-25', 'ch30', 'ch25', '30', '25', False),
    'chapter-31': ('chapter-26', 'ch31', 'ch26', '31', '26', False),
    'chapter-32': ('chapter-29', 'ch32', 'ch29', '32', '29', False),
    'chapter-33': ('chapter-31', 'ch33', 'ch31', '33', '31', False),
    'chapter-34': ('chapter-33', 'ch34', 'ch33', '34', '33', False),
    'chapter-35': ('chapter-34', 'ch35', 'ch34', '35', '34', False),
    'chapter-36': ('chapter-35', 'ch36', 'ch35', '36', '35', False),
    'chapter-37': ('chapter-36', 'ch37', 'ch36', '37', '36', False),
    'chapter-38': ('chapter-37', 'ch38', 'ch37', '38', '37', True),
}

RETIRED_CHAPTER_REDIRECTS = {
    slug: entry for slug, entry in HISTORICAL_CHAPTER_REDIRECTS.items() if entry[5]
}

# Keep previously published anchors in Chapters 2, 3, 7-13, 26, and Appendix A
# pointing to the same result after renumbering, while letting new links use the current ID.
PUBLISHED_ALIASES = {
    'ch04-interleaving-p-8b3096a71f62': ('ch04-interleaving-p-5323b7782f38',),
    'ch04-notes-p-9e0cec884b9d': (
        'ch04-s5',
        'ch04-s5-p-354f64cc7956',
        'ch04-s5-p-a764625c2775',
        'ch04-s5-p-ca282014c556',
        'ch04-s5-p-fdf6f7a58ad5',
    ),
    'ch04-p-3c83f6bd5a2d': ('ch04-p-d6dc9c000cf9',),
    'ch04-p-a67b906070e5': ('ch04-p-b5c160b5d405',),
    'ch04-s1-p-definition-4-1': (
        'ch04-p-1efe5c24c274',
        'ch04-p-95da7ad25dd4',
    ),
    'ch04-s3-p-cdd0a6f54d49': ('ch04-s3-p-d968db1ce928',),
    'ch05-notes-p-4621f8e82f42': (
        'ch05-s8',
        'ch05-s8-p-216297c319c0',
        'ch05-s8-p-58dfa85316a2',
        'ch05-s8-p-6e67705b3416',
        'ch05-s8-p-eb435731d9e9',
    ),
    'ch05-p-46282bfe4fe5': ('ch05-p-865078aaba32',),
    'ch05-p-c4c7d7df4d38': ('ch05-p-4c9529e4de60',),
    'ch05-s1-p-d1010c162aa1': (
        'ch05-s1-p-cb4a0d712f48',
        'ch05-s1-p-d94c8f70ea67',
    ),
    'ch05-s2-p-example-5-4': (
        'ch05-s2-p-017e3e386219-2',
        'ch05-s2-p-0d608d98ebc6',
        'ch05-s2-p-14d328a22c29',
        'ch05-s2-p-1b32e74157af',
        'ch05-s2-p-3551a9c1169d',
        'ch05-s2-p-404611caeca6',
        'ch05-s2-p-57f849cd1ea4',
        'ch05-s2-p-6289b907773c',
        'ch05-s2-p-791a08000891',
        'ch05-s2-p-7b6dad31fb6e',
        'ch05-s2-p-8f1cd2f209e9',
        'ch05-s2-p-90f753297168',
        'ch05-s2-p-a1d00023a6b0',
        'ch05-s2-p-b74bacc28b4a',
        'ch05-s2-p-c6c1cfd6f3d3',
        'ch05-s2-p-e5fc887fff57',
        'ch05-s2-p-eae222fcb25b',
    ),
    'ch05-s6-p-4d8247098ec7': ('ch05-s6-p-3634f16a739b',),
    'ch07-notes-p-d15a4d496fb9': (
        'ch07-s8',
        'ch07-s8-p-1be2626cb814',
        'ch07-s8-p-587fbfd626c8',
        'ch07-s8-p-9e69830ecf88',
        'ch07-s8-p-e95d8d59e6d0',
    ),
    'ch07-p-1fbc6a14874c': ('ch07-p-353024fb6995',),
    'ch07-p-3de140e7ae80': ('ch07-p-90f99da14f72',),
    'ch07-p-45fa4e896d8b': ('ch07-p-160e5d0fbddd',),
    'ch07-p-7416b9519834': ('ch07-p-77637fc5f1f4',),
    'ch07-s2-p-36e1195ab648': ('ch07-s2-p-6933cdb31e64',),
    'ch07-s4-p-8d78f8a59713': ('ch07-s4-p-e775752489c3',),
    'ch07-s4-p-f2145a28f9fd': (
        'ch07-s4-p-0d608d98ebc6-2',
        'ch07-s4-p-28274056dded',
        'ch07-s4-p-3b0a47188a23',
        'ch07-s4-p-3e3728881697',
        'ch07-s4-p-63a1c8ca6ccd',
        'ch07-s4-p-7603cdb80e72',
        'ch07-s4-p-7d0a93a7bd93',
        'ch07-s4-p-a18e2faafdcf',
        'ch07-s4-p-c36d819e7bc6',
        'ch07-s4-p-cef635e919ee',
        'ch07-s4-p-dc5f74c48bb8',
        'ch07-s4-p-f252e6492181',
        'ch07-s4-p-f3805007afee',
    ),
    'ch07-s6-p-84f572514751': ('ch07-s6-p-fb70e1ea3ad0',),
    'ch08-notes-p-2e6204184682': (
        'ch08-s9',
        'ch08-s9-p-3ce1d83f078d',
        'ch08-s9-p-4c30254ce406',
        'ch08-s9-p-61c08f69afc4',
        'ch08-s9-p-d8cf770c3e43',
    ),
    'ch08-p-77bba678433a': ('ch08-p-33999fae988b', 'ch08-p-3bfb8a6232af'),
    'ch08-p-91f83ef95718': ('ch08-p-cf571fcb4e8c',),
    'ch08-s5-p-ccf5a5ca3c5c': ('ch08-s5-p-cdc89451fbb6',),
    'ch08-s6-p-259a9c771bcb': ('ch08-s6-p-34a3cd121b84',),
    'ch08-s7-p-7df62997a6b3': ('ch08-s7-p-45fa29639e22',),
    'ch08-s7-p-962a2534651c': ('ch08-s7-p-41ecd9945d04',),
    'ch11-notes-p-70d26dffd6a7': (
        'ch11-s10',
        'ch11-s10-p-647b2dfc6f9b',
        'ch11-s10-p-87b2eb632804',
        'ch11-s10-p-92af83e09712',
        'ch11-s10-p-c106f0602278',
    ),
    'ch11-p-2badde17e4fe': ('ch11-p-d2c1ef94d518',),
    'ch11-p-78bdbf25c69d': ('ch11-p-91b1edd7b732',),
    'ch11-s1-p-e652fda8d2db': (
        'ch11-s1-p-09b81205f5be',
        'ch11-s1-p-8ecf1c474162',
        'ch11-s1-p-98c835f05046',
        'ch11-s1-p-9e01c1377406',
        'ch11-s1-p-ae250fc33a2e',
        'ch11-s1-p-e0acb1f02b58',
    ),
    'ch11-s7-p-9e97fdaa8b3d': ('ch11-s7-p-92f7f71732b5',),
    'ch12-notes-p-bd55e4c842d1': (
        'ch12-s10',
        'ch12-s10-p-160af14dbb55',
        'ch12-s10-p-35eca481373a',
        'ch12-s10-p-6044c3514f41',
        'ch12-s10-p-9d75060a8e58',
    ),
    'ch12-p-6bb2da99f658': ('ch12-p-0dc66bb51889',),
    'ch12-p-812f8a0babaf': ('ch12-p-86e3ac685c53',),
    'ch12-s8-p-b4c357d25ff5': ('ch12-s8-p-799c12e127b6',),
    'ch13-notes-p-eef758f3abf3': (
        'ch13-s8',
        'ch13-s8-p-172d24e668c4',
        'ch13-s8-p-4235a8cc0a54',
        'ch13-s8-p-470596b56232',
        'ch13-s8-p-64a830755341',
    ),
    'ch13-p-602dea3540dd': ('ch13-p-9abbd90465c9',),
    'ch13-p-6d4098eabde6': ('ch13-p-f1558d21c537',),
    'ch13-p-f9cf3d405b27': ('ch13-p-9b298baebc18',),
    'ch13-s1-p-57293bf58b56': ('ch13-s1-p-ab9ef6aa595e',),
    'ch13-s5-p-aa077ef82223': (
        'ch13-s5-p-051f01f095a2',
        'ch13-s5-p-282e60205517',
        'ch13-s5-p-3f256d9a7996',
        'ch13-s5-p-418991f52a86',
        'ch13-s5-p-437d1aa26348',
        'ch13-s5-p-45a26f77772c',
        'ch13-s5-p-68417a151f71',
        'ch13-s5-p-72d36f17532e',
        'ch13-s5-p-a4685120d8c7',
        'ch13-s5-p-bb0bcaf84997',
        'ch13-s5-p-c71cedc6c720',
        'ch13-s5-p-cf9c5ca7ba42',
        'ch13-s5-p-d62b4a0de1f1',
        'ch13-s5-p-e0a5ffd67815',
    ),
    'ch13-s5-p-c2deb7310d7f': ('ch13-s5-p-db45a753a8f8',),
    'ch13-s5-p-f7518949808b': ('ch13-s5-p-58195d29e5b4',),
    'ch13-s6-p-b1ce59ad4ce3': (
        'ch13-p-3728929af2cc',
        'ch13-s6-p-156da24367e0',
        'ch13-s6-p-299a8675c45d',
        'ch13-s6-p-2ef8dd99c6df',
        'ch13-s6-p-45fff6eebfc6',
        'ch13-s6-p-4ed41e6a454c',
        'ch13-s6-p-67ae4a9022e8',
        'ch13-s6-p-87a3f446711a',
        'ch13-s6-p-98b815e9f669',
        'ch13-s6-p-9ebccfc85b43',
        'ch13-s6-p-a204bc28e37f',
        'ch13-s6-p-b4e294a6b52f',
        'ch13-s6-p-ca824f23ab55',
        'ch13-s6-p-dcac69f9fbe4',
        'ch13-s6-p-e2dc3123c36a',
        'ch13-s6-p-e4fd1e2b08a9',
        'ch13-s6-p-ece0252f6e8f',
        'ch13-s6-p-f57c1b93d2bf',
    ),
    # Preserve addresses for the seminar schedule revisions.
    'ch16-s10-p-abce99a73486': ('ch16-s10-p-7572788976dd',),
    'ch21-seminar-p-b44abe4e82d7': ('ch21-seminar-p-978e1f75eda8',),
    'ch21-seminar-p-49f97c7a8913': ('ch21-seminar-p-c8705ae4e89e',),
    'ch21-seminar-p-e1d80e10e636': ('ch21-seminar-p-40c4871a0bf1',),
    'ch02-s2-p-definition-2-3': ('ch02-s2-p-definition-2-1',),
    'ch02-s3-p-lemma-2-6': ('ch02-s3-p-proposition-2-2',),
    'ch02-notes-p-lemma-2-6': ('ch02-notes-p-proposition-2-2',),
    'ch03-inversion-p-lemma-3-4': ('ch03-s2-p-lemma-3-1',),
    'ch03-notes-p-lemma-3-4': ('ch03-notes-p-lemma-3-1',),
    'ch03-s2-p-theorem-3-7': ('ch03-s2-p-theorem-3-2',),
    'ch03-notes-p-theorem-3-7': ('ch03-notes-p-theorem-3-2',),
    'ch07-s2-p-definition-7-5': ('ch07-s2-p-definition-7-3',),
    'ch07-s2-p-definition-7-6': ('ch07-s2-p-definition-7-4',),
    'ch07-s3-p-theorem-7-8': ('ch07-s3-p-theorem-7-5',),
    'ch07-notes-p-theorem-7-8': ('ch07-notes-p-theorem-7-5',),
    'ch07-s3-p-corollary-7-9': ('ch07-s3-p-corollary-7-6',),
    'ch07-notes-p-corollary-7-9': ('ch07-notes-p-corollary-7-6',),
    'ch07-s4-p-definition-7-10': ('ch07-s4-p-definition-7-7',),
    'ch07-s4-p-lemma-7-14': ('ch07-s4-p-proposition-7-8',),
    'ch07-notes-p-lemma-7-14': ('ch07-notes-p-proposition-7-8',),
    'ch07-s5-p-definition-7-15': ('ch07-s4-p-definition-7-9',),
    'ch07-s5-p-lemma-7-17': ('ch07-s4-p-lemma-7-10',),
    'ch07-notes-p-lemma-7-17': ('ch07-notes-p-lemma-7-10',),
    'ch07-s5-p-theorem-7-19': ('ch07-s4-p-proposition-7-11',),
    'ch07-notes-p-theorem-7-19': ('ch07-notes-p-proposition-7-11',),
    'ch08-s2-p-definition-8-1': ('ch08-s1-p-definition-8-1',),
    'ch08-s4-p-lemma-8-7': ('ch08-s2-p-lemma-8-2',),
    'ch08-notes-p-lemma-8-7': ('ch08-notes-p-lemma-8-2',),
    'ch08-s4-p-lemma-8-8': ('ch08-s2-p-lemma-8-3',),
    'ch08-notes-p-lemma-8-8': ('ch08-notes-p-lemma-8-3',),
    'ch08-s4-p-definition-8-9': ('ch08-s2-p-definition-8-4',),
    'ch08-s5-p-theorem-8-13': ('ch08-s3-p-theorem-8-5',),
    'ch08-notes-p-theorem-8-13': ('ch08-notes-p-theorem-8-5',),
    'ch09-s2-p-lemma-9-4': ('ch09-s1-p-lemma-9-1',),
    'ch09-notes-p-lemma-9-4': ('ch09-notes-p-lemma-9-1',),
    'ch09-s3-p-theorem-9-6': ('ch09-s1-p-theorem-9-2',),
    'ch09-notes-p-theorem-9-6': ('ch09-notes-p-theorem-9-2',),
    'ch09-s6-p-corollary-9-7': ('ch09-s4-p-corollary-9-3',),
    'ch09-notes-p-corollary-9-7': ('ch09-notes-p-corollary-9-3',),
    'ch10-s2-p-definition-10-1': ('ch10-s1-p-definition-10-1',),
    'ch10-s2-p-example-10-2': ('ch10-s1-p-example-10-2',),
    'ch10-s2-p-lemma-10-3': ('ch10-s1-p-lemma-10-3',),
    'ch10-s3-p-definition-10-4': ('ch10-s2-p-definition-10-4',),
    'ch10-s4-p-definition-10-8': ('ch10-s3-p-definition-10-5',),
    'ch10-s4-p-lemma-10-9': ('ch10-s3-p-lemma-10-6',),
    'ch10-notes-p-lemma-10-9': ('ch10-notes-p-lemma-10-6',),
    'ch10-s4-p-theorem-10-10': ('ch10-s3-p-theorem-10-7',),
    'ch10-notes-p-theorem-10-10': ('ch10-notes-p-theorem-10-7',),
    'ch10-s4-p-lemma-10-11': ('ch10-s3-p-proposition-10-8',),
    'ch10-notes-p-lemma-10-11': ('ch10-notes-p-proposition-10-8',),
    'ch10-s5-p-lemma-10-12': ('ch10-s4-p-proposition-10-9',),
    'ch10-notes-p-lemma-10-12': ('ch10-notes-p-proposition-10-9',),
    'ch11-s2-p-definition-11-2-invariant': ('ch11-s1-p-definition-11-1',),
    'ch11-s3-p-definition-11-4': ('ch11-s2-p-definition-11-2',),
    'ch11-s4-p-theorem-11-6': ('ch11-s3-p-theorem-11-3',),
    'ch11-notes-p-theorem-11-6': ('ch11-notes-p-theorem-11-3',),
    'ch12-s2-p-definition-12-1': ('ch12-s1-p-definition-12-1',),
    'ch12-s3-p-definition-12-4': ('ch12-s2-p-definition-12-2',),
    'ch12-s5-p-theorem-12-7': ('ch12-s3-p-theorem-12-3',),
    'ch12-notes-p-theorem-12-7': ('ch12-notes-p-theorem-12-3',),
    # New Chapter 13 absorbs old Chapter 21 (Part 1 conclusion) historical anchors.
    'ch13-s2-p-theorem-13-2': ('ch21-s1-p-theorem-5-8', 'ch21-s1-p-theorem-6-2'),
    'ch13-notes-p-theorem-13-2': ('ch21-notes-p-theorem-5-8', 'ch21-notes-p-theorem-6-2'),
    'ch13-s2-p-theorem-13-3': ('ch21-s1-p-theorem-9-6', 'ch21-s1-p-theorem-10-2', 'ch21-s1-p-theorem-9-2'),
    'ch13-notes-p-theorem-13-3': ('ch21-notes-p-theorem-9-6', 'ch21-notes-p-theorem-10-2', 'ch21-notes-p-theorem-9-2'),
    'ch13-s5-p-theorem-13-11': ('ch21-s1-p-theorem-16-2',),
    'ch13-notes-p-theorem-13-11': ('ch21-notes-p-theorem-16-2',),
    'ch13-s5-p-theorem-13-16': ('ch21-s1-p-theorem-20-2',),
    'ch13-notes-p-theorem-13-16': ('ch21-notes-p-theorem-20-2',),
    # Chapter 14 (v2.0 unified counter; preserves Phase 3-B Ch. 14 and old Ch. 22 aliases
    # while leaving ch14-*-p-corollary-14-4 free to redirect to Appendix A.1).
    'ch14-s3-p-theorem-14-10': ('ch14-s3-p-theorem-14-3',),
    'ch14-notes-p-theorem-14-10': ('ch14-notes-p-theorem-14-3',),
    'ch14-s3-p-corollary-14-12': ('ch22-s3-p-corollary-22-4', 'ch14-s3-p-corollary-14-4-closed'),
    'ch14-notes-p-corollary-14-12': ('ch22-notes-p-corollary-22-4', 'ch14-notes-p-corollary-14-4-closed'),
    # Chapter 15 (v2.0 unified counter; preserves Phase 3-B Ch. 15 and old Ch. 23 aliases).
    'ch15-s3-p-theorem-15-8': ('ch23-s2-p-theorem-23-1', 'ch15-s2-p-theorem-15-1'),
    'ch15-notes-p-theorem-15-8': ('ch23-notes-p-theorem-23-1', 'ch15-notes-p-theorem-15-1'),
    'ch15-s4-p-theorem-15-11': ('ch23-s3-p-proposition-23-4', 'ch15-s3-p-proposition-15-4'),
    'ch15-notes-p-theorem-15-11': ('ch23-notes-p-proposition-23-4', 'ch15-notes-p-proposition-15-4'),
    # Chapters 17–20 (v2.0 unified counter; preserves ALL 32-ch Ch. 17–20 result/Sources IDs
    # and non-colliding 38-ch Ch. 24–27 aliases while leaving ch17-*-p-theorem-17-8,
    # ch18-*-p-theorem-18-4, ch19-*-p-theorem-19-6, ch20-*-p-theorem-20-2 free for Appendix A.4–A.7).
    'ch17-s2-p-lemma-17-5': ('ch17-s2-p-lemma-17-1',),
    'ch17-notes-p-lemma-17-5': ('ch17-notes-p-lemma-17-1',),
    'ch17-s2-p-lemma-17-6': ('ch17-s2-p-lemma-17-2',),
    'ch17-notes-p-lemma-17-6': ('ch17-notes-p-lemma-17-2',),
    'ch17-s3-p-theorem-17-7': ('ch17-s3-p-theorem-17-3', 'ch24-s3-p-theorem-24-3'),
    'ch17-notes-p-theorem-17-7': ('ch17-notes-p-theorem-17-3', 'ch24-notes-p-theorem-24-3'),
    'ch17-s3-p-theorem-17-8-preservation': ('ch17-s3-p-theorem-17-4', 'ch24-s3-p-theorem-24-4'),
    'ch17-notes-p-theorem-17-8-preservation': ('ch17-notes-p-theorem-17-4', 'ch24-notes-p-theorem-24-4'),
    'ch17-s4-p-theorem-17-9': ('ch17-s4-p-corollary-17-5', 'ch24-s4-p-corollary-24-5'),
    'ch17-notes-p-theorem-17-9': ('ch17-notes-p-corollary-17-5', 'ch24-notes-p-corollary-24-5'),
    'ch18-s1-p-lemma-18-4': ('ch18-s1-p-lemma-18-1',),
    'ch18-notes-p-lemma-18-4-scoping': ('ch18-notes-p-lemma-18-1',),
    'ch18-s2-formal-p-lemma-18-7': ('ch18-s2-p-lemma-18-2',),
    'ch18-notes-p-lemma-18-7': ('ch18-notes-p-lemma-18-2',),
    'ch18-s2-formal-p-lemma-18-8': ('ch18-s2-p-lemma-18-3', 'ch25-s2-p-lemma-25-3'),
    'ch18-notes-p-lemma-18-8': ('ch18-notes-p-lemma-18-3', 'ch25-notes-p-lemma-25-3'),
    'ch18-s2-formal-p-lemma-18-9': ('ch18-s2-p-lemma-18-4',),
    'ch18-notes-p-lemma-18-9': ('ch18-notes-p-lemma-18-4',),
    'ch18-s3-statement-p-theorem-18-11': ('ch18-s3-p-theorem-18-5',),
    'ch18-notes-p-theorem-18-11': ('ch18-notes-p-theorem-18-5',),
    'ch19-s2-p-lemma-19-6': ('ch19-s1-p-lemma-19-1',),
    'ch19-notes-p-lemma-19-6': ('ch19-notes-p-lemma-19-1',),
    'ch19-s2-p-lemma-19-7': ('ch19-s2-p-lemma-19-2',),
    'ch19-notes-p-lemma-19-7': ('ch19-notes-p-lemma-19-2',),
    'ch19-s3-p-theorem-19-8': ('ch19-s2-p-theorem-19-3', 'ch19-s3-p-theorem-19-3', 'ch19-s4-p-theorem-19-4', 'ch26-s2-p-theorem-26-3', 'ch26-s3-p-theorem-26-3', 'ch26-s4-p-theorem-26-4'),
    'ch19-notes-p-theorem-19-8': ('ch19-notes-p-theorem-19-3', 'ch19-notes-p-theorem-19-4', 'ch26-notes-p-theorem-26-3', 'ch26-notes-p-theorem-26-4'),
    'ch19-s5-p-corollary-19-10': ('ch19-s4-p-corollary-19-4',),
    'ch19-notes-p-corollary-19-10': ('ch19-notes-p-corollary-19-4',),
    'ch20-s2-inv-p-lemma-20-6': ('ch20-s1-p-lemma-20-1',),
    'ch20-notes-p-lemma-20-6': ('ch20-notes-p-lemma-20-1',),
    'ch20-s3-p-lemma-20-8': ('ch20-s2-p-lemma-20-2',),
    'ch20-notes-p-lemma-20-8': ('ch20-notes-p-lemma-20-2',),
    'ch20-s3-subst-p-lemma-20-9': ('ch20-s3-p-lemma-20-4',),
    'ch20-notes-p-lemma-20-9': ('ch20-notes-p-lemma-20-4',),
    'ch20-s3-thm-p-theorem-20-10': ('ch20-s2-p-theorem-20-3', 'ch20-s3-p-theorem-20-5', 'ch27-s2-p-theorem-27-3', 'ch27-s3-p-theorem-27-5'),
    'ch20-notes-p-theorem-20-10': ('ch20-notes-p-theorem-20-3', 'ch20-notes-p-theorem-20-5', 'ch27-notes-p-theorem-27-3', 'ch27-notes-p-theorem-27-5'),
    # Chapters 22–23, 25–26 (v2.0 unified counter; preserves 33-ch Ch. 22–25 and non-colliding 38-ch Ch. 28–31 aliases).
    'ch22-p-5f1fed2e76c6': ('ch22-s0-p-d6a3b15f9b1f',),
    'ch22-s0-p-33471f4bd17f': ('ch22-s0-p-8801f4da69d1',),
    'ch22-s0-p-fd07fdf1795e': ('ch22-p-5f08e9067a74',),
    'ch22-s5-bidirectional-p-2b8c16c159fc': ('ch22-s5-bidirectional-p-0a9059eedd4c',),
    'ch22-s5-bidirectional-p-551b568413bd': (
        'ch22-p-58a5ca803201',
        'ch22-s5-p-e57c0d64fa45',
    ),
    'ch22-s8-p-0727af3448db': ('ch22-s8-p-62a141fa9104',),
    'ch22-s8-p-08a9bc588ee4': (
        'ch22-s7',
        'ch22-s7-p-62954b8599de',
        'ch22-s7-p-8572627fd196',
        'ch22-s7-p-b57914fabd8c',
        'ch22-s7-p-f30af9b53814',
    ),
    'ch23-motivation-p-40ca03a0ddea': ('ch23-p-f114d830a42c',),
    'ch23-s7-p-e89f5e4c1013': (
        'ch23-s6',
        'ch23-s6-p-141d28f818a6',
        'ch23-s6-p-54e323a5b5e1',
        'ch23-s6-p-bcf786bbd699',
        'ch23-s6-p-ca72d9856fe0',
    ),
    'ch23-scope-p-aece9e85d3c9': ('ch23-scope-p-25ed588e69cd',),
    'ch23-scope-p-ba53d1f13d14': (
        'ch23-p-6d9e018218d0',
        'ch23-scope-p-e3d36e1edc7f',
    ),
    'ch24-p-572295c2756f': ('ch24-p-89b7e329e877',),
    'ch24-s1-p-0e6cc03f5a1c': ('ch24-p-dd261522e35e',),
    'ch24-s8-p-89f8eb94f1c1': (
        'ch24-p-5721142daa9a',
        'ch24-s8-p-5b352a51e175',
    ),
    'ch24-sol-p-ea401e91ec19': (
        'ch24-seminar',
        'ch24-seminar-p-1dce42e269b9',
        'ch24-seminar-p-51e9257a994f',
        'ch24-seminar-p-777ad0fcc8e0',
        'ch24-seminar-p-c85f666cd6be',
    ),
    'ch25-p-162bd43d440b': ('ch25-p-c6caab962512',),
    'ch25-p-c9722e65ef27': ('ch25-p-7e4c13730e90',),
    'ch25-s4-scope-p-ceffc4283a23': ('ch25-p-34586abf1429',),
    'ch25-s4-scope-p-d4323f2ad3cc': ('ch25-s4-scope-p-9fd214cb4e24',),
    'ch25-s8-p-994735a1503d': (
        'ch25-s7',
        'ch25-s7-p-8e5982c8d048',
        'ch25-s7-p-a52407a91a59',
        'ch25-s7-p-ac4af4558801',
        'ch25-s7-p-e3b592c71f83',
    ),
    'ch26-notes-p-21006f19de06': ('ch26-notes-p-f49abe57e7ed',),
    'ch26-p-859e15093750': ('ch26-p-eb1b212b20d1',),
    'ch26-s0-p-b91e2a1f3ec6': ('ch26-p-535af2fecde8',),
    'ch26-s4-p-eb8cbe8bfd5e': (
        'ch26-p-5aafc6c9ffca',
        'ch26-s4-p-8116f60d35b0',
    ),
    'ch26-s7-p-05e25a646da8': (
        'ch26-s6',
        'ch26-s6-p-22fa68627b33',
        'ch26-s6-p-68f9e931f0a9',
        'ch26-s6-p-80b8bfca5481',
        'ch26-s6-p-e5ffcdab933e',
    ),
    'ch27-s4-p-corollary-27-12': ('ch27-s7-p-66de83ebdf43',),
    'ch27-s7-effects-p-502386c1aa85': ('ch27-s7-effects-p-88254d4349ec',),
    'ch27-s7-effects-p-6d56f0ba05f4': (
        'ch27-p-aff9f5693adf',
        'ch27-s7-p-d5463b1ba0fd',
    ),
    'ch27-sol-p-6c37854f06b6': (
        'ch27-seminar',
        'ch27-seminar-p-0e4ce7784ba1',
        'ch27-seminar-p-95cda133388f',
        'ch27-seminar-p-c31d97b6a51b',
        'ch27-seminar-p-d9d6acbc7008',
    ),
    'ch28-p-00e288dee1d3': ('ch28-p-4b007a8c536c',),
    'ch28-s1-p-bb93901aebe3': ('ch28-s1-p-b3f507ff4d5b',),
    'ch28-s9-p-f8d25fa03d45': (
        'ch28-p-68bc3a81cad0',
        'ch28-s9-p-37e5e3601de0',
    ),
    'ch28-sol-p-311c1241ff40': (
        'ch28-seminar',
        'ch28-seminar-p-27db25b689d9',
        'ch28-seminar-p-9c9ffe5c14de',
        'ch28-seminar-p-b4c3ca001536',
        'ch28-seminar-p-f5ae4b610800',
    ),
    'ch29-p-4936e43a4614': ('ch29-p-e3b2a5abeefb',),
    'ch29-s0-p-c67d74439f76': ('ch29-s0-p-bf82e09a3a18',),
    'ch29-s1-p-bef4058b59ac': ('ch29-s0-p-2d0aa8c081d1',),
    'ch29-s2-p-theorem-29-4': ('ch29-s0-p-80fdad290438',),
    'ch29-s3-p-0b032017f8fd': ('ch29-s0-p-8f95b9edae3d',),
    'ch29-s4-p-13780befdd22': (
        'ch29-s4-p-01a358790bfa',
        'ch29-s4-p-1160dde1f076',
        'ch29-s4-p-37b1f4a1e6a0',
        'ch29-s4-p-539e5ff09768',
        'ch29-s4-p-64e8c5884260',
        'ch29-s4-p-a32462aa6666',
        'ch29-s4-p-a3fca03bcc1a',
        'ch29-s4-p-a5212d55c48f',
        'ch29-s4-p-b7fbe746a421',
        'ch29-s4-p-c720606a4c5b',
        'ch29-s4-p-ebdbdbb2453b',
    ),
    'ch29-s4-p-8450e84ee5f1': (
        'ch29-s4-p-4cc104b9a5f8',
        'ch29-s4-p-564c5865747d',
        'ch29-s4-p-890b7878533c',
        'ch29-s4-p-91c986e5ad11',
        'ch29-s4-p-91c986e5ad11-2',
    ),
    'ch29-s4-p-86f113fda718': (
        'ch29-p-d60550d6246e',
        'ch29-s4-p-43b2562dc555',
        'ch29-s4-p-46a3ac5f23fe',
        'ch29-s4-p-573ef0b9382c',
        'ch29-s4-p-82e8b63b07c0',
        'ch29-s4-p-964788c1dafe',
        'ch29-s4-p-ede549d0ce3a',
    ),
    'ch29-s4-p-9cc15d374963': (
        'ch29-s0-p-3f87591d3726',
        'ch29-s4-p-0d2eea8e5e67',
        'ch29-s4-p-18d95094f49c',
        'ch29-s4-p-2449b9e93e82',
        'ch29-s4-p-2a60c58b3e43',
        'ch29-s4-p-32b73caefac1',
        'ch29-s4-p-32b73caefac1-2',
        'ch29-s4-p-3438bb99ed3a',
        'ch29-s4-p-4245a3e4cfae',
        'ch29-s4-p-5b956d15da50',
        'ch29-s4-p-69bbdd35bcb8',
        'ch29-s4-p-6f0ca728b53e',
        'ch29-s4-p-76e247b03e56',
        'ch29-s4-p-86d13ecec76d',
        'ch29-s4-p-92b449a32e77',
        'ch29-s4-p-996bf57d15be',
        'ch29-s4-p-a12eedb90ce4',
        'ch29-s4-p-a1dfed0e5011',
        'ch29-s4-p-ada883d004f6',
        'ch29-s4-p-bda050585a00',
        'ch29-s4-p-bda050585a00-2',
        'ch29-s4-p-bda050585a00-3',
        'ch29-s4-p-bf4043a9b3df',
        'ch29-s4-p-c56b74bf2459',
        'ch29-s4-p-c82f5a58fb1e',
        'ch29-s4-p-c9b35d1358f8',
        'ch29-s4-p-cd177ce2d656',
        'ch29-s4-p-e300c57fcadb',
        'ch29-s4-p-e3adb8eb333c',
        'ch29-s4-p-ee29b968e85c',
        'ch29-s4-p-f26ab1b31f77',
        'ch29-s4-p-fd2f5fa53e72',
        'ch29-s4-p-fd2f5fa53e72-2',
    ),
    'ch29-s4-p-b34b24785f6c': (
        'ch29-s4-p-092ddf106f9e',
        'ch29-s4-p-0fa776ebcf98',
        'ch29-s4-p-1266579f41bc',
        'ch29-s4-p-1ff92ba6ebb3',
        'ch29-s4-p-2a53af81693b',
        'ch29-s4-p-2f5542b5797e',
        'ch29-s4-p-34fd6851af29',
        'ch29-s4-p-5c30dad5f3ca',
        'ch29-s4-p-5ff51c2f10e6',
        'ch29-s4-p-62bd09b72584',
        'ch29-s4-p-6d6bb56e65db',
        'ch29-s4-p-8b1c30a58ca3',
        'ch29-s4-p-9a736c879aae',
        'ch29-s4-p-cb6738e2b77f',
        'ch29-s4-p-ce239f736257',
    ),
    'ch29-s7-p-b932a1b6d372': (
        'ch29-s6',
        'ch29-s6-p-0ac1fff166e4',
        'ch29-s6-p-33b7f226e108',
        'ch29-s6-p-571560daf1f7',
        'ch29-s6-p-c7a7ed2432bc',
    ),
    'ch22-s1-p-theorem-22-2': ('ch22-s1-p-proposition-22-2',),
    'ch22-notes-p-theorem-22-2': ('ch22-notes-p-proposition-22-2',),
    'ch22-s3-p-lemma-22-7': ('ch22-s3-p-lemma-22-4', 'ch28-s3-p-lemma-28-4'),
    'ch22-notes-p-lemma-22-7': ('ch22-notes-p-lemma-22-4', 'ch28-notes-p-lemma-28-4'),
    'ch22-s3-p-theorem-22-8': ('ch22-s3-p-theorem-22-3', 'ch28-s3-p-theorem-28-3'),
    'ch22-notes-p-theorem-22-8': ('ch22-notes-p-theorem-22-3', 'ch28-notes-p-theorem-28-3'),
    'ch22-s4-p-theorem-22-9': ('ch22-s4-p-proposition-22-5', 'ch28-s4-p-proposition-28-5'),
    'ch22-notes-p-theorem-22-9': ('ch22-notes-p-proposition-22-5', 'ch28-notes-p-proposition-28-5'),
    'ch22-s4-p-corollary-22-10': ('ch22-s4-p-corollary-22-6', 'ch28-s4-p-corollary-28-6'),
    'ch22-notes-p-corollary-22-10': ('ch22-notes-p-corollary-22-6', 'ch28-notes-p-corollary-28-6'),
    'ch23-s1-p-theorem-23-3': ('ch23-s1-p-proposition-23-1', 'ch29-s1-p-proposition-29-1'),
    'ch23-notes-p-theorem-23-3-let': ('ch23-notes-p-proposition-23-1', 'ch29-notes-p-proposition-29-1'),
    'ch23-s3-p-lemma-23-8': ('ch23-s3-p-lemma-23-2', 'ch29-s3-p-lemma-29-2'),
    'ch23-notes-p-lemma-23-8': ('ch23-notes-p-lemma-23-2', 'ch29-notes-p-lemma-29-2'),
    'ch23-s3-p-theorem-23-9': ('ch23-s3-p-theorem-23-3', 'ch29-s3-p-theorem-29-3'),
    'ch23-notes-p-theorem-23-9': ('ch23-notes-p-theorem-23-3', 'ch29-notes-p-theorem-29-3'),
    'ch23-s3-p-theorem-23-10': ('ch23-s3-p-proposition-23-4-letpoly', 'ch29-s3-p-proposition-29-4'),
    'ch23-notes-p-theorem-23-10': ('ch23-notes-p-proposition-23-4-letpoly', 'ch29-notes-p-proposition-29-4'),
    'ch25-s2-p-lemma-25-5': ('ch24-s2-p-lemma-24-1', 'ch30-s2-p-lemma-30-1'),
    'ch25-notes-p-lemma-25-5': ('ch24-notes-p-lemma-24-1', 'ch30-notes-p-lemma-30-1'),
    'ch25-s2-p-lemma-25-6': ('ch24-s2-p-lemma-24-2', 'ch30-s2-p-lemma-30-2'),
    'ch25-notes-p-lemma-25-6': ('ch24-notes-p-lemma-24-2', 'ch30-notes-p-lemma-30-2'),
    'ch25-s2-p-lemma-25-7': ('ch24-s2-p-lemma-24-3', 'ch30-s2-p-lemma-30-3'),
    'ch25-notes-p-lemma-25-7': ('ch24-notes-p-lemma-24-3',),
    'ch25-s3-p-lemma-25-8': ('ch24-s3-p-lemma-24-4', 'ch30-s3-p-lemma-30-4'),
    'ch25-notes-p-lemma-25-8': ('ch24-notes-p-lemma-24-4', 'ch30-notes-p-lemma-30-4'),
    'ch25-s3-p-theorem-25-9': ('ch24-s3-p-theorem-24-5', 'ch30-s3-p-theorem-30-5'),
    'ch25-notes-p-theorem-25-9': ('ch24-notes-p-theorem-24-5', 'ch30-notes-p-theorem-30-5'),
    'ch25-s3-p-theorem-25-10': ('ch24-s3-p-theorem-24-6', 'ch30-s3-p-theorem-30-6'),
    'ch25-notes-p-theorem-25-10': ('ch24-notes-p-theorem-24-6', 'ch30-notes-p-theorem-30-6'),
    'ch25-s4-poly-p-theorem-25-12': ('ch24-s5-p-proposition-24-7', 'ch30-s5-p-proposition-30-7'),
    'ch25-notes-p-theorem-25-12': ('ch24-notes-p-proposition-24-7', 'ch30-notes-p-proposition-30-7'),
    'ch26-s1-example-p-example-26-5': ('ch25-s1-p-proposition-25-1', 'ch31-s1-p-proposition-31-1'),
    'ch26-notes-p-example-26-5': ('ch25-notes-p-proposition-25-1', 'ch31-notes-p-proposition-31-1'),
    'ch26-s2-counter-p-example-26-8': ('ch25-s2-p-proposition-25-2', 'ch31-s2-p-proposition-31-2'),
    'ch26-notes-p-example-26-8': ('ch25-notes-p-proposition-25-2', 'ch31-notes-p-proposition-31-2'),
    'ch26-s3-p-theorem-26-9': ('ch25-s3-p-proposition-25-3', 'ch31-s3-p-proposition-31-3'),
    'ch26-notes-p-theorem-26-9': ('ch25-notes-p-proposition-25-3', 'ch31-notes-p-proposition-31-3'),
    'ch26-s3-subst-p-lemma-26-11': ('ch25-s3-p-lemma-25-4', 'ch31-s3-p-lemma-31-4'),
    'ch26-notes-p-lemma-26-11': ('ch25-notes-p-lemma-25-4', 'ch31-notes-p-lemma-31-4'),
    'ch26-s3-subst-p-theorem-26-12': ('ch25-s3-p-theorem-25-5', 'ch31-s3-p-theorem-31-5'),
    'ch26-notes-p-theorem-26-12': ('ch25-notes-p-theorem-25-5', 'ch31-notes-p-theorem-31-5'),
    # Chapter 29 (Part 2 Epilogue: v2.0 unified counter; preserves 34-ch Ch. 27 aliases).
    'ch29-s2-p-theorem-29-2': ('ch27-s1-p-theorem-25-9',),
    'ch29-notes-p-theorem-29-2': ('ch27-notes-p-theorem-25-9',),
    'ch29-s2-p-theorem-29-3': ('ch27-s1-p-theorem-25-10',),
    'ch29-notes-p-theorem-29-3-preservation': ('ch27-notes-p-theorem-25-10',),
    # Relocated Representation Independence chapter (36-ch Ch. 30 -> final Ch. 31).
    'ch31-s1-p-lemma-31-3': ('ch30-s1-p-proposition-30-2',),
    'ch31-notes-p-lemma-31-3': ('ch30-notes-p-proposition-30-2',),
    'ch31-s3-p-theorem-31-8': ('ch30-s3-p-theorem-30-6-fundamental',),
    'ch31-notes-p-theorem-31-8': ('ch30-notes-p-theorem-30-6-fundamental',),
    'ch31-s4-p-corollary-31-9': ('ch30-s4-p-corollary-30-7',),
    'ch31-notes-p-corollary-31-9': ('ch30-notes-p-corollary-30-7',),
    # Relocated Fold chapter (v1.2 Ch. 4 -> old Ch. 13 -> 31-ch Ch. 26 -> 32-ch Ch. 27 -> 33-ch Ch. 28 -> 34-ch Ch. 29 -> 36-ch Ch. 31 -> final Ch. 32).
    'ch32-s2-p-theorem-32-4': ('ch31-s2-p-theorem-31-1', 'ch29-s2-p-theorem-29-1', 'ch28-s2-p-theorem-28-1', 'ch27-s2-p-theorem-27-1', 'ch26-s2-p-theorem-26-1', 'ch13-s2-p-theorem-13-1', 'ch04-s2-p-theorem-4-1'),
    'ch32-notes-p-theorem-32-4': ('ch31-notes-p-theorem-31-1', 'ch29-notes-p-theorem-29-1', 'ch28-notes-p-theorem-28-1', 'ch27-notes-p-theorem-27-1', 'ch26-notes-p-theorem-26-1', 'ch13-notes-p-theorem-13-1', 'ch04-notes-p-theorem-4-1'),
    # Chapters 33–37 (unified counter; preserves all pre-overhaul 37-ch result & Sources IDs,
    # which also serve as the landing targets of 31–36ch historical-passages and 38-ch prefix rules).
    'ch33-s1-defs-p-definition-33-2': ('ch33-s1-p-definition-33-1',),
    'ch33-s1-defs-p-definition-33-3': ('ch33-s1-p-definition-33-2',),
    'ch33-s1-defs-p-lemma-33-4': ('ch33-s1-p-lemma-33-3',),
    'ch33-notes-p-lemma-33-4': ('ch33-notes-p-lemma-33-3',),
    'ch33-s1-lfp-p-theorem-33-5': ('ch33-s1-p-proposition-33-4',),
    'ch33-notes-p-theorem-33-5': ('ch33-notes-p-proposition-33-4',),
    'ch33-s2-p-theorem-33-6': ('ch33-s2-p-proposition-33-5',),
    'ch33-notes-p-theorem-33-6': ('ch33-notes-p-proposition-33-5',),
    'ch33-s2-p-lemma-33-8': ('ch33-s2-p-lemma-33-6',),
    'ch33-notes-p-lemma-33-8': ('ch33-notes-p-lemma-33-6',),
    'ch33-s3-p-definition-33-9': ('ch33-s3-p-definition-33-7',),
    'ch33-s3-p-theorem-33-10': ('ch33-s3-p-theorem-33-8',),
    'ch33-notes-p-theorem-33-10': ('ch33-notes-p-theorem-33-8',),
    'ch33-s3-p-lemma-33-11': ('ch33-s3-p-proposition-33-9',),
    'ch33-notes-p-lemma-33-11': ('ch33-notes-p-proposition-33-9',),
    'ch34-s1-p-definition-34-4': ('ch34-s1-p-definition-34-3',),
    'ch34-s3-p-definition-34-7': ('ch34-s3-p-definition-34-4',),
    'ch34-s3-p-definition-34-8': ('ch34-s3-p-definition-34-5',),
    'ch34-s3-countdown-p-lemma-34-9': ('ch34-s3-p-proposition-34-6',),
    'ch34-notes-p-lemma-34-9': ('ch34-notes-p-proposition-34-6',),
    'ch34-s4-p-lemma-34-10': ('ch34-s4-p-lemma-34-7',),
    'ch34-notes-p-lemma-34-10': ('ch34-notes-p-lemma-34-7',),
    'ch34-s4-p-theorem-34-11': ('ch34-s4-p-theorem-34-8',),
    'ch34-notes-p-theorem-34-11': ('ch34-notes-p-theorem-34-8',),
    'ch35-s1-intuition-p-theorem-34-11': ('ch35-s1-p-theorem-34-8',),
    'ch35-notes-p-theorem-34-11': ('ch35-notes-p-theorem-34-8',),
    'ch35-s1-statement-p-theorem-35-2': ('ch35-s1-p-theorem-35-1',),
    'ch35-notes-p-theorem-35-2-adequacy': ('ch35-notes-p-theorem-35-1',),
    'ch35-s2-def-p-definition-35-6': ('ch35-s2-p-definition-35-2',),
    'ch35-s3-limit-p-lemma-35-8': ('ch35-s3-p-lemma-35-3',),
    'ch35-notes-p-lemma-35-8': ('ch35-notes-p-lemma-35-3',),
    'ch35-s3-eval-p-lemma-35-9': ('ch35-s3-p-lemma-35-4',),
    'ch35-notes-p-lemma-35-9': ('ch35-notes-p-lemma-35-4',),
    'ch36-s1-defs-p-definition-36-2': ('ch36-s1-p-definition-36-1',),
    'ch36-s2-statement-p-theorem-36-6': ('ch36-s1-p-theorem-36-2',),
    'ch36-notes-p-theorem-36-6': ('ch36-notes-p-theorem-36-2',),
    'ch37-s2-p-theorem-37-1': ('ch37-s1-p-theorem-35-1',),
    'ch37-notes-p-theorem-37-1': ('ch37-notes-p-theorem-35-1',),
    'ch37-s2-p-lemma-37-4': ('ch37-s1-p-lemma-37-1',),
    'ch37-notes-p-lemma-37-4': ('ch37-notes-p-lemma-37-1',),
    'ch37-s3-p-corollary-37-5': ('ch37-s2-p-corollary-37-2',),
    'ch37-notes-p-corollary-37-5': ('ch37-notes-p-corollary-37-2',),
    # Preserved Appendix A chapters (old Ch. 14–20 -> App. A.1–A.7).
    'app-a1-s3-p-corollary-a-1-4': ('ch14-s3-p-corollary-14-4',),
    'app-a1-notes-p-corollary-a-1-4': ('ch14-notes-p-corollary-14-4',),
    'app-a2-s2-p-theorem-a-2-2': ('ch15-s2-p-theorem-15-2',),
    'app-a2-notes-p-theorem-a-2-2': ('ch15-notes-p-theorem-15-2',),
    'app-a3-s2-p-theorem-a-3-2': ('ch16-s2-p-theorem-16-2',),
    'app-a3-notes-p-theorem-a-3-2': ('ch16-notes-p-theorem-16-2',),
    'app-a4-s3-p-theorem-a-4-8': ('ch17-s3-p-theorem-17-8',),
    'app-a4-notes-p-theorem-a-4-8': ('ch17-notes-p-theorem-17-8',),
    'app-a5-s3-p-theorem-a-5-4': ('ch18-s3-p-theorem-18-4',),
    'app-a5-notes-p-theorem-a-5-4': ('ch18-notes-p-theorem-18-4',),
    'app-a6-s3-p-theorem-a-6-6': ('ch19-s3-p-theorem-19-6',),
    'app-a6-notes-p-theorem-a-6-6': ('ch19-notes-p-theorem-19-6',),
    'app-a7-s2-p-theorem-a-7-2': ('ch20-s2-p-theorem-20-2',),
    'app-a7-notes-p-theorem-a-7-2': ('ch20-notes-p-theorem-20-2',),
    # PR-3 (item 353): preserve published passage anchors across exercise, Ch02 pedagogy, and reference revisions.
    'ch02-p-1338ea5b21ed': ('ch02-p-c82d88b97af9',),
    'ch02-s4-p-proposition-2-9': ('ch02-s4-p-7d1d3dece954',),
    'ch02-s7-p-31993f2f08b1': ('ch02-s7-p-3e2afe150f0a',),
    'ch16-s8-p-33f5a686a509': ('ch16-s8-p-c8a13b7ab2c6',),
    'ch16-s9-p-db48d3828b34': ('ch16-s9-p-dd824e1c93c2',),
    'ch16-s9-p-07a33208ada2': ('ch16-s9-p-8ba527cf5a6b',),
    'ch16-s9-p-45e125794eb9': ('ch16-s9-p-9b7e666724fa',),
    'ch24-ex-p-041cfa03fae2': ('ch24-ex-p-04eb1915c1e0',),
    'ch24-sol-p-44af20a792c5': ('ch24-sol-p-87fc6af4bcfd',),
    'ch30-s10-p-09ce718d80c2': ('ch30-s10-p-e1f840aa7845',),
    'ch37-s10-p-2c6aad6c5347': ('ch37-s10-p-d216694ac211',),
}


def anchor_chapter_slug(anchor):
    match = ANCHOR_CHAPTER.match(anchor)
    if not match:
        return None
    return f'chapter-{match[1]}' if match[1] else f'appendix-{match[2]}'


@lru_cache(maxsize=1)
def historical_passages_36ch():
    """Load exact unshadowed passage IDs from the 36-chapter edition (Ch. 30–36 -> Ch. 31–37)."""
    path = Path(__file__).resolve().parent / 'historical-passages-36ch.json'
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding='utf-8'))


@lru_cache(maxsize=1)
def historical_passages_34ch():
    """Load exact unshadowed passage IDs from the 34-chapter edition (Ch. 27–34 -> Ch. 29–37)."""
    path = Path(__file__).resolve().parent / 'historical-passages-34ch.json'
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding='utf-8'))


@lru_cache(maxsize=1)
def historical_passages_33ch():
    """Load exact unshadowed passage IDs from the 33-chapter edition (Ch. 22–33 -> Ch. 22–36)."""
    path = Path(__file__).resolve().parent / 'historical-passages-33ch.json'
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding='utf-8'))


@lru_cache(maxsize=1)
def historical_passages_32ch():
    """Load exact unshadowed passage IDs from the 32-chapter edition (Ch. 21–32 -> Ch. 22–36)."""
    path = Path(__file__).resolve().parent / 'historical-passages-32ch.json'
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding='utf-8'))


@lru_cache(maxsize=1)
def historical_passages_31ch():
    """Load exact unshadowed passage IDs from the 31-chapter edition (Ch. 16–31 -> Ch. 17–36)."""
    path = Path(__file__).resolve().parent / 'historical-passages-31ch.json'
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding='utf-8'))


def historical_redirect_config(translated_slugs=(), target_sections=None):
    """Build the single-source-of-truth redirect manifest consumed by the static site."""
    sections_by_slug = target_sections or {}
    fragments = {}
    for current_anchor, aliases in PUBLISHED_ALIASES.items():
        target_slug = anchor_chapter_slug(current_anchor)
        if not target_slug:
            continue
        for old_anchor in aliases:
            old_slug = anchor_chapter_slug(old_anchor)
            if old_slug and old_slug != target_slug:
                fragments.setdefault(old_slug, {})[old_anchor] = [target_slug, old_anchor]

    # Exact passage redirects from the immediately preceding 36-chapter edition (Ch. 30–36 -> Ch. 31–37),
    # followed by the 34-chapter, 33-chapter, 32-chapter and 31-chapter editions, take precedence over older 38-chapter prefix rules.
    for mapping in (historical_passages_36ch(), historical_passages_34ch(), historical_passages_33ch(), historical_passages_32ch(), historical_passages_31ch()):
        for old_slug, entry in mapping.items():
            target_slug = entry['target']
            bucket = fragments.setdefault(old_slug, {})
            for old_anchor, target_anchor in entry['passages'].items():
                bucket.setdefault(old_anchor, [target_slug, target_anchor])

    chapters = {}
    for old_slug, (target, old_prefix, new_prefix, old_num, new_num, retired) in HISTORICAL_CHAPTER_REDIRECTS.items():
        chapters[old_slug] = {
            'target': target,
            'from': old_prefix,
            'to': new_prefix,
            'fromNum': old_num,
            'toNum': new_num,
            'retired': retired,
            'sections': sorted(sections_by_slug.get(target, ())),
        }

    return {
        'translated': sorted(set(translated_slugs)),
        'chapters': chapters,
        'fragments': fragments,
    }


def resolve_historical_redirect(config, current_slug, fragment, existing_ids=(), is_korean=False):
    """Resolve a historical URL (slug + fragment) to its relocated destination, or None if it stays."""
    rule = config.get('chapters', {}).get(current_slug)
    retired = bool(rule and rule.get('retired'))
    translated = set(config.get('translated', ()))

    def format_target(target_slug, target_hash):
        prefix = 'ko/' if (is_korean and target_slug in translated) else ''
        suffix = f'#{target_hash}' if target_hash else ''
        return f'{prefix}{target_slug}/{suffix}'

    anchor = fragment[1:] if fragment.startswith('#') else fragment
    if not anchor:
        return format_target(rule['target'], '') if retired else None

    if not retired and anchor in existing_ids:
        return None

    exact = config.get('fragments', {}).get(current_slug, {}).get(anchor)
    if exact:
        return format_target(exact[0], exact[1])

    if not rule:
        return None

    old_prefix, new_prefix = rule['from'], rule['to']
    if anchor == old_prefix:
        return format_target(rule['target'], new_prefix) if retired else None

    if anchor.startswith(old_prefix + '-'):
        rewritten = new_prefix + anchor[len(old_prefix):]
        result_match = RESULT_KEY.search(rewritten)
        if result_match and result_match[2] == rule['fromNum']:
            rewritten = (
                rewritten[:result_match.start()]
                + result_match[1] + rule['toNum'] + '-' + result_match[3]
            )
        sections = rule.get('sections') or ()
        if not retired and sections:
            section_id = rewritten.split('-p-', 1)[0]
            if section_id not in sections:
                return None
        return format_target(rule['target'], rewritten)

    return format_target(rule['target'], anchor) if retired else None


def address_passages(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.index('</main>', start)
    section = None
    example = None
    counts = {}

    def address(match):
        nonlocal section, example
        if match['section']:
            section = match['section']
            example = None
            return match[0]
        if not section or re.search(r'\bid="', match['attrs']):
            return match[0]
        content = match['body'].strip()
        text = ' '.join(unescape(re.sub(r'<[^>]+>', '', content)).split())
        if not text:
            return match[0]
        label = LABEL.match(content)
        key = (label[1].lower() + '-' + label[2].lower().replace('.', '-') if label
               else hashlib.sha256(text.encode()).hexdigest()[:12])
        if label and section.startswith('ch01-'):
            key = CH01_PUBLISHED_KEYS.get(key, key)
        base = f'{section}-p-{key}'
        base = DISAMBIGUATED_ANCHORS.get(base, base)
        counts[base] = count = counts.get(base, 0) + 1
        if label:
            example = base if label[1] == 'Example' else None
        anchor = base if count == 1 else f'{base}-{count}'
        if example and content.startswith('<code class="math display">'):
            # Keep addresses for example equations across TeX formatting edits.
            semantic = example + '-equation'
            counts[semantic] = counts.get(semantic, 0) + 1
            stable = f'{semantic}-{counts[semantic]}'
            alias = f'<span id="{anchor}" data-current-passage="{stable}"></span>'
            return f'<{match["tag"]} id="{stable}" data-passage{match["attrs"]}>{alias}{match["body"]}</{match["tag"]}>'
        aliases = ''.join(
            f'<span id="{old}" data-current-passage="{anchor}"></span>'
            for old in PUBLISHED_ALIASES.get(anchor, ())
        )
        return f'<{match["tag"]} id="{anchor}" data-passage{match["attrs"]}>{aliases}{match["body"]}</{match["tag"]}>'

    return page[:start] + ELEMENT.sub(address, page[start:end]) + page[end:]
