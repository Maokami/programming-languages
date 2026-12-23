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
    # Preserve passage and section links after shortening Chapters 1–3, 6, 9–10, and 16.
    'ch01-s2-p-22f20afb9a33': ('ch01-s2-p-ed78e72e004e',),
    'ch01-s3-p-9efe5e90473d': (
        'ch01-p-915170d9da65',
        'ch01-s5-p-bf855eb9033c',
    ),
    'ch01-s4-p-364513b680df': ('ch01-s4-p-3b1fc268c50a',),
    'ch01-s9-p-15a0acf786e9': ('ch01-s9-p-494d4fa4b3e5',),
    'ch01-s9-p-62eb1d43f00f': (
        'ch01-s9-p-54955174eefa',
        'ch01-s8',
        'ch01-s8-p-0c644921f309',
        'ch01-s8-p-48c46ecfead7',
        'ch01-s8-p-83f4902c56b6',
        'ch01-s8-p-985efd7c1732',
        'ch01-s8-p-9e49eca4186e',
        'ch01-s8-p-ba18192dfe13',
        'ch01-s8-p-f246248d8eb0',
        'ch01-s8-p-ff1b9c25dccf',
    ),
    'ch01-s9-p-6352336b5501': ('ch01-s9-p-13f5d0d13983',),
    'ch01-s9-p-6ab4460fa4c4': ('ch01-s9-p-23e95cb049a7',),
    'ch01-s9-p-951f54d2e51b': ('ch01-s9-p-7e7d7547798f',),
    'ch02-s2-p-7b45097994fb': ('ch02-s2-p-d34712d91b14',),
    'ch02-s3-p-ea6e0fe9f498': ('ch02-s3-p-d0815f019ba7',),
    'ch02-s4-p-225198c53138': ('ch02-s4-p-f9194734bde5',),
    'ch02-s4-p-6831730948b9': (
        'ch02-p-8149d8034567',
        'ch02-s4-p-839bde74450f',
    ),
    'ch02-s7-p-35e1f72b0ce1': (
        'ch02-s6',
        'ch02-s6-p-3d2fd310cf5d',
        'ch02-s6-p-b840b18dc445',
        'ch02-s6-p-d41fc396cf8d',
        'ch02-s6-p-f20144d811ff',
    ),
    'ch03-bridge-p-1edc0affb398': ('ch03-bridge-p-e7f6c011776e',),
    'ch03-bridge-p-337d6f16762c': ('ch03-bridge-p-787470b4907d',),
    'ch03-bridge-p-34021997907f': ('ch03-bridge-p-ca8924efb4e7',),
    'ch03-bridge-p-5296bc7f7c54': ('ch03-bridge-p-9831375bc651',),
    'ch03-bridge-p-5fd66bf76bb2': ('ch03-bridge-p-e623824f78dd',),
    'ch03-bridge-p-5fe44f92f8aa': ('ch03-bridge-p-f8249667ed64',),
    'ch03-bridge-p-0f513fb20376': (
        'ch03-bridge-p-64d8e3b0ff69',
        'ch03-bridge-p-a9f58ddacd8d',
    ),
    'ch03-bridge-p-9f603552bc8a': (
        'ch03-bridge-p-2a5ebca8c24f',
        'ch03-bridge-p-3fdba35f04dc',
        'ch03-bridge-p-5f45bcd04903',
        'ch03-bridge-p-93a5256ccaea',
        'ch03-bridge-p-b5a945cfcd62',
    ),
    'ch03-bridge-p-d934b1f5f78e': ('ch03-bridge-p-434cf0f7fa98',),
    'ch03-next-p-ea4d0c5bacf0': (
        'ch03-next-p-12d376dfee26',
        'ch03-next-p-13774c7b6637',
        'ch03-next-p-638b73094841',
        'ch03-next-p-93b1864ca3a5',
        'ch03-next-p-cb0569713cff',
        'ch03-next-p-e1d4e2516820',
        'ch03-next-p-f763ba5b1df9',
        'ch03-p-7f15cc96602d',
    ),
    'ch03-p-65738d73b48a': ('ch03-p-cfa6104058a8',),
    'ch03-s6-p-65907d783304': (
        'ch03-s5',
        'ch03-s5-p-12b002421c46',
        'ch03-s5-p-2ad51c4cb886',
        'ch03-s5-p-44bfd0e7b2f0',
        'ch03-s5-p-57f7f92b841a',
    ),
    'ch06-p-7fc83cd278fb': ('ch06-p-d652a74301c4',),
    'ch06-s1-p-0266c94fb589': ('ch06-s1-p-5cf67b4c3c59',),
    'ch06-s1-p-0597dedd19d2': ('ch06-s1-p-29ae1e70ad90',),
    'ch06-s1-p-079dc6463e0e': ('ch06-s1-p-0cbaf900ee28',),
    'ch06-s1-p-2443c63bae72': ('ch06-s1-p-0e9132ea90d2',),
    'ch06-s1-p-258d30c1dbec': ('ch06-s1-p-71a9b1a59f5b',),
    'ch06-s1-p-583cedf74228': ('ch06-s1-p-5079bfbaca8d',),
    'ch06-s3-p-5d86b99f7905': ('ch06-s3-p-5c9e15938cb8',),
    'ch06-s5-p-b6fe65bf1b53': ('ch06-s5-p-2394f85e0f5e',),
    'ch06-s6-p-3b15d5b2c439': (
        'ch06-p-ec213ec95a95',
        'ch06-s6-p-a655020e0670',
        'ch06-s6-p-de26181719a2',
    ),
    'ch06-s9-p-5a8f99b065de': (
        'ch06-s8',
        'ch06-s8-p-3a0d547d875b',
        'ch06-s8-p-c75f20a8da50',
        'ch06-s8-p-eea2e5d4cf1e',
        'ch06-s8-p-f93bd9e72857',
    ),
    'ch09-p-0bdcfc15f690': (
        'ch09-p-124edda3c8a3',
        'ch09-p-af87e9e787b3',
        'ch09-p-d9872aaf21d7',
    ),
    'ch09-s1-p-7c80efdc51de': ('ch09-s1-p-620201b14838',),
    'ch09-s10-p-33a71c30635d': (
        'ch09-s9',
        'ch09-s9-p-5768d7709950',
        'ch09-s9-p-633b28b3b58a',
        'ch09-s9-p-a354f86a8c77',
        'ch09-s9-p-d15c01f5c6f0',
    ),
    'ch09-s7-p-4501c7163988': ('ch09-s7-p-fe4c4eb3fd7c',),
    'ch09-s7-p-3de2f9231d4f': (
        'ch09-p-6342682eea30',
        'ch09-s7-p-437395982f96',
        'ch09-s7-p-49a67ec46993',
    ),
    'ch09-s7-p-775e8129511e': ('ch09-s7-p-38c822150a6a',),
    'ch10-p-356cca592f31': (
        'ch10-p-57dbdc9ed215',
        'ch10-p-9ea7401d0610',
    ),
    'ch10-s1-p-195e56d23dd3': (
        'ch10-s1-p-143accde3aa7',
        'ch10-s1-p-357453522b94',
        'ch10-s1-p-47cbfd2e4f1e',
        'ch10-s1-p-56a2c82876a8',
        'ch10-s1-p-90288d5f8d7a',
        'ch10-s1-p-f9617f51c751',
    ),
    'ch10-s10-p-894a1d2cc457': ('ch10-s10-p-2b3754273d96',),
    'ch10-s10-p-d20f20a84b0f': (
        'ch10-s9',
        'ch10-s9-p-7b3ab0b881d7',
        'ch10-s9-p-b4d504ab7963',
        'ch10-s9-p-e83948688731',
        'ch10-s9-p-f616d40ec7b8',
    ),
    'ch10-s6-p-23b536ad6aa5': (
        'ch10-s6-p-2fd026fe3e27',
        'ch10-s6-p-d79ca0c5fead',
    ),
    'ch10-s7-p-05eaa469033b': (
        'ch10-p-52f566b3c7c4',
        'ch10-s7-p-18420694445c',
    ),
    'ch10-s7-p-6565b60ba2a1': ('ch10-s7-p-f4bb59021979',),
    'ch10-s7-p-f9b2032e6427': ('ch10-s7-p-34a92593c677',),
    'ch16-p-2d892961d351': (
        'ch16-p-8f6b89d62084',
        'ch16-p-effcd95ab11c',
    ),
    'ch16-s11-p-150a7095a7c5': (
        'ch16-s10',
        'ch16-s10-p-523df0ebb96f',
        'ch16-s10-p-7572788976dd',
        'ch16-s10-p-8e3e8d025651',
        'ch16-s10-p-abce99a73486',
    ),
    'ch16-s11-p-dc9332b20bf5': ('ch16-s11-p-df71b5e8ee3a', 'ch16-s11-p-e9e6407843b7'),
    'ch16-s3-p-b87bd7b837b8': (
        'ch16-s3-p-6749ceb6f6bb',
        'ch16-s3-p-c43ced37100e',
    ),
    'ch16-s5-p-19e636fb329d': ('ch16-s5-p-3279f69ad424',),
    'ch16-s8-p-41d07f199409': (
        'ch16-p-87d0d47567ba',
        'ch16-s8-p-33f5a686a509',
        'ch16-s8-p-c8a13b7ab2c6',
    ),
    'ch16-s9-p-3a6a9fef3cc6': (
        'ch16-s9-p-45e125794eb9',
        'ch16-s9-p-9b7e666724fa',
    ),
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
    # Preserve Part 2 passage links after removing seminar sections and shortening the text.
    'ch14-p-5b17e5b3ff47': ('ch14-p-b0fbf4b4a016',),
    'ch14-p-d6999e01b91a': ('ch14-p-c030be3844cb',),
    'ch14-s1-p-definition-14-1': (
        'ch14-s6',
        'ch14-s6-p-3e5ca2abc690',
        'ch14-s6-p-e4e61b2c67fc',
    ),
    'ch14-s2-p-4fc71138dd52': ('ch14-s2-p-ac6e074010b8',),
    'ch14-s3-p-lemma-14-9': (
        'ch14-s6-p-d4d344155404',
        'ch14-s6-p-bc76d342f0da',
    ),
    'ch14-s4-p-092dce2b0f40': ('ch14-s4-p-ef2b18ef0078',),
    'ch14-s4-p-7536b404f2e7': ('ch14-p-75a884ca6f65',),
    'ch14-s4-p-89f47952c621': ('ch14-s4-p-0d102e3113a5',),
    'ch15-p-4a8fabae40e8': ('ch15-p-76acdd57bbf9',),
    'ch15-s2-p-example-15-7': (
        'ch15-s10',
        'ch15-s10-p-901f4dec5ef9',
        'ch15-s10-p-166b498fb9e3',
    ),
    'ch15-s5-p-444cad246c6c': (
        'ch15-s5-p-dc1c545417dd',
        'ch15-s10-p-a7cb79140a51',
        'ch15-s10-p-b2648b949783',
    ),
    'ch15-s8-p-07abc1ee85ed': ('ch15-s8-p-517fe352c032',),
    'ch15-s8-p-0b491f72f8bc': ('ch15-p-030ecece5cb7',),
    'ch15-s8-p-4184e04e0a6e': ('ch15-s8-p-e7f62171b2e4',),
    'ch17-p-6451c99b096a': (
        'ch17-p-08e00517003e',
        'ch17-motivation-p-014642425236',
    ),
    'ch17-p-86b7bc4f3d64': ('ch17-p-fad8dcca471a',),
    'ch17-s1-p-definition-17-3': (
        'ch17-seminar',
        'ch17-seminar-p-cd3ef89fc801',
    ),
    'ch17-s1-p-example-17-1': (
        'ch17-seminar-p-04dc08a94308',
        'ch17-seminar-p-babd7cbdbf47',
    ),
    'ch17-s4-p-316d3451c81f': ('ch17-s4-p-594894e94ac5',),
    'ch17-s4-p-d8fe364e47a1': (
        'ch17-s4-p-5f94b78cc0db',
        'ch17-seminar-p-26f432d43fe4',
    ),
    'ch17-s4-p-f3a86fb411d2': ('ch17-s4-p-dc9dfff6900c',),
    'ch17-s5-p-a73bb0a83e61': ('ch17-p-b92693c84bc2',),
    'ch17-s5-p-e904bd81998a': ('ch17-s5-p-7b549b1501de',),
    'ch18-p-04493a488003': (
        'ch18-p-2ff8e9e34b1a',
        'ch18-p-a623f34ac3f6',
    ),
    'ch18-p-5bc197b09485': ('ch18-p-2a44798b1049',),
    'ch18-s1-p-example-18-2': (
        'ch18-s6',
        'ch18-s6-p-0560c28c10cb',
    ),
    'ch18-s2-intuition-p-1350345ddb7b': (
        'ch18-s2-intuition-p-0a7f0b41a050',
        'ch18-s2-intuition-p-c8e34bad4585',
    ),
    'ch18-s2-intuition-p-f9bde20c7901': ('ch18-s2-intuition-p-aaad216ec636',),
    'ch18-s3-example-p-example-18-10': (
        'ch18-s6-p-56fde26e2739',
        'ch18-s6-p-b10945c1e63c',
        'ch18-s6-p-b0f97ab08f49',
    ),
    'ch18-s4-p-917e4345f902': (
        'ch18-p-f5f339d4c54e',
        'ch18-s4-p-784db35d01b6',
    ),
    'ch18-s5-p-32aa93b44075': ('ch18-s5-p-9c9fad51121f',),
    'ch18-s7-p-43ef45e1a214': ('ch18-s7-p-bab0021ae3f4',),
    'ch19-p-2eed46ae9ee8': ('ch19-p-5a3587a2fff1',),
    'ch19-p-fcc98266a47f': ('ch19-p-b966cce59ad5',),
    'ch19-s1-lang-p-example-19-4': (
        'ch19-seminar',
        'ch19-seminar-p-a1701f3e86d9',
        'ch19-seminar-p-bbd537c474c8',
    ),
    'ch19-s4-p-example-19-9': (
        'ch19-seminar-p-cf2df3be5e5b',
        'ch19-seminar-p-4e575bbc0133',
        'ch19-seminar-p-6e0e9d2d0a49',
        'ch19-seminar-p-633ce149e0e7',
        'ch19-seminar-p-62017c1c59e2',
        'ch19-seminar-p-dbb11046873c',
    ),
    'ch19-s5-p-084f4b1cf0b8': ('ch19-seminar-p-afbe648fa923',),
    'ch19-s6-p-449f5bc25b93': (
        'ch19-p-6d15d2379316',
        'ch19-s6-p-fce8109b03e7',
        'ch19-s6-p-341b2eaf0a4f',
    ),
    'ch19-s6-p-9a95217bc393': (
        'ch19-s6-p-8c287bd81283',
        'ch19-s6-p-a502a736a457',
        'ch19-s6-p-545d2d87ee9a',
    ),
    'ch19-sol-p-c421a5551074': ('ch19-sol-p-d41560152c0d',),
    'ch20-p-94c6ecf81b5a': ('ch20-p-74c6f76ce2fb',),
    'ch20-p-b178a8307254': ('ch20-p-2561126e7d53',),
    'ch20-s1-p-example-20-1': (
        'ch20-s7',
        'ch20-s7-p-a9b4eca49cee',
    ),
    'ch20-s2-p-definition-20-5': (
        'ch20-s7-p-035dc0cb58a6',
        'ch20-s7-p-e33b1d9ccb27',
    ),
    'ch20-s4-p-example-20-12': ('ch20-s7-p-8ea3acfdd339',),
    'ch20-s5-p-01878ae058ba': (
        'ch20-p-6bf020c942f1',
        'ch20-s5-p-07381f611326',
    ),
    'ch20-s5-p-c35f1ba80b39': ('ch20-s5-p-814e51c7b9cc',),
    'ch20-s8-p-afacad8da059': ('ch20-s8-p-712515449e48',),
    'ch21-exercises-p-exercise-21-4': (
        'ch21-seminar-p-e1d80e10e636',
        'ch21-seminar-p-40c4871a0bf1',
    ),
    'ch21-exercises-p-exercise-21-9': (
        'ch21-seminar-p-49f97c7a8913',
        'ch21-seminar-p-c8705ae4e89e',
    ),
    'ch21-notes-p-a51e896de515': ('ch21-notes-p-48e29b15b728',),
    'ch21-p-475418e313d7': ('ch21-p-f2df15879d2e',),
    'ch21-s2-p-68c15dacfc23': ('ch21-s2-p-e16a7b3300ae',),
    'ch21-s3-p-2473069da748': ('ch21-s3-p-ea2ca47b2883',),
    'ch21-s3-p-726f123a2740': ('ch21-s3-p-aab8f2869aa3',),
    'ch21-s3-p-example-21-4': (
        'ch21-seminar',
        'ch21-seminar-p-b44abe4e82d7',
        'ch21-seminar-p-978e1f75eda8',
    ),
    'ch21-s6-p-8df97cb77c69': ('ch21-s6-p-ece14e22c759',),
    'ch21-s7-p-37d929378331': ('ch21-s7-p-4f0ad3e73100',),
    'ch21-s7-p-3b3d1f9f72ac': ('ch21-s7-p-4afda6762d89',),
    'ch21-s7-p-43ee020fa617': ('ch21-s7-p-cf0154be8cd8',),
    'ch21-s7-p-5b4ec0398ec7': (
        'ch21-s7-p-03137fb4c470',
        'ch21-s7-p-74f5ac32b750',
    ),
    'ch21-s7-p-a31ed91a846f': ('ch21-s7-p-7f5e88cd7d9a',),
    'ch21-s8-p-7251355903e4': (
        'ch21-s8-p-693ad1ccc39e',
        'ch21-s8-p-84c899239df0',
    ),
    'ch21-s8-patterns-p-695f348e7c43': ('ch21-p-fca05f544b49',),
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
    # Preserve addresses after trimming Chapters 30–37 and Appendix A.
    'ch30-p-20768ec29aad': ('ch30-p-3c4fba75684b',),
    'ch30-s5-p-1764e309d3ab': ('ch30-s5-p-fe7bbb36d1e7',),
    'ch30-s5-p-d3683b4ef524': ('ch30-s5-p-90e931c0d11f',),
    'ch30-s7-p-11d5d7ab15f7': (
        'ch30-p-c67b395d36a1',
        'ch30-s7-p-7811d14df22b',
    ),
    'ch30-s7-p-9a41b994a60d': ('ch30-s7-p-09612599c654',),
    'ch30-s8-p-532f5839abdf': (
        'ch30-s9',
        'ch30-s9-p-af40f57c2078',
        'ch30-s9-p-c85202122df4',
        'ch30-s9-p-d389725e6155',
        'ch30-s9-p-e401e0b293e4',
    ),
    'ch31-p-70902451b8f6': ('ch31-p-f5055e311ce4',),
    'ch31-s4-p-11d793466734': (
        'ch31-p-d20dee49670f',
        'ch31-s4-p-fb57311828c8',
    ),
    'ch31-s4-p-2cace0c225ed': ('ch31-s4-p-f6de08d8f7dd',),
    'ch31-s4-p-6df73154213e': ('ch31-s4-p-656a4bda93a6',),
    'ch31-s5-p-198974326452': (
        'ch31-s6',
        'ch31-s6-p-820d2aca5842',
        'ch31-s6-p-83ec41932811',
        'ch31-s6-p-90fb54e760be',
        'ch31-s6-p-ab1bfa56459d',
    ),
    'ch32-p-5e771b5a2797': ('ch32-p-9755cb641fc6',),
    'ch32-s0-p-b22b59f23329': ('ch32-s0-p-62b87f165257',),
    'ch32-s0-p-dbd42d75896f': ('ch32-s0-p-4cca427d99b7',),
    'ch32-s2-p-67a57cf6045a': ('ch32-s2-p-875ba929fa7b',),
    'ch32-s5-p-0b3142d4800e': (
        'ch32-p-a2e666a0a81c',
        'ch32-s5-p-40386c136cbe',
    ),
    'ch32-s6-p-3ecd78fcb152': (
        'ch32-s7',
        'ch32-s7-p-926b0416d915',
        'ch32-s7-p-dbe358089d49',
        'ch32-s7-p-dc9ad9ae7110',
        'ch32-s7-p-eb105febcb93',
    ),
    'ch32-s8-p-d307f8cd04ae': ('ch32-s8-p-c582db984fc6',),
    'ch33-p-fd0f27b2ec89': ('ch33-p-dd31f58422f1',),
    'ch33-s0-p-2f160ea4efd4': ('ch33-s0-p-51e770a3c782',),
    'ch33-s4-p-1e8dd9389303': ('ch33-s4-p-cb6da9f7ea42',),
    'ch33-s4-p-b595a0afdeff': (
        'ch33-p-f2894be0321b',
        'ch33-s4-p-92e0b5bb98fb',
    ),
    'ch33-s5-p-6f748e224af4': (
        'ch33-s6',
        'ch33-s6-p-036473b9e943',
        'ch33-s6-p-115a993a1adb',
        'ch33-s6-p-58121f4a5dc1',
        'ch33-s6-p-659b5612d5b7',
    ),
    'ch34-p-73a85cc653d5': ('ch34-p-1d5f63060e4d',),
    'ch34-p-7b5ce09d1cdf': ('ch34-p-aff714bc2b70',),
    'ch34-s3-p-654da06c5814': ('ch34-s3-p-8500b40bc827',),
    'ch34-s5-p-421477fc0001': (
        'ch34-s5-p-48bf9b485124',
        'ch34-s5-p-4f48759050e2',
        'ch34-s5-p-8e304efdfb0e',
        'ch34-s5-p-cf1478c73b72',
        'ch34-s5-p-ef2f8df9e574',
    ),
    'ch34-s5-p-42641fb1e3a1': ('ch34-p-f4710e443f7b',),
    'ch34-s5-p-c1ccf79a3f43': ('ch34-s5-p-226cec585363',),
    'ch34-s5-p-f1f86156f431': ('ch34-s5-p-c1c20f8d9ab0',),
    'ch34-s6-p-c1e5f2cd66f1': ('ch34-s6-p-a55535ab8337',),
    'ch34-s6-p-f2ea44abd953': (
        'ch34-s7',
        'ch34-s7-p-34c21c625256',
        'ch34-s7-p-416e0b663eb4',
        'ch34-s7-p-5c48eee8faba',
        'ch34-s7-p-71e2de8e0726',
    ),
    'ch35-p-48c43523ff3c': ('ch35-p-d8e83196b190',),
    'ch35-s1-table-p-2b5dc9f59fbe': (
        'ch35-s1-table-p-415cc84aa06d',
        'ch35-s1-table-p-c69606e07072',
        'ch35-s1-table-p-e367b60b3c8a',
    ),
    'ch35-s3b-p-9dcccd7d13dc': (
        'ch35-p-9b6fa689297f',
        'ch35-s3b-p-491a94bc798b',
    ),
    'ch35-s4-p-be8142dd654c': (
        'ch35-s5',
        'ch35-s5-p-1c2568934e81',
        'ch35-s5-p-22ac53cbb9b9',
        'ch35-s5-p-aabe6713fcb3',
        'ch35-s5-p-db9b9d613c39',
    ),
    'ch36-p-bbb26e4200ed': ('ch36-p-4d538f75f94d',),
    'ch36-s0-p-76427eb95f3a': ('ch36-s0-p-58ba2b47f646',),
    'ch36-s6-p-31a83453845f': (
        'ch36-p-df3a59603e6c',
        'ch36-s6-p-bb322f000f4b',
    ),
    'ch36-s7-p-599d6a952764': (
        'ch36-s8',
        'ch36-s8-p-0b61b9004c88',
        'ch36-s8-p-67e0b75fea2f',
        'ch36-s8-p-b7c2f597a8ad',
        'ch36-s8-p-e74a2322bcb9',
    ),
    'ch37-p-85adff14993f': ('ch37-p-95b3504be973',),
    'ch37-s1-p-efe26e005ad6': (
        'ch37-s1-p-282432033bd3',
        'ch37-s1-p-4e9fccd64f60',
        'ch37-s1-p-52b6f424f171',
        'ch37-s1-p-a80f8223bc75',
    ),
    'ch37-s6-p-b338f0fe8494': (
        'ch37-s1-p-628f99171d80',
        'ch37-s6-p-2a98c5a9ee97',
        'ch37-s6-p-3f73ed14826a',
        'ch37-s6-p-41572929e173',
        'ch37-s6-p-643e074bfbc9',
        'ch37-s6-p-aed919885989',
        'ch37-s6-p-b78e8a35a795',
        'ch37-s6-p-beb9c8841d58',
    ),
    'ch37-s7-p-8d65faeef7e1': ('ch37-s7-p-9acab6dd4056',),
    'ch37-s7-p-0720b0504cf8': (
        'ch37-p-ada48e727b10',
        'ch37-s7-p-820703be39bb',
        'ch37-s7-p-ac0719bda51c',
        'ch37-s7-p-b942b9e040ec',
        'ch37-s7-p-c79b5a3c053f',
        'ch37-s7-p-e9ca4d11c521',
    ),
    'ch37-s8-p-a11ddb702a82': (
        'ch37-s9',
        'ch37-s9-p-024109959018',
        'ch37-s9-p-274db7c1a1b4',
        'ch37-s9-p-d18f71409ed4',
        'ch37-s9-p-f57bb7d63f34',
    ),
    'app-a1-p-1454b7b4c5ed': ('app-a1-p-1d5ab3e089fd',),
    'app-a1-s3-p-ab01db71bb9b': ('app-a1-s3-p-98790612fbe8',),
    'app-a1-s3-p-47edd1fa7d55': ('app-a1-s3-p-434651119502',),
    'app-a1-s3-p-7874a81bb15c': ('app-a1-p-a3f104122269',),
    'app-a1-s3-p-e0ef46dd8231': ('app-a1-s3-p-2d7f9d8e698f',),
    'app-a1-s4-p-9dc8633bfec3': (
        'app-a1-s5',
        'app-a1-s5-p-290006c1696d',
        'app-a1-s5-p-32d97ad8e5ad',
        'app-a1-s5-p-a3cdd43c205b',
        'app-a1-s5-p-b5abcb080918',
    ),
    'app-a2-p-265193394e85': ('app-a2-p-1d5ab3e089fd',),
    'app-a2-s3-p-029099f76dd2': ('app-a2-p-f5ce7a1c4884',),
    'app-a2-s4-p-2a9086e2208e': (
        'app-a2-s5',
        'app-a2-s5-p-04a271d11809',
        'app-a2-s5-p-0b32f1a19f00',
        'app-a2-s5-p-132160caa14b',
        'app-a2-s5-p-cba9702f169b',
    ),
    'app-a3-p-115ad51f8583': ('app-a3-p-1d5ab3e089fd',),
    'app-a3-s4-p-2a768e515766': ('app-a3-s4-p-e1d3f6fe668a',),
    'app-a3-s4-p-e8f10891e6d3': ('app-a3-p-9be3efdf0b65',),
    'app-a3-s5-p-4bb9c6994d06': (
        'app-a3-s6',
        'app-a3-s6-p-3a1f7eeca4c7',
        'app-a3-s6-p-3a4b4345aa8c',
        'app-a3-s6-p-9fb9ed2a80e9',
        'app-a3-s6-p-d37065317a0a',
    ),
    'app-a4-p-46f312121646': ('app-a4-p-2bb4c6928d39',),
    'app-a4-p-efc5ceee2a90': ('app-a4-p-0df194c0f0ff',),
    'app-a4-s3-p-75e8ce62a732': ('app-a4-p-2c1478cce465',),
    'app-a4-s4-p-48323fa17e09': (
        'app-a4-s5',
        'app-a4-s5-p-1787f94974d9',
        'app-a4-s5-p-712f55a274d4',
        'app-a4-s5-p-7430c16ae083',
        'app-a4-s5-p-796a74501523',
    ),
    'app-a5-p-b400e957647f': ('app-a5-p-0df194c0f0ff',),
    'app-a5-p-c4e2fe04a217': ('app-a5-p-ba7d1d4d0233',),
    'app-a5-s3-p-cccd343ea9b1': ('app-a5-p-2a09b8d24d9f',),
    'app-a5-s3-p-f4fc2f57be76': ('app-a5-s3-p-f289959d5e6c',),
    'app-a5-s4-p-1c89ab580bd7': (
        'app-a5-s5',
        'app-a5-s5-p-7b29aa676204',
        'app-a5-s5-p-a30f512bb0b4',
        'app-a5-s5-p-cbd1eb89b240',
        'app-a5-s5-p-cd3cc1bd2234',
    ),
    'app-a5-s4-p-adeebc2e6246': ('app-a5-s4-p-717762d6df16',),
    'app-a6-p-65d56e4c943a': ('app-a6-p-0df194c0f0ff',),
    'app-a6-s1-p-0cdbaaa8b274': ('app-a6-s1-p-49baaa5adcca',),
    'app-a6-s2-p-aae2edfb49d0': ('app-a6-s2-p-73b0ce05cf45',),
    'app-a6-s3-p-a417bbd05ecf': ('app-a6-s3-p-a76cf6b8d98e',),
    'app-a6-s3-p-bd5ae91a6587': ('app-a6-p-1b6574a2f7ae',),
    'app-a6-s4-p-2d3a3b5bec60': (
        'app-a6-s5',
        'app-a6-s5-p-229b2e4e03f2',
        'app-a6-s5-p-7c4b2ff45d14',
        'app-a6-s5-p-b16440a02bd3',
        'app-a6-s5-p-bd054fa9000c',
    ),
    'app-a7-p-2ada84b1d3ca': (
        'app-a7-p-0df194c0f0ff',
        'app-a7-p-c62082fdb8be',
    ),
    'app-a7-s3-p-6221cc86b963': ('app-a7-s3-p-6a101a353a9f',),
    'app-a7-s3-p-ce728dc115a6': ('app-a7-s3-p-a50c7ab7e1a0',),
    'app-a7-s4-p-28b11e08602e': (
        'app-a7-s5',
        'app-a7-s5-p-7c42ebd4d263',
        'app-a7-s5-p-8f2ada2b4881',
        'app-a7-s5-p-a0c34ca0b58e',
        'app-a7-s5-p-b1a33e869e21',
    ),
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
