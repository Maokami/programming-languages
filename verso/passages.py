"""Add addressable passages to Verso's chapter HTML, before adding reader controls."""
import hashlib
from html import unescape
import re

# Verso emits paragraphs and code listings as complete p/pre elements.
ELEMENT = re.compile(r'<h[1-3]\b[^>]*\bid="(?P<section>[^"]+)"[^>]*>|'
                     r'<(?P<tag>p|pre)(?P<attrs>\s[^>]*|)>(?P<body>.*?)</(?P=tag)>', re.S)
LABEL = re.compile(r'<strong>\s*(Definition|Lemma|Theorem|Proposition|Corollary|Example|Exercise)'
                   r'\s+((?:A\.)?\d+(?:\.\d+)+)\b')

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
}

# Keep previously published anchors in Chapters 2, 3, 7-13, 26, and Appendix A
# pointing to the same result after renumbering, while letting new links use the current ID.
PUBLISHED_ALIASES = {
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
    # Relocated Fold chapter (old Ch. 13 -> Ch. 26).
    'ch26-s2-p-theorem-26-1': ('ch13-s2-p-theorem-13-1',),
    'ch26-notes-p-theorem-26-1': ('ch13-notes-p-theorem-13-1',),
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
}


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
