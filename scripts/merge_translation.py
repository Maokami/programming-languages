"""Merge a verified, maintainer-approved AI chapter at the reviewed commit."""
import os
import subprocess
from pathlib import Path

from reader_feedback import REPO, api, pages
from translation_intake import MANUSCRIPT, TERM_FILES, fingerprint, trusted_translation



def chapter_only(files):
    names = [f['filename'] for f in files]
    return (sum(bool(MANUSCRIPT.fullmatch(name)) for name in names) == 1
            and all(MANUSCRIPT.fullmatch(name) or name in TERM_FILES for name in names)
            and all(f['status'] in ('added', 'modified') for f in files))


def owner_review(review):
    user = review.get('user') or {}
    return user.get('type') == 'User' and user.get('login', '').lower() == REPO.split('/')[0].lower()


def verified_status(statuses):
    latest = next((s for s in statuses if s['context'] == 'Textbook verification'), None)
    if latest and latest['state'] == 'success' and (latest.get('creator') or {}).get('login') == 'github-actions[bot]':
        return latest
    return None


def owner_approved(reviews, sha):
    for review in reversed(reviews):
        if not owner_review(review):
            continue
        if review['state'] in ('APPROVED', 'CHANGES_REQUESTED', 'DISMISSED'):
            return review['state'] == 'APPROVED' and review['commit_id'] == sha
    return False


def merge_one():
    root = f'repos/{REPO}'
    for pr in pages(f'{root}/pulls?state=open&base=main'):
        if pr['draft'] or not trusted_translation(pr):
            continue
        pull = f'{root}/pulls/{pr["number"]}'
        sha = pr['head']['sha']
        if not owner_approved(pages(f'{pull}/reviews'), sha):
            continue
        files = pages(f'{pull}/files')
        if not chapter_only(files):
            continue
        # The existing trusted book job posts this commit status on AI-authored PRs.
        statuses = pages(f'{root}/commits/{sha}/statuses')
        if not verified_status(statuses):
            continue
        state = fingerprint(files, pr)
        if state != 'current':
            message = f'PR #{pr["number"]} fingerprint: {state}. Merge held.'
            print(message)
            if os.environ.get('GITHUB_STEP_SUMMARY'):
                with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
                    print(message, file=out)
            continue
        # The workflow checked out the base by name. Discard this decision if
        # another merge advanced the base while we were reading reviews/files.
        local_base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
        if api(f'{root}/git/ref/heads/main')['object']['sha'] != local_base:
            print('Translation base changed during review. Waiting for a fresh check.')
            continue
        # GitHub also enforces the live code-owner decision, checks and expected head.
        env = os.environ.copy()
        if env.get('MERGE_GH_TOKEN'):
            env['GH_TOKEN'] = env['MERGE_GH_TOKEN']
        subprocess.run(['gh', 'api', '--method', 'PUT', f'{pull}/merge',
                        '-f', 'merge_method=squash', '-f', f'sha={sha}'], check=True, env=env)
        print(f'Merged chapter PR #{pr["number"]} at {sha}.')
        return True
    print('No ready translation with owner approval and successful verification at its current head.')
    return False


def main():
    merged = merge_one()
    source = 'app' if os.environ.get('MERGE_GH_TOKEN') else 'github_actions'
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print(f'merged={str(merged).lower()}', file=out)
        print(f'token_source={source}', file=out)
    if merged and os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
            print(f'token_source={source}', file=out)


if __name__ == '__main__':
    main()
