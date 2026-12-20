"""Install the pinned Lean toolchain and materialize the Pages build's Lake packages."""

import argparse
import json
import re
import shutil
import subprocess
import time
from collections.abc import Callable
from pathlib import Path
from tempfile import TemporaryDirectory

VERSO = Path(__file__).resolve().parents[1] / 'verso'
ELAN_VERSION = 'v4.5.0'
ELAN_ARCHIVE = (
    f'https://github.com/leanprover/elan/releases/download/{ELAN_VERSION}/'
    'elan-x86_64-unknown-linux-gnu.tar.gz'
)
RETRY_DELAYS = (15, 30)
# Match diagnostics from the download tools. Lake can also emit Lean diagnostics
# while loading lakefile.lean, so bare words like "timeout" are insufficient.
TRANSIENT = re.compile(
    r"^(?:fatal: unable to access 'https?://[^']+': (?:"
    r'The requested URL returned error: 5\d\d\b|Could not resolve (?:host|proxy):|'
    r'Failed to connect to|(?:SSL connection|Connection|Operation) time(?:d out|out)|'
    r'Connection reset by peer|Recv failure: Connection reset by peer)'
    r'|error: RPC failed; (?:HTTP 5\d\d\b|curl (?:18|28|52|56)\b)'
    r'|fatal: (?:early EOF|the remote end hung up unexpectedly)\b'
    r'|curl: \((?:6|7|18|28|52|56)\)|curl: \(22\) The requested URL returned error: 5\d\d\b'
    r'|(?:error: |info: )?caused by: (?:'
    r'http request returned an unsuccessful status code: 5\d\d\b|'
    r'\[(?:6|7|18|28|52|56)\]))',
    re.MULTILINE | re.IGNORECASE,
)


def retry_download(
    command: list[str], cwd: Path, cleanup: Callable[[], None] | None = None,
) -> int:
    for attempt in range(len(RETRY_DELAYS) + 1):
        with subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, errors='replace') as process:
            assert process.stdout is not None
            transient = False
            for line in process.stdout:
                print(line, end='', flush=True)
                transient |= bool(TRANSIENT.match(line.strip()))
            status = process.wait()
        if status == 0 or not transient or attempt == len(RETRY_DELAYS):
            return status
        delay = RETRY_DELAYS[attempt]
        print(f'{command[0]}: download failed (exit {status}), retrying in {delay}s', flush=True)
        time.sleep(delay)
        if cleanup is not None:
            cleanup()
    raise AssertionError('retry loop must return after the last attempt')


def clean_incomplete_packages(project: Path) -> None:
    packages = project / '.lake/packages'
    if packages.is_symlink() or packages.parent.is_symlink():
        raise ValueError(f'unsafe Lake package directory: {packages}')
    manifest = json.loads((project / 'lake-manifest.json').read_text())
    for package in manifest['packages']:
        if package['type'] != 'git':
            continue
        name = package['name']
        if not re.fullmatch(r'[\w-]+', name):
            raise ValueError(f'invalid Lake package name: {name}')
        path = packages / name
        if not path.exists():
            continue
        # Check for a repository of its own before asking git, which otherwise
        # walks up into the textbook checkout for an interrupted clone.
        if (path / '.git').exists():
            head = subprocess.run(['git', 'rev-parse', '--verify', 'HEAD'], cwd=path,
                                  capture_output=True, text=True, check=False)
            if (head.returncode == 0 and head.stdout.strip() == package['rev']
                    and subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'],
                                       cwd=path, check=False).returncode == 0):
                continue
        print(f'Removing incomplete Lake package {name}', flush=True)
        shutil.rmtree(path)


def materialize(project: Path) -> int:
    # Lake loads the workspace from the lockfile before running true. The
    # textbook build stays outside the retry loop.
    return retry_download(['lake', 'env', 'true'], project, lambda: clean_incomplete_packages(project))


def install_toolchain(project: Path) -> int:
    elan = Path.home() / '.elan/bin/elan'
    if not elan.is_file():
        with TemporaryDirectory() as work:
            directory = Path(work)
            archive = directory / 'elan.tar.gz'
            status = retry_download(
                ['curl', '-fsSL', '--connect-timeout', '30', '--max-time', '120',
                 '-o', str(archive), ELAN_ARCHIVE], directory,
            )
            if status:
                return status
            subprocess.run(['tar', '-xzf', str(archive)], cwd=directory, check=True)
            subprocess.run([str(directory / 'elan-init'), '-y', '--no-modify-path',
                            '--default-toolchain', 'none'], check=True)
    toolchain = (project / 'lean-toolchain').read_text().strip()
    return retry_download([str(elan), 'toolchain', 'install', toolchain], project)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=('toolchain', 'materialize'))
    stage = parser.parse_args().stage
    raise SystemExit(install_toolchain(VERSO) if stage == 'toolchain' else materialize(VERSO))
