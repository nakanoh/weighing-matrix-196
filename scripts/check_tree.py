"""Check the complete Git index before installing the Lean toolchain."""
from pathlib import Path
import re
import subprocess

tracked = subprocess.check_output(['git', 'ls-files', '-z']).decode().split('\0')[:-1]
required = {'README.md', 'LICENSE', 'formalization.yaml', 'comparator.json',
            'Challenge.lean', 'Solution.lean', 'lakefile.toml', 'SHA256SUMS'}
missing = required.difference(tracked)
if missing:
    raise SystemExit(f'Missing submission files: {sorted(missing)}')

excluded = re.compile(
    r'(^|/)(\.lake|\.elan|\.venv|\.cache|__pycache__|\.ssh|\.gh|node_modules|tmp)(/|$)'
    r'|(^|/)(\.env(\..*)?|\.DS_Store|\.netrc|\.git-credentials|hosts\.yml|audit-ci\.txt|'
    r'id_rsa|id_ed25519|credentials(\.json)?|secrets?\..+)$'
    r'|(~|\.(tmp|bak|swp|pyc|olean|ilean|pem|p12|key|bundle|zip|log))$', re.I)
secret = re.compile(
    rb'-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----'
    rb'|gh[pousr]_[A-Za-z0-9_]{30,}|github_pat_[A-Za-z0-9_]{40,}'
    rb'|(?:AKIA|ASIA)[0-9A-Z]{16}|sk-[A-Za-z0-9_-]{30,}'
    rb'|https?://[^\s/@]+:[^\s/@]+@'
    rb'|(?i:(?:password|api[_-]?key|access[_-]?token|client[_-]?secret)\s*[:=]\s*["\x27]?[\w./+-]{12,})')
for name in tracked:
    path = Path(name)
    if path.is_symlink() or not path.is_file() or excluded.search(name):
        raise SystemExit(f'Unexpected file: {name}')
    if secret.search(path.read_bytes()):
        raise SystemExit(f'Possible credential in {name}')

# Require a single checksum for every tracked file except the manifest itself.
entries = Path('SHA256SUMS').read_text().splitlines()
if [line[66:] for line in entries] != sorted(set(tracked) - {'SHA256SUMS'}):
    raise SystemExit('SHA256SUMS must cover the tracked files in sorted order')
print(f'PASS: {len(tracked)} regular files, no credential or temporary file matches.')
