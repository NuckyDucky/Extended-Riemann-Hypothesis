"""Restore reviewed 4.35 inputs only in a disposable runner checkout."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

RELEASE = '6584c1cadce594c7926352edd0c0600e93ffeaf4'
HISTORY = Path('.replay-435')
OAI = 'vendor/openai-math/lean/OAI/'
PIN = json.loads(Path(__file__).with_name('inputs.json').read_text())
SCOPES = {
    'standalone': ['comparison', 'upstream'],
    'channels': ['channel', 'comparison'],
    'mathlib': ['lake', 'channel', 'comparison'],
    'spectrum': ['lake', 'comparison'],
    'windows': ['windows', 'channel'],
    'dwork': ['lake', 'dwork'],
    'returns': ['lake', 'returns'],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def paths(scope):
    return sorted({p for group in SCOPES[scope] for p in PIN[group]})


def apply(scope, root, history):
    # Check every live and historical file before replacing the first input.
    writes = {}
    for group in SCOPES[scope]:
        for name, expected in PIN[group].items():
            path = root / name
            require(path.resolve().is_relative_to(root) and not path.is_symlink(), name)
            current = path.read_bytes().replace(b'\r\n', b'\n')
            old = (history / name).read_bytes().replace(b'\r\n', b'\n')
            if group == 'dwork' and name == 'verification/dwork-cylinder/CylinderDworkWeights.lean':
                # Authenticate the original historical input, then apply only the
                # reviewed tactic substitutions. Require the live source to match.
                require(hashlib.sha256(old).hexdigest() == expected[1],
                        f'Unexpected historical source: {name}')
                substitutions = [
                    ("  field_simp\n  <;> ring", "  field_simp; ring"),
                    ("  · linarith only [hle]", "  · calc\n      1/p^2 + 1/(p*(p^2-1)) ≤ 1/p^2 + 1/p^2 := add_le_add le_rfl hle\n      _ = 2/p^2 := by ring"),
                ]
                repaired = old.decode('utf-8')
                for before, after in substitutions:
                    require(repaired.count(before) == 1, f'Unexpected patch context: {name}')
                    repaired = repaired.replace(before, after, 1)
                repaired = repaired.encode('utf-8')
                require(current == repaired, f'Unexpected repaired live source: {name}')
                writes[path] = repaired
            else:
                require([hashlib.sha256(b).hexdigest() for b in (current, old)] == expected,
                        f'Unexpected current or historical source: {name}')
                writes[path] = old
    if scope == 'standalone':
        ledger = root / 'verification/cylinder-channels/comparison/axis/evidence/sources.json'
        modules = json.loads(ledger.read_bytes())['modules']
        for name, row in modules.items():
            if not name.startswith('OAI.'):
                continue
            relative = 'vendor/openai-math/lean/' + name.replace('.', '/') + '.lean'
            path = root / relative
            require(path.resolve().is_relative_to(root) and not path.exists(), relative)
            body = (history / relative).read_bytes().replace(b'\r\n', b'\n')
            require(hashlib.sha256(body).hexdigest() == row['upstream'], name)
            writes[path] = body
        require(len(writes) == len(paths(scope)) + 1009, 'Unexpected upstream inventory')
    for path, body in writes.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
    print('Historical inputs', scope, RELEASE, len(writes))


if __name__ == '__main__':
    mode, scope = sys.argv[1:]
    if mode == 'paths':
        for name in paths(scope):
            print('/' + name)
        if scope == 'standalone':
            print('/' + OAI)
    elif mode == 'apply':
        import os
        require(os.getenv('GITHUB_ACTIONS') == 'true', 'CI workspace only')
        sha = subprocess.check_output(['git', '-C', HISTORY, 'rev-parse', 'HEAD'], text=True)
        require(sha.strip() == RELEASE, 'Unrecognized source revision')
        apply(scope, Path.cwd(), HISTORY)
    else:
        raise ValueError(mode)
