"""Preserve the first-pass claim and authenticate later changes separately."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'formal-target-integration'))
import verify_staging as v

# The last reviewed 4.37 tree, before enabling both main workflow triggers.
REVIEWED = 'e007637e1297e1059633250ded7e336ada4142f1'


def check():
    plan = json.loads((v.HERE / 'first-pass-migration.json').read_text())
    base = v.tree(plan['mainBase'])
    activated = v.tree(v.ACTIVATION)
    live = v.tree('HEAD')
    for filename in ['first-pass-migration.json', 'revision-snapshots.json',
                     'source-context-activation.json']:
        key = 'verification/formal-target-integration/' + filename
        v.require(live[key] == activated[key], 'Changed first-pass manifest: ' + key)
    activated = v.verify_context_activation(activated)
    current = v.publication_projection(base, activated, v.verify_context_activation(live))
    reviewed = v.verify_context_activation(v.tree(REVIEWED))
    pins = {p['commit']: v.tree(p['commit']) for p in plan['pins']}
    # All existing staging checks still see actual origin trees and snapshots.
    # Only a base path already changed in the reviewed port can be projected.
    changed = []
    for path, value in base.items():
        if path in v.PUBLICATIONS or reviewed.get(path) == value:
            continue
        v.require(current.get(path) == reviewed.get(path), 'Unreviewed change: ' + path)
        v.require(activated.get(path) == value, 'Unexpected staging value: ' + path)
        current[path] = value
        changed.append(path)
    print('REVIEWED_POST_ACTIVATION_CHANGES', REVIEWED, sorted(changed))
    v.verify_stage(plan, base, current, pins)


if __name__ == '__main__':
    for ancestor in (v.ACTIVATION, REVIEWED):
        subprocess.run(['git', 'merge-base', '--is-ancestor', ancestor, 'HEAD'], check=True)
    check()
