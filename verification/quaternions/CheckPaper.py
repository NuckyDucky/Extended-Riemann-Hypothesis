"""Check the self-contained submission and the published verification records."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / 'docs/preprints/2027-01-01-quaternions'
E = HERE / 'evidence'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


m = json.loads((E / 'Pins.json').read_bytes())
a = json.loads((E / 'Closure.json').read_bytes())
proof = HERE / 'proofs/PaperComplete.lean'
require(m['source'] == a['source'] == digest(proof), 'Lean source mismatch')
require(digest(PAPER / 'Quaternions.tex') == m['tex'], 'TeX digest mismatch')
require(digest(PAPER / 'Quaternions.pdf') == m['pdf'], 'PDF digest mismatch')
require(digest(E / 'Local.txt') == digest(E / 'Replay.txt') == m['local_log'], 'Transcript mismatch')
require(a['all_constants']['passed'] and a['theorem_closure']['passed'], 'Incomplete recorded audit')
require(a['missing_edges'] == 0 and not a['all_constants']['forbidden'], 'Dependency audit mismatch')
names = json.loads((HERE / 'Reports.json').read_bytes())
require(len(names) == len(set(names)) == 231 and set(names) <= a['roots'].keys(), 'Missing report')
require(len(a['roots']) == 369 and all(x['passed'] for x in a['roots'].values()), 'Failed audit')
require(len(re.findall(rb'^(?:private )?theorem ', proof.read_bytes(), re.M)) == 194, 'Theorem count')
for key, count in [('nodes',125851), ('edges',4070817)]:
    require(a['graph_stats'][key] == count and f'{count:,}' in (PAPER/'Quaternions.tex').read_text(), key)
for name, row in json.loads((E/'RootPaths.json').read_bytes()).items():
    require(row['graph_sha256'] == a['graph'] and row['required_status']=='found'
            and not row['truncated'] and row['missing_count']==0 and row['graph_complete']
            and row['graph_axiom_policy']=='pass' and not row['forbidden_hits'], name)
cycles = json.loads((E/'Cycles.json').read_bytes())
require(cycles['graph']==a['graph'] and all('theorem' not in c.values() for c in cycles['components']),
        'Cycle classification mismatch')
with zipfile.ZipFile(PAPER / 'Quaternions-source.zip') as z:
    require(sorted(z.namelist()) == ['Quaternions.tex', 'anc/Check.py', 'anc/CheckRoots.py'], 'ZIP inventory')
    for member in z.namelist():
        require(z.read(member) == (PAPER / Path(member).name).read_bytes(), member)
for script in ['Check.py','CheckRoots.py']:
    subprocess.run([sys.executable, '-I', '-B', str(PAPER / script)], check=True)
print('Verified submission, exact source hash, arithmetic examples and recorded audit.')
