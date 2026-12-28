"""Use the original checker with read-only comparisons for its two generated tables."""
from pathlib import Path
from unittest.mock import patch
import runpy,sys,hashlib
D = Path(__file__).resolve().parent.parent/'orb-arithmetic27'
audit = D/'RateAudit.py'
def compare(p,s,**kw):
    if p not in (D/'rate/closures.tsv',D/'rate/axioms.tsv'):
        raise RuntimeError(f'Unexpected output: {p}')
    if p.read_text(encoding='utf-8-sig')!=s:
        raise RuntimeError(f'Saved table mismatch: {p}')
    print(f'MATCH {p.name} {hashlib.sha256(p.read_bytes()).hexdigest()}')
    return len(s)
sys.argv = [str(audit), '--live']
with patch.object(Path,'write_text',compare):
    runpy.run_path(str(audit),run_name='__main__')
