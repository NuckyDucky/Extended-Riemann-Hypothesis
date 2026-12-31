from pathlib import Path
import json,re
roots=[Path(x) for x in json.loads(Path('work/ellipse-inverse30/Libs.json').read_text())]
source_root=Path('L37/revision-work/verification')
idx={}
for p in Path('L37/revision-work').rglob('*.lean'):idx.setdefault(p.stem,[]).append(p)
def find(s):
    direct=Path("L37/revision-work/lean-ideal73")/(s.replace(".","/")+".lean")
    if direct.exists():return direct
    matches=idx.get(s.split(".")[-1],[])
    if len(matches)==1:return matches[0]
    print("Unresolved",s,matches,file=__import__("sys").stderr);return None
queue=['EllipseInverse']
done={}
while queue:
    n=queue.pop()
    if n in done:continue
    src=find(n)
    if src is None:continue
    imports=re.findall(r'^import ([A-Za-z0-9_.]+)',src.read_text(encoding='utf-8'),re.M)
    done[n]=imports
    queue.extend(x for x in imports if not x.startswith(('Mathlib','Std','Lean','Batteries')))
print(json.dumps(done,indent=2))





