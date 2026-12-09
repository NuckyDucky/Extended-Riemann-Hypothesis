import re,sys
from pathlib import Path
src,log=map(Path,sys.argv[1:])
names=re.findall(r"^#print axioms (\S+)",src.read_text(),re.M)
assert names,src
s=log.read_text()
assert "sorryAx" not in s and "declaration uses 'sorry'" not in s
allowed={"propext","Classical.choice","Quot.sound"}
for name in names:
    m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s)
    if m:
        assert {x.strip() for x in m.group(1).split(",") if x.strip()} <= allowed,(name,m.group(1))
    else:
        assert f"'{name}' does not depend on any axioms" in s,name
print("AXIOM_ALLOWLIST_PASS",len(names))
