import hashlib,json
from pathlib import Path
root=Path('../../../L37/day19/unified20')
man=json.load(open(root/'verified5214.json'))
out=[]
for key,line in [('Primes.Digit.Defs',42),('Price.ProductFormula',74),('Activation.Sample',23),('Activation.Extraction.Reduction',18)]:
 module='OAI.NumberTheory.ExtendedRiemannHypothesis.'+key
 row=man[module]
 src=Path(row['source'])
 obj=root/'lib'/Path(*module.split('.')).with_suffix('.olean')
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 out.append(dict(module=module,line=line,source=str(src),source_sha256=sha(src),source_match=sha(src)==row['sha'],binary=str(obj.resolve()),binary_sha256=sha(obj),binary_match=sha(obj)==row["family"][str(src.with_suffix('.olean'))]))
print([(r['module'],r['source_match'],r['binary_match']) for r in out])
Path('PriceDefinitions.json').write_text(json.dumps(out,indent=2))
