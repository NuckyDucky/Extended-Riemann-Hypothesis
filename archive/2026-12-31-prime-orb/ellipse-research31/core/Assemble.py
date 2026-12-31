from pathlib import Path
import re,hashlib,json
root=Path(__file__).resolve().parent
inputs=['rows/Rows31','crt/Means31','interval/Round31','layers/Layers31','concave/Alt31','finite/Finite31','signed/Signed31']
headers=[];parts=[];used={};manifest={}
for name in inputs:
    p=root.parent/(name+'.lean')
    manifest[name]=hashlib.sha256(p.read_bytes()).hexdigest()
    text=p.read_text(encoding='utf-8-sig')
    headers.extend(re.findall('^import .*',text,re.M))
    text=re.sub('^import .*\n','',text,flags=re.M)
    if name.startswith('finite/'):
        text=re.sub(r'theorem row_identity .*?\nnamespace Short','namespace Short',text,flags=re.S)
    def once(m):
        key=m[1]; v=re.sub(r'\s','',m[0])
        if key in used:
            assert used[key]==v,(key,v,used[key])
            return ''
        used[key]=v
        return m[0]
    text=re.sub(r'^def (normRow|row|mean|len|shift|lo|hi) .*$',once,text,flags=re.M)
    parts.append('/- From '+name+'.lean -/\n'+text.strip()+'\nend\n')
out='\n'.join(dict.fromkeys(headers))+'\n\n'+'\n'.join(parts)
(root/'Sharp31.lean').write_text(out+'\n'+(root/'Conclusion.txt').read_text(encoding='utf-8-sig'),encoding='utf-8')
(root/'Inputs.json').write_text(json.dumps(manifest,indent=2))

