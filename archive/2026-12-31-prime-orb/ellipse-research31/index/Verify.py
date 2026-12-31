"""Reconstruct the local proof index. Reads source, logs and local captures only.
Run with the repository's pinned Windows Python. No Lean or network invocation.
"""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from collections import Counter, defaultdict
import os, json, re, sys

OUT=Path(__file__).resolve().parent
ROOT=OUT.parent
STORE=ROOT.parent/'lean-research-engine/.data/projects'
STABLE=ROOT.parents[1]/'L37/stable/.lake/packages'
PKGS=sorted(d/'.lake/build/lib/lean' for d in STABLE.iterdir() if (d/'.lake/build/lib/lean').is_dir())
if not __debug__: raise RuntimeError('Run without optimization')
def read(p):return Path(p).read_text('utf-8-sig')
def load(p):return json.loads(read(p))
def rel(p):return p.relative_to(ROOT).as_posix()
@lru_cache(None)
def hashfile(p):
    with Path(p).open('rb') as f:
        h=sha256()
        for block in iter(lambda:f.read(1048576),b''):h.update(block)
        return h.hexdigest()
def paths(ext):
    return sorted(p for p in ROOT.rglob('*.'+ext) if rel(p).split('/')[0]!='index' and not rel(p).startswith('openai/pin/'))
def mask(text):
    # Keep offsets and newlines stable under Lean's nested block comments.
    a=list(text)
    level=i=0
    while i<len(a):
        if not level and text.startswith('--',i):
            j=text.find('\n',i)
            if j<0:j=len(a)
            a[i:j]=' '*(j-i); i=j;continue
        if text.startswith('/-',i):
            level+=1;a[i:i+2]='  ';i+=2;continue
        if level and text.startswith('-/',i):
            level-=1;a[i:i+2]='  ';i+=2;continue
        if level and a[i]!='\n':a[i]=' '
        i+=1
    assert level==0
    return ''.join(a)

DECL=re.compile(r'(?:(private|local|noncomputable) )?(theorem|def|instance|lemma|abbrev|inductive|structure|axiom|opaque|class) ([^\s(:{]+)')
def parse(src):
    clean=mask(src)
    # Every top-level command in this collection starts in column 1.
    commands=list(re.finditer(r'^\S.*',clean,re.M))
    ns='';variables=[];stack=[];ds=[];imports=[];prints=[];omit=''
    for i,m in enumerate(commands):
        s=m[0].strip()
        line=src.count('\n',0,m.start())+1
        if s.startswith('import '):imports.append(s.split()[1]);continue
        if s.startswith('#print axioms '):prints.append(s.split()[2]);continue
        if s.startswith('namespace ') or s in ('section','noncomputable section'):
            stack.append((ns,variables.copy()))
            if s.startswith('namespace '):ns+=s.split()[1]+'.'
            continue
        if s.split()[0]=='end':
            if s!='end':assert ns.endswith(s.split()[1]+'.'),s
            ns,variables=stack.pop();continue
        if s.startswith(('variable ','local notation ')):variables.append(s);continue
        if s.startswith('omit '):omit=s;continue
        if s.startswith(('open ','set_option ')):continue
        d=DECL.match(s)
        assert d,(line,s)
        mod,kind,name=d.groups()
        name=ns+name
        stop=commands[i+1].start() if i+1<len(commands) else len(src)
        fragment=clean[m.start():stop].rstrip()
        if kind in ('structure','inductive','class'):
            signature=fragment
        else:
            # Skip assignments in let-bindings inside theorem statements.
            cut=None
            for z in re.finditer(':=',fragment):
                head=fragment[:z.start()]
                if len(re.findall(r'\blet\b',head))==head.count(':='):
                    cut=z.start();break
            if cut is None:
                assert kind=='def' and re.search(r'\n +\|',fragment),fragment
                cut=re.search(r'\n +\|',fragment).start()
            signature=fragment[:cut].rstrip()
        signature='\n'.join(t.rstrip() for t in signature.splitlines())
        ds.append(dict(name=name,kind=kind,modifier=mod,line=line,section_variables=variables.copy(),omit=omit,signature=signature,
                       definition=fragment if kind in ('def','instance','abbrev') else None))
        omit=''
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b',clean)
    return dict(imports=imports,prints=prints,declarations=ds)

def loginfo(p):
    t=read(p)
    reports=[]
    for m in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",t,re.M):
        reports.append(dict(name=m[1],axioms=m[2].split(', ') if m[2] else []))
    assert len(reports)==t.count('depends on axioms:')+t.count('does not depend on any axioms'),p
    errors=[l for l in t.splitlines() if re.search(r': error(?:\([^)]*\))?:|^error:|Traceback |^PermissionError:',l)]
    warnings=t.count('warning:')
    lean=t.startswith('Lean (version 4.37.0,')
    forbidden=sorted({a for r in reports for a in r['axioms']}-{'propext','Classical.choice','Quot.sound'})
    if not lean and not reports:status='unrelated'
    elif errors or 'sorryAx' in t:status='failed'
    elif not lean or not reports or forbidden:status='unverified'
    else:status='candidate'
    return dict(log=rel(p),sha256=hashfile(p),status=status,errors=len(errors),first_error=errors[0][:350] if errors else None,
                warnings=warnings,forbidden=forbidden,reports=reports)
def imports(names,libs):
    result=[]
    for name in names:
        suffix=Path(*name.split('.')).with_suffix('.olean')
        hit=next((base/suffix for base in [*PKGS,*map(Path,libs)] if (base/suffix).is_file()),None)
        result.append(dict(module=name,file=str(hit) if hit else None,sha256=hashfile(hit) if hit else None))
    return result

def assemble():
    logs={rel(p):loginfo(p) for p in paths('log')}
    units={}; issues=[]; limited=[]
    for p in paths('lean'):
        key=sha256(os.path.normcase(str(p.resolve())).encode()).hexdigest()
        directory=STORE/'checked'/key
        live=hashfile(p)
        pointer=directory/(live+'.latest')
        current=read(pointer).strip() if pointer.exists() else None
        if not current:issues.append('No latest capture for '+rel(p))
        for f in sorted(directory.glob('*/receipt.json')):
            cap=load(f)
            if Path(cap['source'])!=p or cap['module']!=p.stem:continue
            sha=cap['sha256']
            active=live==sha
            archived=STORE/'source'/sha[:2]/sha
            src=p if active else archived
            if not src.is_file() or hashfile(src)!=sha:
                if not active and sha=='cbafc77e32fa6e9c64c79329829dcafd48b40b3eaf25744a7b31991a69ce0cc3':
                    parts={k:hashfile(f.parent/k) for k in cap['parts']}
                    assert p.stem=='Perturb31' and parts==cap['parts'] and 'Perturb31.olean' in parts
                    l=rel(p.with_name('Perturb1.log'))
                    item=logs[l]
                    names=[r['name'] for r in item['reports']]
                    assert names==['SuperZeta.UnitGrid31.'+k for k in ['Energy']*3+['act_add','perturb_iff','perturbed_interval']]
                    assert item['status']=='candidate'
                    item['status']='historical draft'
                    limited.append(dict(producer=rel(p),source_sha256=sha,receipt=str(f),
                        receipt_sha256=hashfile(f),libraries=cap['libraries'],parts=parts,log=l,
                        reason='Archived source unavailable. The log repeats Energy three times. No individual reports for the three Energy lemmas.'))
                    continue
                issues.append('Unavailable source '+str(f));continue
            latest=active and f.parent.name==current
            if sha not in units:
                parsed=parse(read(src))
                units[sha]=dict(module=p.stem,source_sha256=sha,current=active,source=rel(p) if active else str(src),
                                **parsed,checks=[])
            u=units[sha]
            assert u['module']==p.stem
            if active:u.update(current=True,source=rel(p))
            parts={k:hashfile(f.parent/k) for k in cap['parts']}
            obj=p.stem+'.olean'
            assert parts==cap['parts'] and obj in parts
            compatible=[]
            for log,l in logs.items():
                if (ROOT/log).parent!=p.parent or l['status'] not in ('candidate','matched'):continue
                if p.stem=='Joint31' and Path(log).name!=('CheckPinned.log' if f.parent.name.startswith('b-') else 'Check1.log'):continue
                names=[r['name'] for r in l['reports']]
                if len(names)==len(u['prints']) and all(a==b or a.endswith('.'+b) for a,b in zip(names,u['prints'])):
                    compatible.append(log)
            log=compatible[0] if len(compatible)==1 else None
            if not log:issues.append('Log ambiguity '+str(f)+' '+str(compatible))
            else:
                assert logs[log]['status']=='candidate',log
                logs[log].update(status='matched',source_sha256=sha)
            if p.stem=='Joint31':
                libfile=ROOT/('matrix/JointInputs.json' if f.parent.name.startswith('b-') else 'matrix/JointInputsBefore.json')
                libs=load(libfile)
                if isinstance(libs,dict):libs=load(libs['evidence']['receipt'])['libraries']
                assert cap['libraries']==libs
            ins=imports(u['imports'],cap['libraries'])
            for item in ins:
                if not item['file']:issues.append('Unresolved '+item['module']+' for '+rel(p))
            u['checks'].append(dict(producer=rel(p),current=active,latest=latest,log=log,object_sha256=parts[obj],
                receipt=str(f),receipt_sha256=hashfile(f),parts=parts,libraries=cap['libraries'],resolved_imports=ins))
        if not any(ch['latest'] and ch['producer']==rel(p) for ch in units.get(live,{}).get('checks',[])):
            issues.append('No verified latest check '+rel(p))
    for log,l in logs.items():
        if l['status'] in ('candidate','unverified'):issues.append('Unmatched log '+log)
    for u in units.values():
        u['checks'].sort(key=lambda c:(not c['latest'],c['producer']))
        check=u['checks'][0]
        if u['current']:u['source']=check['producer']
        reported=[r['name'] for r in logs[check['log']]['reports']] if check['log'] else []
        u['report_names']=reported
        u['external_or_unmatched_reports']=sorted(set(reported)-{d['name'] for d in u['declarations']})
        for d in u['declarations']:d['printed']=d['name'] in reported
    return dict(units=sorted(units.values(),key=lambda u:(u['module'],not u['current'])),logs=logs,issues=issues,limited_evidence=limited)
def chapter(u):
    return u['module']+('' if u['current'] else '-'+u['source_sha256'][:12])+'.md'
def totals(d):
    us=d['units'];curr=[u for u in us if u['current']]
    logs=d['logs']
    matched=[l for l in logs.values() if l['status']=='matched']
    checks=[c for u in us for c in u['checks']]
    def summary(units):
        ds=[x for u in units for x in u['declarations']]
        printed=[x for u in units for x in u['report_names']]
        omitted=[x for x in ds if not x['printed']]
        proofs=[x for x in omitted if x['kind'] in ('theorem','lemma')]
        return dict(sources=len(units),declarations=len(ds),kinds=dict(Counter(x['kind'] for x in ds)),
                    unprinted=len(omitted),unprinted_kinds=dict(Counter(x['kind'] for x in omitted)),
                    unprinted_proofs=len(proofs),unprinted_private_proofs=sum(x['modifier']=='private' for x in proofs),
                    printed_kinds=dict(Counter(x['kind'] for x in ds if x['printed'])),
                    name_strings=len(set(x['name'] for x in ds)),printed_occurrences=len(printed),
                    printed_names=len(set(printed)),local_declarations_printed=sum(x['printed'] for x in ds),
                    imported_reports=sum(len(u['external_or_unmatched_reports']) for u in units))
    success=sum(len(l['reports']) for l in matched)
    assert success==sum(len(u['prints'])*sum(c['log'] is not None for c in u['checks']) for u in us)
    for u in us:
        for c in u['checks']:
            if c['log']:
                assert [r['name'] for r in logs[c['log']]['reports']]==u['report_names']
    current_reports=sum(len(logs[c['log']]['reports']) for c in checks if c['latest'] and c['log'])
    current_files=len(paths('lean'))
    assert len({chapter(u) for u in us})==len(us)
    srcs={u['module'] for u in curr}
    assert len(srcs)==len(curr)
    if not d['issues']:
        assert len(matched)==len(checks)
        assert sum(c['latest'] for c in checks)==current_files
        assert current_reports==sum(read(p).count('#print axioms') for p in paths('lean'))
    for u in us:
        for name in u['external_or_unmatched_reports']:
            assert any(x['name']==name for z in us if z['module'] in u['imports'] for x in z['declarations']),name
    indexed={(u['module'],c['object_sha256']):u['source_sha256'] for u in us for c in u['checks']}
    for u in us:
        for c in u['checks']:
            for x in c['resolved_imports']:
                if x['module'] in srcs:
                    x['local_source_sha256']=indexed.get((x['module'],x['sha256']))
                    if not x['local_source_sha256']:d['issues'].append('Local import object unmatched '+x['module'])
    return dict(current_unique=summary(curr),archived_only=summary([u for u in us if not u['current']]),
                current_files=current_files,current_file_reports=current_reports,
                captures=len(checks),limited_captures=len(d['limited_evidence']),logs=dict(Counter(l['status'] for l in logs.values())),
                all_matched_reports=success,all_matched_axiom_sets=dict(Counter(', '.join(r['axioms']) or 'none' for l in matched for r in l['reports'])),
                warnings_in_matched_logs=sum(l['warnings'] for l in matched),
                failed_log_reports_excluded=sum(len(l['reports']) for l in logs.values() if l['status']=='failed'))

def detail(u,d):
    log=d['logs']
    src=u['source']
    name=u['module']
    ds=u['declarations']
    lines=[f'# {name}', '', '[Back to the index](../README.md)', '',
           ('Current source' if u['current'] else 'Archived source revision')+f" · `{u['source_sha256']}`", '',
           f"{len(ds)} source declarations · {len(u['report_names'])} axiom reports per check", '',
           '## Producer checks','']
    for c in u['checks']:
        p=c['producer']
        label='latest for this path' if c['latest'] else ('earlier check of this source' if c['current'] else 'archived version')
        link=f'[{p}](../../{p})' if c['current'] else f'Original path `{p}` · archived bytes at `{src}`'
        lp=c['log']
        lines += [f'* {link} · {label}', f"  * [Log](../../{lp}) · {log[lp]['warnings']} warnings" if lp else '  * Unresolved log',
                  f"  * Receipt SHA256 `{c['receipt_sha256']}`",f"  * Object SHA256 `{c['object_sha256']}`"]
    lines+=['','## Direct imports','']
    for x in u['checks'][0]['resolved_imports']:
        m=x['module']
        target=next((chapter(z) for z in d['units'] if z['source_sha256']==x.get('local_source_sha256')),None)
        lines.append(f'* [{m}]({target})' if target else f'* `{m}`')
    lines+=['','The JSON records first-resolved paths and hashes per check.','',
            '## Source declarations','',
            'These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.','']
    for item in ds:
        n=item['name'];num=item['line']
        loc=f'[line {num}](../../{src}#L{num})' if u['current'] else f'line {num}'
        printed=' · printed' if item['printed'] else ''
        lines += [f"### `{n}`",'',loc+printed,'','```lean',*item['section_variables']]
        if item['omit']:lines.append(item['omit'])
        lines += [item['definition'] or item['signature'],'```','']
    if u['external_or_unmatched_reports']:
        lines+=['## Imported declarations printed here','']+['* `'+n+'`' for n in u['external_or_unmatched_reports']]+['']
    return '\n'.join(lines)
def guide(d):
    t=d['totals'];s=t['current_unique'];old=t['archived_only'];logs=t['logs']
    lines=['# Lean verification index','',
       f"**{s['sources']} distinct current modules** across {t['current_files']} source paths. The current modules contain **{s['declarations']:,} explicit source declarations**, including **{s['kinds']['theorem']} theorems**. There are **{s['printed_occurrences']} axiom reports** after taking one check per current source hash. See the [complete records](Index.json), [log inventory](Logs.md) and [reproduction script](Verify.py).",'',
       '## Reading the counts','',
       f"* The current path count includes identical copies. Taking the latest check per path gives {t['current_file_reports']} reports. Equal source SHA256 values count once in the module table. Each producer path and each recheck retains its own log and receipt.",
       f"* The table counts declarations in their source context. The {s['declarations']:,} declarations contain {s['name_strings']} distinct written qualified names. A repeated name can have different assumptions or definitions in separate modules. Private names here are source names.",
       f"* The {s['printed_occurrences']} reports cover {s['printed_names']} distinct written names. Local reports include {s['printed_kinds']['theorem']} theorems and {s['printed_kinds']['def']} definition. Steps31 also prints {s['imported_reports']} results from Geometry31.",
       f"* Of {s['unprinted']} declarations without a separate local report, {s['unprinted_kinds']['theorem']} are theorems and {s['unprinted_kinds'].get('lemma',0)} are lemmas. In total, {s['unprinted_private_proofs']} of those {s['unprinted_proofs']} proofs are private. The theorem count in the table excludes declarations written with the lemma keyword.",
       f"* Including {old['sources']} archived source versions and all repeated checks gives {t['captures']} captures and {t['all_matched_reports']} matching reports. {logs.get('failed',0)} failed logs contributed zero to those totals. Matched logs contained {t['warnings_in_matched_logs']} warnings.",
       f"* Unresolved evidence items in this run total {len(d['issues'])}. The output excludes openai/pin.",'',
       '## Current modules','',
       'Each module link opens its multiline statements, local context, import links, producer checks and object hashes. The JSON also records ordered library paths and currently resolved direct import hashes.','']
    for active in (True,False):
        if not active:lines+=['','## Earlier successful sources','','These entries use archived bytes identified by the receipt. They are excluded from current results.','']
        lines+=['| Module | Source declarations | Theorems | Reports | Producer logs |','| --- | ---: | ---: | ---: | --- |']
        for u in d['units']:
            if u['current']!=active:continue
            ds=u['declarations']
            checks=' · '.join(f"[{c['log']}](../{c['log']})" if c['log'] else 'unresolved' for c in u['checks'])
            lines.append(f"| [{u['module']}](modules/{chapter(u)}) | {len(ds)} | {sum(x['kind']=='theorem' for x in ds)} | {len(u['prints'])} | {checks} |")
    if d['limited_evidence']:
        lines += ['','## Earlier draft with incomplete evidence','',
            'The [first Perturb31 log](../review-session/growing/lean/Perturb1.log) has a separate capture and matching object hash. Its source bytes are unavailable in the archive, and the log prints Energy three times. Those six lines are excluded from all matched totals. The [final check](../review-session/growing/lean/Perturb2.log) prints each of the six theorem names separately. The JSON preserves the earlier receipt and object under `limited_evidence`.']
    lines+=['','## Scope of verification','',
       'The script hashes the source, receipt and every captured object. It matches each producer log by directory and ordered axiom requests, checks the reported names and axiom sets, and uses the separate library records for Joint31’s original and pinned checks. Log association is inferred from these local records. The receipt does not sign the log. The local package and project paths describe current resolution. A receipt alone cannot certify a dependency graph or an independent replay.','',
       'The declaration scanner covers explicit top-level commands in this collection. It retains section variables, local notation, structures, inductive data and definitions. It excludes proof bodies, generated names and tactic-local declarations. The displayed types are source signatures before elaboration.','',
       '## Reproduction','',
       'From this directory in the original Windows workspace, run the following command with the local engine captures and package store available.','',
       '```powershell','& "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe" -B -X utf8 Verify.py --check','```','',
       'Omit `--check` to regenerate this directory after a new check. The script reads local files only and never launches Lean or edits a registry.']
    if d['issues']:lines+=['','## Unresolved evidence','']+['* '+z for z in d['issues']]
    return '\n'.join(lines)+'\n'
def logtable(d):
    lines=['# Local logs','','[Back to the index](README.md)','',
           'Only matched checks contribute to verification counts. Reports in a failed log are shown for diagnostics.','',
           '| Log | Status | Reports | Warnings | Errors |','| --- | --- | ---: | ---: | ---: |']
    for p,l in d['logs'].items():
        lines.append(f"| [{p}](../{p}) | {l['status']} | {len(l['reports'])} | {l['warnings']} | {l['errors']} |")
    return '\n'.join(lines)+'\n'
def main():
    d=assemble()
    d['totals']=totals(d)
    files={'Index.json':json.dumps(d,ensure_ascii=False,indent=2)+'\n','README.md':guide(d),'Logs.md':logtable(d)}
    for u in d['units']:files['modules/'+chapter(u)]=detail(u,d)
    for f,text in files.items():
        p=OUT/f
        if '--check' in sys.argv:assert p.read_bytes()==text.encode('utf-8'),p
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(text.encode('utf-8'))
    for f,text in files.items():
        if f.endswith('.md'):
            for link in re.findall(r'\]\(([^)\n]+)\)',text):
                target=(OUT/f).parent/link.split('#')[0]
                assert target.is_file(),(f,target)
    print(json.dumps(d['totals'],indent=2))
    if d['issues']:raise RuntimeError(d['issues'])
if __name__=='__main__':main()

