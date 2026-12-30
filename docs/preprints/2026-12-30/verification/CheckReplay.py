"""Compare the saved Actions output with the turn-weight source and theorem lists.
This reads the published receipts. It never invokes the Lean compiler.
"""
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ZIP_HASH = '180782c84c431e712d427778477294aa5147a6923540544413f11aad9de8f4ed'
REV = 'e9302fe59cc429c719a5aa699a7a772f7a049647'
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def table(lines, cols):
    result = {}
    for line in lines:
        row = line.split('\t')
        require(len(row) == cols and row[0] not in result, 'Malformed or duplicate row: '+row[0])
        result[row[0]] = row[1:]
    return result

def inspect():
    run = json.loads((ROOT/'Run.json').read_bytes())
    artifact = ROOT/(run['artifact']['name']+'.zip')
    require(run['commit'] == REV and run['run_id'] == 52627740878 and
            run['conclusion'] == run['job_conclusion'] == 'success' and
            len(run['steps']) == 13 and all(r['conclusion']=='success' for r in run['steps']), 'Run metadata')
    require(digest(artifact)==ZIP_HASH and 'sha256:'+ZIP_HASH == run['artifact']['digest'], 'Artifact digest')
    plan = ROOT/'Sources.tsv'
    require(digest(plan)=='b69bda9f6faac09fdf5ff080afe126b0d1a895746864316219d4567f6e64dbef', 'Source plan digest')
    expected = table(plan.read_text(encoding='utf8').splitlines(),6)
    queries = json.loads((ROOT/'Queries.json').read_bytes())
    roots = list(csv.DictReader((ROOT/'Lean.tsv').read_text(encoding='utf8').splitlines(),delimiter='\t'))
    names = {r['name'] for r in roots}
    require(len(roots)==len(names)==233 and len(expected)==1480,'Counts')
    proof = {m for m,v in expected.items() if v[0]=='proof'}
    require(len(proof)==34 and proof-{'TurnCheck'}=={r['module'] for r in roots},'Root modules')
    project = (ROOT/'../../../../verification/orb-turn-free').resolve()
    if not (project/'Verify.py').is_file() or (ROOT.parent/'research'/REV[:12]).is_dir():
        project = ROOT.parent/'research'/REV[:12]/'verification/orb-turn-free'
    require((project/'Sources.tsv').read_bytes()==plan.read_bytes(),'Project directory or ledger')
    for m in proof:
        require(digest(project/'proofs'/(m+'.lean'))==expected[m][-1],m+' proof file')
    with ZipFile(artifact) as z:
        require(z.testzip() is None and len(set(z.namelist()))==len(z.namelist()),'ZIP integrity')
        def lines(name):
            return z.read(name).decode('utf8').splitlines()
        def graph_file(name):
            return lines('work/orb-reinforce28/supported/'+name)
        built = table(lines('build.tsv'),4)
        modules = table(graph_file('modules.tsv'),3)
        require(expected.keys()==built.keys()==modules.keys(),'Built or loaded modules')
        for k,(group,path,method,src,dst) in expected.items():
            tag = 'comparison' if group in ('proof','extra') else group
            require(built[k][0:2]==[tag,dst] and re.fullmatch('[0-9a-f]{64}',built[k][2]),'Build row '+k)
        oai = [m for m in modules if m.startswith('OAI.')]
        require(len(oai)==77 and all('Tensor' not in m and 'Price' not in m for m in oai),'Import set')
        require(set(graph_file('targets.txt'))==names,'Root list')
        reports = {}
        for m in sorted(proof):
            for line in lines('logs/'+m+'.log'):
                match = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]",line)
                if match:
                    n,ax = match.groups()
                    require((m,n) not in reports and set(ax.split(', '))<=AXIOMS,'Unexpected axiom report '+n)
                    reports[m,n] = ax
        for row in roots:
            m,n = row['module'],row['name']
            require(row['file_sha256']==expected[m][-1] and reports.get((m,n))==row['axioms'],n+' source or axiom record')
        require(len(reports)==len(roots),'Number of reports')
        require(sum(len(v) for v in queries.values())==233,'Query count')
        data = [s.split('\t') for s in graph_file('graph.tsv')]
        idx = {r[1]:i for i,r in enumerate(data)}
        require(len(data)==len(idx)==39943 and names<=idx.keys(),'Graph inventory')
        require(sum(r[3]=='true' for r in data)==20 and len(graph_file('resident.txt'))==19,'Special cases')
        require(len(set(graph_file('owners.txt')))==4395,'Owner inventory')
        def edges(s):
            return set(map(int,s.split(','))) if s else set()
        for m,n,th,skip,deps,types in data:
            links = edges(deps)
            require(m in modules and edges(types)<=links and all(0<=i<len(data) for i in links),n+' edges')
        guarded = {r['name'] for r in roots if r['guarded_theorem']=='yes'}
        log = lines('logs/ReplayTurn.log')
        require(len(guarded)==47 and guarded=={s[8:] for s in log if s.startswith('THEOREM ')},'Guarded names')
        require(all(data[idx[n]][2:4]==['true','false'] for n in guarded),'Guarded declaration kind')
        require('KERNEL_REPLAY 1480 modules, 39923 safe declarations, 19 already in upstream' in log and
                'CLOSURE 233 roots, 140233 declarations, 20322 project declarations, 4395 owners, zero missing' in log,'Kernel replay record')
        excerpt = (ROOT/'Actions-e9302fe59cc4.log').read_text(encoding='utf8').splitlines()
        require(all(any(s.endswith(' '+l) for s in excerpt) for l in log if l),'Actions excerpts')
        # The published graph contains only project-to-project edges.
        # The Lean driver also follows declarations from the upstream environment.
        seen = set()
        todo = [idx[n] for n in names]
        while todo:
            j = todo.pop()
            if j not in seen:
                seen.add(j)
                todo.extend(edges(data[j][4]))
        require(len(seen)==20320 and all(data[j][3]=='false' for j in seen),'Project-only paths')
    print('Verified the hosted artifact, 1,480 module records, 34 proof files, 233 axiom reports and 47 theorem checks.')
    print('Project-only graph: 20,320 reachable declarations. The full Lean run reports 140,233 declarations including 20,322 project declarations.')
    print('This checks recorded evidence. Use the Lean replay for a new kernel check.')

if __name__=='__main__':
    inspect()
