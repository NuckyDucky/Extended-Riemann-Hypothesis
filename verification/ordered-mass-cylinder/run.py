"""Finite diagnostics only. Existing exact prime dataset, actual cylinder pulse,
and chronological quaternion techniques. No proof acceptance from numbers."""
import argparse,bisect,csv,gzip,hashlib,itertools,json,math,os,runpy,subprocess
from pathlib import Path
from collections import defaultdict

HERE=Path(__file__).resolve().parent
OLD=runpy.run_path(str(HERE.parent/'arithmetic-frontier/run.py'))
SOURCE='2da4ea73eb65c3f2dbce606afa36e34188c264e6'
SHA='74e2dec1063de2acea51892b0c5c2823c5267c942e9d02c22e48944137d579c1'
EXPECTED={f'{s}-{i}' for s,n in [('A',4),('B',4),('C',4),('D',2),('E',2)] for i in range(n)}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(p,d):
    p.write_text(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n')
def read_data(path):
    rows,meta=OLD['load'](path)
    assert meta['sha256']==SHA and len(rows)==155611 and meta['limit']==2**21
    assert meta['source_pin']==SOURCE and meta['workflow_commit']=='c3d4d72d73559da332e2c9eb58b46c71f93f391a'
    return rows,meta

def extension(data,out,limit):
    rows,meta=read_data(data)
    out.mkdir(parents=True,exist_ok=True)
    f=out/'extension.csv.gz'; n=0
    with gzip.open(f,'wt',newline='') as stream:
        w=csv.writer(stream);w.writerow(['p','roots_m23'])
        for p in OLD['primes'](limit):
            if p<=meta['limit']: continue
            r=OLD['root_count'](OLD['FIELDS'][0][0],p)
            assert r in (0,1,3) and OLD['base_split'](-23,p)==(r in (0,3))
            w.writerow([p,r]);n+=1
            if n%50000==0:print('ADDITIONAL_EXACT_CLASSIFICATIONS',n,p,flush=True)
    dump(out/'extension.json',{'base_sha256':SHA,'limit':limit,'additional':n,'sha256':sha(f),'field':-23})
def append_extension(rows,path):
    m=json.loads((path/'extension.json').read_text())
    f=path/'extension.csv.gz'
    assert m['base_sha256']==SHA and sha(f)==m['sha256']
    with gzip.open(f,'rt') as s:
        r=[tuple(map(int,x)) for x in list(csv.reader(s))[1:]]
    assert len(r)==m['additional'] and all(p>2**21 for p,_ in r)
    return rows+[(p,k,-2,-2) for p,k in r],m['limit']

def pulse(l,r,a,b):
    lo=max(l,a);hi=min(r,b)
    return 0. if hi<=lo else 2*(1/math.sqrt(lo)-1/math.sqrt(hi))
def segs(rows,a,b,field):
    # window-local coordinates, including all pulses meeting the open window.
    events=defaultdict(lambda:[0.,0.,0.,0.]);events[a];events[b]
    D,degree=(-23,6) if field==0 else (OLD['FIELDS'][field][1],OLD['FIELDS'][field][2])
    for row in rows:
        p=row[0];r=row[field+1]
        if p>=b:break
        if 2*p<=a or r<0:continue
        if field==0:
            coef=1-r
        else:
            # relative score base-minus-top, divided by 2 for comparability:
            coef=int(OLD['base_split'](D,p))-(degree//2)*int(r==len(OLD['FIELDS'][field][0])-1)
        if coef==0:continue
        w=abs(coef)*math.log(p);j=0 if coef>0 else 2
        events[max(a,p)][j+1]+=w
        if 2*p<b:events[2*p][j]+=w
    cuts=sorted(events);v=[0.]*4; result=[]
    for x,y in zip(cuts,cuts[1:]):
        v=[k+d for k,d in zip(v,events[x])]
        result.append((x,y,*v,pulse(x,y,a,b)))
    return result
def evaluate(segments,s):
    P=[];N=[];O=[];A=[];B=[];E=[];H=[]
    worst=None
    for x,y,c,d,g,h,v in segments:
        p=max(0.,d-c);n=max(0.,h-g)
        g+=s;h+=s
        m=max(0.,min(d,h)-max(c,g));gap=max(0.,max(c,g)-min(d,h))
        end=abs(c-g)+abs(d-h)
        assert abs(p+n-2*m-end+2*gap)<1e-6*max(1.,p,n,abs(s))
        P.append(p*v);N.append(n*v);O.append(m*v);A.append(max(0.,p-n)*v);B.append(max(0.,n-p)*v);E.append(end*v);H.append(gap*v)
        val=(p+n-2*m)*v
        if worst is None or val>worst[0]:worst=(val,x,y,c,d,g,h)
    P,N,O,A,B,E,H=map(math.fsum,(P,N,O,A,B,E,H))
    residual=min(P,N)-O
    exact=(E-2*H-abs(P-N))/2
    assert abs(exact-residual)<1e-6*max(1.,P,N)
    assert min(A,B)<=residual+1e-6*max(1.,P,N)
    return {'shift':s,'gross_positive':P,'gross_negative':N,'overlap':O,
      'residual':residual,'actual_smaller_area':min(A,B),'endpoint_upper_expression':E,
      'integrated_gap':H,'residual_identity':exact,'worst_segment':worst,
      'gross_fraction_eliminated':O/min(P,N) if min(P,N)>0 else None}
def median(segments):
    pairs=sorted((d,v) for _,_,c,b,g,h,v in segments for d in (c-g,b-h))
    total=math.fsum(v for _,v in pairs); acc=0.
    for d,v in pairs:
        acc+=v
        if 2*acc>=total:return d
    return 0.
def window(rows,a,b,field,out=None):
    ss=segs(rows,a,b,field);s=median(ss)
    baseline=evaluate(ss,0.);shifted=evaluate(ss,s)
    if out:
        with gzip.open(out,'wt',newline='') as f:
            w=csv.writer(f);w.writerow(['left','right','cycle_left','cycle_right','green_left','green_right','pulse_volume']);w.writerows(ss)
    return {'window':[a,b],'field':field,'baseline':baseline,'median_shift':shifted,'segments':len(ss)}
def old_window(i):
    return OLD['logwindow'](i)
def pair_check(rows,prior,out):
    results=[]
    for i in range(4):
        d=prior/f'arithmetic-evidence-pair-{i}'
        rep=json.loads((d/'report.json').read_text())
        assert rep['dataset_sha256']==SHA and rep['source_pin']==SOURCE
        for name,digest in rep['files'].items():assert sha(d/name)==digest
        a,b=old_window(i);r=window(rows,a,b,0,out/f'events-{i}.csv.gz')
        with gzip.open(d/'allocation.csv.gz','rt') as f:
            alloc=list(csv.DictReader(f))
        reported=rep['result']; saving=math.fsum(float(z['overlap_area']) for z in alloc)
        pcap=defaultdict(float);ncap=defaultdict(float);maxvol=0.
        classes={p:r for p,r,*_ in rows}
        for z in alloc:
            p=int(z['cycle']);q=int(z['green']);v=float(z['allocated_log_weight'])
            assert classes[p]==0 and classes[q]==3 and v>=0
            pcap[p]+=v;ncap[q]+=v
            maxvol=max(maxvol,abs(float(z['overlap_area'])-v*pulse(max(p,q),min(2*p,2*q),a,b)))
        assert all(v<=math.log(p)+1e-8 for p,v in pcap.items())
        assert all(v<=2*math.log(p)+1e-8 for p,v in ncap.items())
        assert maxvol<1e-9 and abs(saving-max(reported['savings']))<1e-8
        r['archived_greedy_residual']=reported['residual_bound_candidate']
        r['difference_from_greedy']=r['baseline']['residual']-reported['residual_bound_candidate']
        r['archive_pairs']=len(alloc);r['record_checks']='passed'
        results.append(r)
    return results

# Existing marked standard S3 representation, columns packed as (re,i,j,k).
def qmul(a,b):
    w,x,y,z=a;t,i,j,k=b
    return (w*t-x*i-y*j-z*k,w*i+x*t+y*k-z*j,w*j-x*k+y*t+z*i,w*k+x*j-y*i+z*t)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
UNITS=((0,1,0,0),(0,0,1,0),(0,0,0,1))
def paint(g):
    return tuple(int(g[j]==i)-int(g[2]==i) for j in range(2) for i in range(2))
def triple(a,b,c):
    x,y,z=(qmul(t,j) for t,j in zip((a,b,c),UNITS))
    T=add(add(x,y),z);P=add(x,y);Q=add(x,z)
    return (qmul(sub(add(P,Q),T),neg(UNITS[0])),qmul(sub(T,Q),neg(UNITS[1])),qmul(sub(T,P),neg(UNITS[2])))
def paint_test(rows,out):
    reps=defaultdict(list)
    for g in itertools.permutations(range(3)):
        r=sum(i==g[i] for i in range(3));q=paint(g)
        assert q[0]+q[3]==r-1
        reps[r].append(q)
    allp=[q for a in reps.values() for q in a]
    assert len(set(allp))==6
    for a,b,c in itertools.product(allp,repeat=3):assert triple(a,b,c)==(a,b,c)
    run=(0,0,0,0); checked=0;counts=defaultdict(int)
    # These are consistent representatives, never claimed as actual chosen prime places.
    with gzip.open(out/'paint-prefix.csv.gz','wt',newline='') as f:
        w=csv.writer(f);w.writerow(['p','root_count','signed_trace','running_count','paint_re','paint_i','paint_j','paint_k'])
        signed=0
        for p,r,*_ in rows:
            if r<0:continue
            j=UNITS[checked%3];q=reps[r][0];nxt=add(run,qmul(q,j))
            recovered=qmul(sub(nxt,run),neg(j))
            assert recovered==q and -(q[0]+q[3])==1-r
            signed+=1-r;counts[str(r)]+=1
            w.writerow([p,r,1-r,signed,*run]);run=nxt;checked+=1
    return {'all_representative_triples_checked':216,'running_marks_checked':checked,
      'counts':dict(counts),'final_signed_count':signed,
      'qualification':'exact integer S3 class representatives; actual PlaceChoices not encoded in root-count data'}
def gcd_compare(rows,index,out):
    # Reuse exact factorial-GCD exponents. Compare to the integral of S(x)/x^2
    # whose ramp coefficient min(1,max(0,2X/p-1)) is exact.
    ps=[p for p,*_ in rows];results=[]
    k0,k1=(8,14) if index==0 else (14,20)
    for X in sorted({int(2**(k/4)) for k in range(4*k0,4*k1)}):
        b=X//2
        exact=[];ideal=[];abs_error=[]
        for p,r,*_ in rows[:bisect.bisect_right(ps,2*X)]:
            if r not in (0,3):continue
            e=OLD['exponent'](X,p);numer=min(p,max(0,2*X-p))
            assert e==b*numer//p
            c=(1-r)*math.log(p)
            exact.append(c*e/b);ideal.append(c*numer/p);abs_error.append(abs(c)*(b*numer-e*p)/(b*p))
        val=math.fsum(exact);ramp=math.fsum(ideal);err=math.fsum(abs_error)
        assert abs(val-ramp)<=err+1e-7
        results.append({'X':X,'normalized_log_ratio':val,'ideal_ramp':ramp,'difference':val-ramp,'absolute_rounding_ceiling':err})
    return {'records':results,'max_abs_difference':max(abs(r['difference']) for r in results),'qualification':'exact exponent identities, floating logs; no cofinal estimate'}
def audit_sources(out):
    paths=[
      'verification/stable-cylinder-readouts/source/CylinderPrimePairOverlap.lean',
      'verification/stable-field-results/source/FieldResults.lean',
      'verification/stable-cylinder-readouts/source/CylinderStabilizedAxis.lean',
      'validation/prime-cylinder/PrimeCylinderAudit.lean',
      'validation/prime-cylinder/SexticTriplePaint.lean',
      'validation/prime-cylinder/SexticQuaternionTriples.lean',
      'validation/prime-cylinder/SexticLogCancellation.lean',
      'validation/prime-cylinder/SexticCountExcursions.lean',
      'validation/prime-cylinder/SexticPrefixVolume.lean',
      'validation/prime-cylinder/PrimeHornRankArrivals.lean',
      'validation/prime-cylinder/PrimeHornDottieDepth.lean',
      'validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23DottieReading.lean',
      'validation/dottie-score/dedekind-mixed-theta/DedekindRelativePaintedDottie.lean',
      'validation/dottie-score/dedekind-mixed-theta/Discriminant23PaintedFrobenius.lean',
      'validation/dottie-score/dedekind-mixed-theta/SexticGcdComparison.lean',
      'validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimePrefix.lean']
    records={}
    for path in paths:
        data=subprocess.check_output(['git','show',SOURCE+':'+path])
        assert data==Path(path).read_bytes(),path
        dest=out/'source-audit'/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
        records[path]={'sha256':sha(dest),'declarations':[l for l in data.decode().splitlines() if l.startswith(('theorem ','def ','structure ','abbrev '))]}
    return {'source_pin':SOURCE,'exact_source_interfaces':records,
      'linked_replay_status':'see separate linked probe log; no proof acceptance from this source audit'}
def worker(args):
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    rows,meta=read_data(args.data);i=args.index;kind=args.kind
    if kind=='B':
        if i==0:result=pair_check(rows,args.prior,out)
        elif i==1:result=[window(rows,*old_window(j),0,out/f'prefix-{j}.csv.gz') for j in range(4)]
        elif i==2:result=paint_test(rows,out)
        else:result=audit_sources(out)
    elif kind=='C':
        if args.extension:rows,limit=append_extension(rows,args.extension)
        else:limit=meta['limit']
        specs=[[(15,4),(16,4)],[(16,8),(17,8)],[(17,4),(18,4)],[(18,8),(19,8)]][i]
        result=[]
        for k,den in specs:
            a=2**k;b=int(2**(k*(1+1/den)))
            assert b<=limit,(b,limit)
            result.append(window(rows,a,b,0,out/f'events-{k}-{den}.csv.gz'))
    elif kind=='D':result=gcd_compare(rows,i,out)
    elif kind=='E':result=[window(rows,*old_window(j),i+1,out/f'field-{j}.csv.gz') for j in range(4)]
    else:raise ValueError(kind)
    files={str(p.relative_to(out)):sha(p) for p in out.rglob('*') if p.is_file() and p.name!='report.json'}
    dump(out/'report.json',{'worker':f'{kind}-{i}','dataset_sha256':SHA,'source_pin':SOURCE,'commit':os.getenv('GITHUB_SHA'),'result':result,'files':files,'proof_accepted':False})
    print('WORKER_COMPLETE',kind,i,flush=True)
def aggregate(root,out):
    out.mkdir(parents=True,exist_ok=True);reports={};errors={}
    for folder in root.iterdir():
        name=folder.name.removeprefix('ordered-mass-')
        if name not in EXPECTED:continue
        try:
            if name.startswith('A-'):
                p=folder/'SHA256SUMS'
                assert p.exists(),'no final kernel manifest'
                for line in p.read_text().splitlines():
                    digest,path=line.split('  ',1);assert sha(folder/path)==digest
                reports[name]={'status':'generic_lean_kernel_replay','source':(folder/'commit.txt').read_text().strip()}
            else:
                r=json.loads((folder/'report.json').read_text());assert r['worker']==name and r['dataset_sha256']==SHA
                for p,digest in r['files'].items():assert sha(folder/p)==digest
                reports[name]={'status':'finite_diagnostic','result':r['result']}
        except Exception as e:errors[name]=str(e)
    missing=sorted(EXPECTED-set(reports))
    dump(out/'summary.json',{'completed':sorted(reports),'missing':missing,'errors':errors,'reports':reports,'sextic_or_erh_proved':False})
    if missing:raise SystemExit('Incomplete research queue: '+str(missing))
if __name__=='__main__':
    p=argparse.ArgumentParser();s=p.add_subparsers(dest='cmd',required=True)
    w=s.add_parser('worker');w.add_argument('--data',type=Path,required=True);w.add_argument('--prior',type=Path);w.add_argument('--extension',type=Path);w.add_argument('--out',type=Path,required=True);w.add_argument('--kind',choices=['B','C','D','E'],required=True);w.add_argument('--index',type=int,required=True)
    e=s.add_parser('extend');e.add_argument('--data',type=Path,required=True);e.add_argument('--out',type=Path,required=True);e.add_argument('--limit',type=int,default=6000000)
    a=s.add_parser('aggregate');a.add_argument('--root',type=Path,required=True);a.add_argument('--out',type=Path,required=True)
    args=p.parse_args()
    if args.cmd=='worker':worker(args)
    elif args.cmd=='extend':extension(args.data,args.out,args.limit)
    else:aggregate(args.root,args.out)
