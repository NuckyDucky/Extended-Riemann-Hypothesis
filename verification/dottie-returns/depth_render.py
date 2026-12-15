"""Generate the deep atlas from the original GPU grid and the replayable interval table."""
import argparse,json,sys,time
from pathlib import Path
import numpy as np
from PIL import Image
from depth_replay import records,SITE,xs,ys
sys.path.insert(0,str(Path(__file__).resolve().parent/'renderer'))
from render_spire import mirror,paint
from engine import colorize

def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('grid',type=Path)
    ap.add_argument('--preview',type=Path)
    ap.add_argument('--directory',type=Path,default=SITE)
    args=ap.parse_args()
    destination=args.directory
    start=time.monotonic()
    print('1/3 | rebuilding baseline | ETA ~15s',flush=True)
    f=np.load(args.grid)
    if not np.array_equal(xs,f['x']) or not np.array_equal(ys,f['y']):raise ValueError('wrong grid')
    source={k:f[k] for k in ['code','cap_period','arc_plus','arc_minus','return_multiple','guard']}
    rgb=paint(source,'period')
    old=mirror(rgb)
    baseline=SITE/'refined.png' if destination==SITE else args.grid.parent/'period.png'
    if not np.array_equal(old,np.asarray(Image.open(baseline))):raise ValueError('baseline mismatch')
    i,j,s,r,n,t,c,b,p,o=np.asarray(records(destination)).T
    if not (np.array_equal(o,source['code'][i,j]) and (source['cap_period'][i,j]==0).all()):
        raise ValueError('unexpected previous classification')
    print(f'2/3 | baseline matched | elapsed {time.monotonic()-start:.1f}s | ETA ~7s',flush=True)
    # Reuse the exact original period palette. A partial path always has
    # a dedicated tint and never receives the period color of its own loop.
    idx=p>0
    periods,positions=np.unique(p[idx],return_inverse=True)
    colors=colorize({'code':periods},'period')
    rgb[i[idx],j[idx]]=colors[positions.ravel()]
    paired=mirror(rgb)
    paired_mask=np.zeros(source['code'].shape,bool)
    paired_mask[i[idx],j[idx]]=True
    if not np.array_equal(np.any(old!=paired,axis=2),mirror(paired_mask)):raise ValueError('pair mask mismatch')
    Image.fromarray(paired).save(destination/'pairs.png')
    single=(p==0)&(s!=0)
    v=.5+.5*np.cos(np.log1p(r[single])*8)
    rgb[i[single],j[single]]=np.column_stack((54+50*v,143+69*v,177+70*v)).astype('uint8')
    cap=(p==0)&(s==0)
    rgb[i[cap],j[cap]]=colorize({'code':np.full(cap.sum(),-7),'arc_plus':r[cap],'arc_minus':c[cap]})
    new=mirror(rgb)
    changed=np.zeros(source['code'].shape,bool)
    changed[i,j]=True
    if not np.array_equal(np.any(old!=new,axis=2),mirror(changed)):raise ValueError('unexpected differences')
    black=lambda a:np.all(a==[32,39,54],axis=2)
    before=black(old);after=black(new)
    def summary(left,top,right,bottom):
        rect=np.s_[top:bottom,left:right]
        weights=((i>=top)&(i<bottom))*(((2048+j>=left)&(2048+j<right)).astype(int)+
                        ((j>0)&(2048-j>=left)&(2048-j<right)))
        count=lambda m:int(weights[m].sum())
        out={'bounds':[left,top,right,bottom],'black_before':int(before[rect].sum()),'black_after':int(after[rect].sum()),
             'black_to_pair':count((o==-1)&idx),'black_to_disk_only':count((o==-1)&single),
             'black_to_cap_only':count((o==-1)&cap),'one_cap_to_pair':count((o==-7)&idx),
             'precision_to_partial':count((o==-4)&~idx),'precision_to_pair':count((o==-4)&idx),
             'all_new_pairs':count(idx),'all_changed':int(weights.sum())}
        assert out['black_before']-out['black_after']==count(o==-1)
        return out
    report={'records':len(i),'max_bits':int(b.max()),'full':summary(0,0,4097,3512),
            'fan':summary(1869,813,2710,1792)}
    print(json.dumps(report,indent=2),flush=True)
    (destination/'depth.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    Image.fromarray(new).save(destination/'depth.png')
    if args.preview:
        # Render the same subgrid twice at native resolution, with identical bounds.
        sl=np.s_[813:1792,1869:2710]
        side=np.hstack([old[sl],np.full((979,12,3),248,dtype='uint8'),new[sl]])
        Image.fromarray(side).save(args.preview)
    print(f'3/3 | elapsed {time.monotonic()-start:.1f}s | done',flush=True)
if __name__=='__main__':run()
