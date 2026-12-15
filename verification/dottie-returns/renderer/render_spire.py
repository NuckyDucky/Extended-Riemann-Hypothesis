"""Render an exactly symmetric Dottie viewport with the Lab's hybrid kernels.
Run with the lab's Python. The output folder must be new."""
from pathlib import Path
import argparse,time,json
import numpy as np
from PIL import Image

def paint(r,mode):
    import engine
    return np.vstack([engine.colorize({k:v[i:i+32] for k,v in r.items()},mode)
        for i in range(0,len(r['code']),32)])

def mirror(a,b=None):
    if b is None:b=a
    return np.concatenate((b[:,1:][:,::-1],a),axis=1)

def counts(c):
    return {str(i):int((c==i).sum()) for i in [-7,-6,-4,-1,0,1]}|{'cycles':int((c>1).sum())}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('folder',type=Path)
    ap.add_argument('--width',type=int,default=4097)
    ap.add_argument('--depth',action='store_true',help='Add the independent path pass and replay on the 4K grid')
    args=ap.parse_args()
    if args.depth and args.width!=4097:ap.error('The deep atlas uses the exact 4097 by 3512 grid')
    if args.width%2!=1 or not 63<=args.width<=8193:ap.error('Width must be odd, 63 to 8193')
    dest=args.folder;dest.mkdir(parents=True,exist_ok=False)
    import gpu_engine as gpu,spire_assist,spire,os
    os.environ.setdefault('CUPY_CACHE_DIR',str(Path(__file__).resolve().parent/'data/cuda-cache'))
    start=time.monotonic()
    n=args.width; h=round((n-1)*6/7)+1
    x,y=np.meshgrid(np.linspace(0,.14,n//2+1),np.linspace(.745,.505,h))
    settings=dict(max_steps=4096,max_period=256,tolerance='1e-10',mode='paired',gap_pass='hybrid')
    info=dict(shape=[h,n],symmetry='-conjugate(L), swap strands',device=gpu.device_info(),settings=settings)
    a=gpu.classify_grid(x,y,settings)
    r={k:v for k,v in a.items() if isinstance(v,np.ndarray)}
    old=r['code'].copy()
    info['before']=counts(mirror(old));print(info['before'],flush=True)
    Image.fromarray(mirror(paint(r,'period'))).save(dest/'original.png')
    spire.refine(x,y,r,settings,None)
    info['gpu']=counts(mirror(r['code']));print(info['gpu'],flush=True)
    for k in ('arc_plus','arc_minus','return_multiple','cap_period'):r[k]=np.zeros_like(r['code'],dtype=np.int16)
    spire_assist.assist(x,y,r,None)
    info['hybrid']=counts(mirror(r['code']));print(info['hybrid'],flush=True)
    P=r['cap_period']
    info['interval_periods']=int(mirror(P>0).sum())
    info['disagreements']=int(mirror((P>0)&(r['code']>0)&(P!=r['code'])).sum())
    for mode in ('period','recovery'):
        image=Image.fromarray(mirror(paint(r,mode)))
        image.save(dest/(mode+'.png'))
        image.thumbnail((1050,950));image.save(dest/(mode+'-preview.png'))
    np.savez_compressed(dest/'right-half.npz',before=old,x=x[0],y=y[:,0],**r)
    # Same wire format as the 4097-wide interactive viewer. Integer coordinates
    # are column offset from the center, then row from the top.
    import base64
    i,j=np.nonzero(P>0)
    entries=np.column_stack([j,i,r['arc_plus'][i,j],r['arc_minus'][i,j],P[i,j],r['code'][i,j]])
    blob=base64.b64encode(entries.astype('<i2').tobytes()).decode('ascii')
    (dest/'arcs.js').write_text("const arcData='"+blob+"';",encoding='ascii')
    info['seconds']=time.monotonic()-start
    (dest/'counts.json').write_text(json.dumps(info,indent=2))
    print('Done',info['seconds'],flush=True)
    if args.depth:
        import subprocess,sys
        subprocess.run([sys.executable,str(Path(__file__).resolve().parents[1]/'deep_spire.py'),
                        str(dest/'right-half.npz')],check=True)
if __name__=='__main__':main()
