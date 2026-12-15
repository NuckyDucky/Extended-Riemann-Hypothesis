"""CPU assistance, bounded queue and cancellation between small batches."""
import os
import threading
import numpy as np
from concurrent.futures import ProcessPoolExecutor,CancelledError
from spire_period import refine_batch

_lock=threading.Lock()
_pool=None

def _watch_backend():
    # The desktop supervisor may terminate its server without Python cleanup.
    # Wait on the actual parent handle, which cannot be confused by PID reuse.
    import multiprocessing
    owner=multiprocessing.parent_process()
    if owner is None:return
    def wait():
        owner.join()
        os._exit(0)
    threading.Thread(target=wait,daemon=True).start()

def assist(x,y,r,cancel,depth=4096):
    global _pool
    code=r['code']
    ids=np.flatnonzero((code==-1)|(code==-4)|(r['guard']==11)|(r['guard']==12))
    if 'cap_period' not in r:r['cap_period']=np.zeros_like(code,dtype=np.int16)
    if not len(ids):return
    with _lock:
        if _pool is None:_pool=ProcessPoolExecutor(initializer=_watch_backend,max_workers=min(10,max(1,(os.cpu_count() or 4)//2)))
    xx=np.asarray(x).ravel();yy=np.asarray(y).ravel()
    for start in range(0,len(ids),4096):
        if cancel is not None and cancel.is_set():raise CancelledError()
        block=[(int(i),float(xx[i]),float(yy[i]),depth) for i in ids[start:start+4096]]
        for results in _pool.map(refine_batch,[block[j:j+96] for j in range(0,len(block),96)]):
            for i,a,b,period,primitive in results:
                r['arc_plus'].flat[i]=a
                r['arc_minus'].flat[i]=b
                if period:
                    r['return_multiple'].flat[i]=period
                    r['cap_period'].flat[i]=primitive
                    if code.flat[i]<0:code.flat[i]=-6
                elif max(a,b)>0 and code.flat[i]<0:
                    code.flat[i]=-7

def inspect_cap(x,y):
    global _pool
    with _lock:
        if _pool is None:_pool=ProcessPoolExecutor(initializer=_watch_backend,max_workers=min(10,max(1,(os.cpu_count() or 4)//2)))
    return _pool.submit(refine_batch,[(0,x,y,4096)]).result()[0][1:]
