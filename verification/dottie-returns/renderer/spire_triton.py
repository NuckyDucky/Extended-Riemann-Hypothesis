"""FP64 ordered-pair return search. Triton AOT, launched on CuPy's current stream.
Components are lifted exponents, never exponent towers. A negative sentinel
stands for a component whose exponential rounds to zero."""
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice as lib
from triton.backends.compiler import GPUTarget

@triton.jit
def _advance(a,b,x,y):
    # L exp(a+ib) or -L exp(a+ib). Preserve huge negative projections
    # without materializing exp(a). Positive projections need the next phase.
    tiny = a < -745.
    phase = (tl.abs(b) <= 1.e6) | tiny
    t = tl.where(phase & (~tiny),b,0.)
    c = lib.cos(t)
    s = lib.sin(t)
    h = x*c-y*s
    k = y*c+x*s
    big = a > 700.
    skip = big & (h < -1.e-5*(tl.abs(x)+tl.abs(y))) & (h < -1.e-290)
    m = lib.exp(tl.where(big|tiny,0.,a))
    r = tl.where(skip,-1.e300,tl.where(tiny,0.,m*h))
    i = tl.where(skip|tiny,0.,m*k)
    ok = phase & ((~big)|skip) & (tl.abs(r)<1.7e308) & (tl.abs(i)<1.7e308)
    return r,i,ok,skip

@triton.jit
def search(X,Y,State,Code,Steps,N,start,stop,tol):
    j = tl.program_id(0)*128 + tl.arange(0,128)
    mask = j < N
    x = tl.load(X+j,mask,0.)
    y = tl.load(Y+j,mask,0.)
    a = tl.load(State+j,mask,0.)
    b = tl.load(State+j+N,mask,0.)
    c = tl.load(State+j+2*N,mask,0.)
    d = tl.load(State+j+3*N,mask,0.)
    A = tl.load(State+j+4*N,mask,0.)
    B = tl.load(State+j+5*N,mask,0.)
    C = tl.load(State+j+6*N,mask,0.)
    D = tl.load(State+j+7*N,mask,0.)
    jumps = tl.load(State+j+8*N,mask,0.)
    code = tl.load(Code+j,mask,-1)
    step = tl.load(Steps+j,mask,0)
    n = start
    while (n <= stop) & (tl.max((code==0).to(tl.int32),0)>0):
        live = code==0
        u,v,k,l = _advance(c,d,x,y)
        w,z,r,s = _advance(a,b,-x,-y)
        a,b = tl.where(live,u,a),tl.where(live,v,b)
        c,d = tl.where(live,w,c),tl.where(live,z,d)
        jumps += tl.where(live & (l | s),1.,0.)
        # Fixed-memory blocks with a doubling anchor, then 4096-step blocks.
        anchor=0
        for power in tl.static_range(0,13):
            anchor=tl.where(n>(1<<power),1<<power,anchor)
        anchor=tl.where(n>4096,((n-1)//4096)*4096,anchor)
        dist=tl.maximum(tl.maximum(tl.abs(a-A),tl.abs(b-B)),tl.maximum(tl.abs(c-C),tl.abs(d-D)))
        code=tl.where(live,tl.where(k & r,tl.where(dist<tol,n-anchor,0),-1),code)
        step=tl.where(live,n,step)
        change=((n&(n-1))==0)|((n%4096)==0)
        A,B=tl.where(change,a,A),tl.where(change,b,B)
        C,D=tl.where(change,c,C),tl.where(change,d,D)
        n+=1
    tl.store(Code+j,code,mask)
    tl.store(Steps+j,step,mask)
    tl.store(State+j,a,mask)
    tl.store(State+j+N,b,mask)
    tl.store(State+j+2*N,c,mask)
    tl.store(State+j+3*N,d,mask)
    tl.store(State+j+4*N,A,mask)
    tl.store(State+j+5*N,B,mask)
    tl.store(State+j+6*N,C,mask)
    tl.store(State+j+7*N,D,mask)
    tl.store(State+j+8*N,jumps,mask)

def compile_kernel(cp):
    sig=dict(zip(search.arg_names,['*fp64']*3+['*i32']*2+['i32']*3+['fp64']))
    src=triton.compiler.ASTSource(search,signature=sig)
    arch=int(cp.cuda.Device().compute_capability)
    kernel=triton.compile(src,target=GPUTarget('cuda',arch,32),
        options={'enable_fp_fusion':False,'num_warps':4})
    module=cp.cuda.function.Module()
    module.load(kernel.asm['cubin'])
    return module,module.get_function(kernel.metadata.name)