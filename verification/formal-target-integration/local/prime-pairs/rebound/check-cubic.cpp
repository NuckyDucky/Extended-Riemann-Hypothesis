// Independent prime sieve and Frobenius test for x^3-x-1, with no use
// of either quadratic form to classify a prime. MSVC x64 or GCC/Clang.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <fstream>
#include <atomic>
#include <algorithm>
#ifdef _MSC_VER
#include <intrin.h>
#endif
using u=uint64_t;
static inline u high(u a,u b){
#ifdef _MSC_VER
 return __umulh(a,b);
#else
 return (u)(((__uint128_t)a*b)>>64);
#endif
}
struct Field {
 u p,inv,one;
 explicit Field(u v):p(v),inv(1),one((u(0)-v)%v){
   for(int i=0;i<6;++i)inv*=2-v*inv;
 }
 u add(u a,u b)const{a+=b;return a>=p?a-p:a;}
 u sub(u a,u b)const{return a>=b?a-b:a+p-b;}
 u mul(u a,u b)const{return sub(high(a,b),high(a*b*inv,p));}
 // 1 means fixed, 2 means turn in either direction, 0 means swap.
 int cubic()const{
  u x=0,y=one,z=0;
  int k=0;for(u v=p;v>1;v>>=1)++k;
  for(int j=k-1;j>=0;--j){
    u yz=mul(y,z),qq=add(yz,yz),zz=mul(z,z),xy=mul(x,y),xz=mul(x,z);
    u a=add(mul(x,x),qq),b=add(add(xy,xy),add(qq,zz)),c=add(add(xz,xz),add(mul(y,y),zz));
    if((p>>j)&1){x=c;y=add(a,c);z=b;}else{x=a;y=b;z=c;}
  }
  // Residue of X^p-X. Its multiplication determinant vanishes exactly
  // when it has a common factor with the separable defining polynomial.
  y=sub(y,one);if((x|y|z)==0)return 1;
  u v=add(x,z),w=add(y,z);
  u d=add(sub(mul(x,sub(mul(v,v),mul(y,w))),mul(z,sub(mul(y,v),mul(z,w)))),mul(y,sub(mul(y,y),mul(z,v))));
  return d==0?0:2;
 }
};
int main(int argc,char**argv){
 if(argc!=2 && argc!=3)return 1;
 const u m=argc==3?(1ULL<<34)-1:13360686397ULL, lower=argc==3?1ULL<<32:m/2;
 const u low=(lower-1)/12+1,hi=(m-1)/12;
 if(12*low+1<=lower || 12*(low-1)+1>lower || 12*hi+1>m || 12*(hi+1)+1<=m)return 2;
 std::ifstream in(argv[1],std::ios::binary);
 std::vector<unsigned char> mask(hi/4+1);
 if(!in.read((char*)mask.data(),mask.size()))return 3;
 const int B=131073;
 std::vector<unsigned char> sieve(B+1);std::vector<int> ps;
 for(int i=2;i<=B;i++)if(!sieve[i]){if(i>=5)ps.push_back(i);for(int j=2*i;j<=B;j+=i)sieve[j]=1;}
 if((u)B*B<m)return 4;
 for(u p=29;p<5000;p+=2)if(!sieve[p]){
   int count=0;for(u x=0;x<p;x++)if((x*x*x+p-x-1)%p==0)count++;
   if(Field(p).cubic()!=(count==3?1:count==0?2:0))return 5;
 }
 const u step=1<<17;
 const int segments=(int)((hi-low+step)/step);
 std::atomic<u> bad(0),prime(0),fixed(0),turn(0),swaps(0);
 #pragma omp parallel for schedule(dynamic) num_threads(12)
 for(int seg=0;seg<segments;seg++){
   u first=low+step*seg,last=std::min(hi+1,first+step);
   std::vector<unsigned char> nonprime(last-first);
   for(u d:ps){
     u rem=((d%12)*d-1)/12;
     u k=first+(rem+d-first%d)%d;
     for(;k<last;k+=d)nonprime[k-first]=1;
   }
   u a=0,b=0,c=0,errors=0;
   for(u k=first;k<last;k++){
     auto lab=(mask[k>>2]>>(2*(k&3)))&3;
     if(nonprime[k-first]){if(lab)++errors;continue;}
     auto kind=Field(12*k+1).cubic();
     if(lab!=kind)++errors;
     if(kind==1)++a;else if(kind==2)++b;else ++c;
   }
   bad+=errors;prime+=a+b+c;fixed+=a;turn+=b;swaps+=c;
 }
 printf("{\"upperInclusive\":%llu,\"lowerExclusive\":%llu,\"testedIndices\":%llu,\"primes_1_mod_12\":%llu,\"fixed\":%llu,\"turn\":%llu,\"swap\":%llu,\"mismatches\":%llu}\n",m,lower,hi-low+1,prime.load(),fixed.load(),turn.load(),swaps.load(),bad.load());
 return bad.load()?6:0;
}
