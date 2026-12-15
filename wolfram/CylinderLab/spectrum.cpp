// Two independent encodings of the prime word. MSVC x64, no floating-point modular arithmetic.
// Adapted square-and-multiply from ERH scan_late_cylinder.cpp, widened before multiplication.
#include <intrin.h>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <chrono>
#include <vector>
#include <array>
#include <fstream>
#include <iomanip>
#include <string>
#include <stdexcept>
using namespace std;
using U=uint64_t;
using I=int64_t;
struct Wide {
 U l,h;
 Wide(U a,U b){l=_umul128(a,b,&h);}
 Wide& operator+=(Wide b){auto c=_addcarry_u64(0,l,b.l,&l); h+=b.h+c;return *this;}
 U rem(U p) const {if(!h)return l%p; U r; _udiv128(h,l,p,&r);return r;}
};
struct Poly{U x,y,z;};
Poly sq(Poly a,U p){
 auto [x,y,z]=a;
 Wide c(2*y,z),d(z,z),u(x,x),v(2*x,y),w(y,y);
 u+=c; v+=c; v+=d; w+=Wide(2*x,z); w+=d;
 return {u.rem(p),v.rem(p),w.rem(p)};
}
bool qr[23];
struct Move{int trace; U delta;};
Move cubic(U p){
 if(p==23)return {1,0}; // local Euler coefficient. Never charge this to the widget.
 if(!qr[p%23])return {0,0};
 Poly b{0,1,0};
 for(U bit=(1ULL<<(63-__lzcnt64(p)))>>1;bit;bit>>=1){
  b=sq(b,p);
  if(p&bit)b={b.z,(b.x+b.z)%p,b.y};
 }
 if(!b.x && b.y==1 && !b.z)return {2,0};
 Poly c=sq(b,p);
 U d=(3*c.z+2*c.y+7*p-3*b.y-2*(b.x+b.z))%p;
 if((Wide(d,d).rem(p)+23)%p)throw runtime_error("delta");
 return {-1,d};
}
struct Hit {int x=0,y=0; short coeff=0,count=0;};
constexpr U width=1ULL<<21;
constexpr int M=8192;
constexpr int R=128;
const double L=log(2.);
struct Grid{
 array<double,M+4> impulse{};
 array<double,R> cuts{};
 U primes=0,pos=0,neg=0,green=0,swaps=0,ram=0;
 double sum=0,err=0;
 void add(U p,int tr,int k,int &j){
  while(j<R && p>=exp2(k+double(j)/R))cuts[j++]=sum;
  if(!tr || p==23)return;
  double s=-tr*log(double(p)), y=s-err,t=sum+y;
  err=(t-sum)-y; sum=t;
  double u=(log2(double(p))-k)*M;
  int a=int(u); double f=u-a;
  double w=s/sqrt(double(p));
  impulse[a]-=w*f*(1-f)*(2-f)/6;
  impulse[a+1]+=w*(1+f)*(1-f)*(2-f)/2;
  impulse[a+2]+=w*(1+f)*f*(2-f)/2;
  impulse[a+3]-=w*(1+f)*f*(1-f)/6;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int lo=stoi(argv[1]),hi=stoi(argv[2]);
 if(lo<1||lo>=hi||hi>38)return 2;
 for(int i=1;i<23;i++)qr[i*i%23]=true;
 vector<U> base;
 vector<bool> composite((1<<19)+1);
 for(U p=2;p<composite.size();p++)if(!composite[p]){
  base.push_back(p);
  for(U j=p*p;j<composite.size();j+=p)composite[j]=true;
 }
 for(int k=lo;k<hi;k++){
  auto start=chrono::steady_clock::now();
  string stem="word"+to_string(k);
  if(ifstream(stem+".txt"))throw runtime_error("output exists");
  Grid g; int j=0;
  ofstream word;
  if(k<25)word.open(stem+".bin",ios::binary);
  U end=2ULL<<k;
  for(U a=1ULL<<k;a<end;a+=width){
   U b=min(a+width,end);
   vector<Hit> h(b-a);
   vector<uint8_t> marked(b-a);
   for(U p:base){
    if(p*p>=b)break;
    for(U v=max(p*p,(a+p-1)/p*p);v<b;v+=p)marked[v-a]=1;
   }
   // Each pentagonal pair gives n=(x^2+23y^2)/24, x,y = -1 mod 6.
   // For absolute X,Y positive and coprime to 6 choose the unique signs.
   for(I Y=1;23*Y*Y<24*I(b);Y+=Y%6==1?4:2){
    int y=int(Y%6==1?-Y:Y);
    I t=23*Y*Y, A=24*I(a)-t, B=24*I(b)-t;
    I X=I(sqrt(double(max<I>(0,A))));
    while(X*X<A)X++;
    while(X%6!=1 && X%6!=5)X++;
    for(;X*X<B;X+=X%6==1?4:2){
     U n=(X*X+t)/24;
     if(marked[n-a])continue;
     int x=int(X%6==1?-X:X);
     auto &v=h[n-a];
     if(v.count && (I(x)*v.y+I(y)*v.x)%I(n)!=0)
      throw runtime_error("unpaired eta roots at "+to_string(n));
     v.x=x; v.y=y; v.coeff+=((x-y)%4==0?1:-1); v.count++;
    }
   }
   for(U p=a;p<b;p++)if(!marked[p-a]){
    auto [tr,d]=cubic(p);
    Hit v=h[p-a];
    if(v.coeff!=tr || v.count!=abs(tr) || (d && (I(d)*v.y+v.x)%I(p)!=0)){
     cerr<<"mismatch "<<p<<" "<<tr<<" "<<d<<" "<<v.x<<" "<<v.y<<" "<<v.count<<endl;
     return 1;
    }
    int id=p==23?4:tr==0?0:tr==2?1:2*d<=p?2:3;
    if(k<25){uint32_t value=uint32_t(8*p+id);word.write((char*)&value,4);}
    g.primes++; if(!id)g.swaps++;else if(id==1)g.green++;else if(id==2)g.pos++;else if(id==3)g.neg++;else g.ram++;
    g.add(p,tr,k,j);
   }
   if(ifstream("STOP"))return 3;
  }
  while(j<R)g.cuts[j++]=g.sum;
  if(k<25){word.close();if(!word)return 4;}
  ofstream f(stem+".txt"); f<<setprecision(17);
  f<<k<<" "<<g.primes<<" "<<g.green<<" "<<g.pos<<" "<<g.neg<<" "<<g.swaps<<" "<<g.ram<<" "<<g.sum<<"\n";
  for(auto x:g.cuts)f<<x<<" ";
  f<<"\n"; for(auto x:g.impulse)f<<x<<" ";
  f<<"\n";f.close();if(!f)return 4;
  cout<<k<<" "<<g.primes<<" "<<g.pos+g.neg<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}

