// Zero-error trees for the physical signed coordinates after the ordinary report.
// Prefix bins are generated directly by the verified Eighteen enumerator.
// Only the original matrix and the digit enumeration are shared.
// The original driver has C++ main's implicit return and is never invoked.
#ifdef _MSC_VER
#pragma warning(push)
#pragma warning(disable:4715)
#endif
#define main single_tree_check
#include "WidthAdaptive.cpp"
#undef main
#ifdef _MSC_VER
#pragma warning(pop)
#endif
#include <chrono>
#ifdef _MSC_VER
#include <intrin.h>
#endif
namespace pairs {
constexpr int lim=24000;

constexpr int three[]={1,3,9,27,81,243,729,2187,6561,19683,59049};
int height,coins,late,limit;
Word sets[11][3][lim];
Count calls=0,tries=0,back=0;
int allowance=0;
int available[81],arows=0;
int dot(int r,Word x){
#ifdef _MSC_VER
    const Row& b=B[r];
    return (2*__popcnt((x^b.neg)&(b.pos|b.neg))+54-b.count)%3;
#else
    return B[r].at(x);
#endif
}

int hits[11][500],nohit[11][500];
int row_sep(const Word* s,int n) {
    if(n<=1)return -1;
    if(n>3)return -2;
    for(int i=0;i<arows;i++){
        int r=available[i],a=dot(r,s[0]),b=dot(r,s[1]);
        if(a==b) continue;
        if(n==2)return r;
        int c=dot(r,s[2]);if(a!=c&&b!=c) return r;
    }
    return -2;
}
bool perfect(int mask,const int* edges){
    if(!mask)return true;
    int i=std::countr_zero(unsigned(mask)); mask-=1<<i;
    for(int p=edges[i]&mask;p;p&=p-1)
        if(perfect(mask^(p&-p),edges))return true;
    return false;
}
bool tail(const Word* s,int n){
    int edges[10]={};
    for(int i=0;i<arows;++i){
        int r=available[i],c[3]={},t=0;
        Word blocks[3][4];int idx[3][4];
        for(;t<n;t++){
            int a=dot(r,s[t]);if(c[a]==(n==10?4:3))break;
            idx[a][c[a]]=t;blocks[a][c[a]++]=s[t];
        }
        if(t<n)continue;
        if(n<=9){
            if(row_sep(blocks[0],c[0])!=-2&&row_sep(blocks[1],c[1])!=-2&&row_sep(blocks[2],c[2])!=-2)return true;
            continue;
        }
        if(c[0]<3||c[1]<3||c[2]<3) continue;
        int a=c[0]==4?0:c[1]==4?1:2;
        if(row_sep(blocks[(a+1)%3],3)==-2||row_sep(blocks[(a+2)%3],3)==-2)continue;
        int added=0;
        for(int j=0;j<arows;++j){
            int f=available[j], mask=0, d[3]={},p=-1,q=-1;
            for(int z=0;z<4;++z) {
                int v=dot(f,blocks[a][z]);
                if(mask&(1<<v)){p=d[v];q=idx[a][z];}else d[v]=idx[a][z];
                mask|=1<<v;
            }
            if(mask!=7||(edges[p]&(1<<q)))continue;
            Word two[]={s[p],s[q]}; if(row_sep(two,2)==-2)continue;
            edges[p]|=1<<q;edges[q]|=1<<p;added++;
        }
        if(added&&perfect(1023,edges))return true;
    }
    return false;
}

bool solve(const Word* s,int n,int h){
    if(--allowance<0)return false;
    int z=std::min(499,n);
    if(h==3){
        if(tail(s,n)){++hits[h][z];return true;}
        ++nohit[h][z];return false;
    }
    int cap=10*three[h-4];
    int rem=3*cap-n;
    if(rem<0)return false;
    int best=cap-(rem*3/10);
    for(int phase=0;phase<(best==cap?1:2);++phase)for(int a=0;a<arows;++a){
        if(allowance<0) return false;
        ++tries;
        int r=available[a], c[3]={},j=0;
        int maxw=phase?cap:best;
        for(;j<n;++j){
            Word x=s[j];int t=dot(r,x);
            if(c[t]==maxw) break;
            sets[h][t][c[t]++]=x;
        }
        if(j!=n)continue;
        int u=0,v=1,l=2;
        if(c[u]<c[v])std::swap(u,v);
        if(c[v]<c[l])std::swap(v,l);
        if(c[u]<c[v])std::swap(u,v);
        if(phase&&c[u]<=best)continue;
        if(solve(sets[h][u],c[u],h-1)&&solve(sets[h][v],c[v],h-1)&&solve(sets[h][l],c[l],h-1)){
            ++hits[h][z];return true;
        }
        ++back;
    }
    ++nohit[h][z];return false;
}
void show(){
for(int h=3;h<=6;h++){
    for(int n=10*three[h-3]-std::min(12,three[h-3]+1);n<=10*three[h-3];n++) {
        if(hits[h][n]+nohit[h][n]>0)std::cout<<"h "<<h<<" n "<<n<<" yes "<<hits[h][n]<<" no "<<nohit[h][n]<<"\n";
    }
}
}
void run(int groups){
    make_rows();
    for(int i=0;i<N;++i) if(std::find(prefix,prefix+(18-height),i)==prefix+(18-height)) available[arows++]=i;
    for(int i=0;i<R;++i)for(int j=0;j<R;++j)addTable[i][j]=addDigitwise(i,j);
    generate(leftSide,0,13);generate(rightSide,13,14);
    int trim=three[height-4],width=M/trim;
    std::vector<int> start(width+1),at(width),cost(lim);
    std::vector<Word> words;
    int peak=0,maxcost=0,hard=0;
    Count inputs=0,totalReads=0,trees=0,attain=0;
    Count spectrum[19]={};
    // 2^27 bits. Repetition is disallowed, and the final total proves coverage.
    std::vector<Count> seen((FULL+1)/64,0);
    auto begin=std::chrono::steady_clock::now();
    std::cout<<"prefix "<<18-height<<" seeds "<<coins<<" late "<<late<<" limit "<<limit<<" groups "<<groups<<"\n";
    for(int a=0;a<groups;++a){
        std::fill(start.begin(),start.end(),0);
        enumerate_bucket(a,[&](int k,Word){ ++start[k/trim+1]; });
        for(int k=0;k<width;++k){at[k]=start[k];start[k+1]+=start[k];}
        words.resize(start[width]);
        enumerate_bucket(a,[&](int k,Word x){words[at[k/trim]++]=x;});
        for(int k=0;k<width;k++){
            int n=start[k+1]-start[k];
            if(!n)continue;
            check(n<=lim,"bin overflow");
            peak=std::max(peak,n);inputs+=n;
            Word* raw=words.data()+start[k];
            for(int j=0;j<n;++j){
                Word x=raw[j];
                check(x<=FULL,"invalid sign word");
                auto &cell=seen[x>>6]; Count mask=Count(1)<<(x&63);
                check(!(cell&mask),"repeated word");cell|=mask;
                int key=0;
                for(int q=0;q<18-height;++q) key=3*key+B[prefix[q]].at(x);
                check(key==a*width+k,"unexpected prefix membership");
            }

            allowance=limit;
            if(!solve(raw,n,height)){
                std::cerr<<"FAIL "<<a<<" "<<k<<" n "<<n<<" left "<<allowance<<"\n";
                show();throw std::logic_error("no solution detected");
            }
            hard=std::max(hard,limit-allowance);
        }
        std::cout<<a+1<<" words "<<inputs<<" peak "<<peak<<" max "<<hard<<" back "<<back<<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<std::endl;
    }
    show();
}
}
int main(int argc,char** argv){
    using namespace pairs;
    try {
        check(argc==6,"usage: SignedCover height coins late groups trial-limit");
        height=std::stoi(argv[1]);coins=std::stoi(argv[2]);late=std::stoi(argv[3]);
        int groups=std::stoi(argv[4]);limit=std::stoi(argv[5]);
        check(4<=height&&height<=10&&0<late&&late<coins&&coins<=32&&groups>=1&&groups<=81,"bad parameters");
        run(groups);
        std::cout<<(groups==A?"ALL PASS":"partial pass")<<"\n";return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
