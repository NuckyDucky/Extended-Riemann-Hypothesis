// Five zero-error continuations after 15 common signed readings.
// Only queries (signed139 - ordinary277)[i] in F_3 are used.
// The returned terminal route maps each pair of earlier trits to a final
// question or a stop. The separate verifier sees only rows and input words.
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
constexpr int height=10,limit=300000;
constexpr int bins=2187;
Word sets[11][3][lim];
Count tries=0,back=0;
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

struct Route {int first,second[3],pairSlot,last;};
struct Finish {Route route[5];};
Finish tips[bins];
int common[11][bins];
// Inside a ten-word list, an edge ij means there is a continuation with
// all eight other words finishing by 17. Keep the entire policy per edge.
bool perfect(int mask,const int* edges,Route routes[][10],Finish& result,int depth){
    if(!mask)return true;
    int i=std::countr_zero(unsigned(mask)); mask-=1<<i;
    for(int p=edges[i]&mask;p;p&=p-1){
        int j=std::countr_zero(unsigned(p));
        if(perfect(mask^(1<<j),edges,routes,result,depth+1)){
            result.route[depth]=routes[i][j];return true;
        }
    }
    return false;
}
bool tail(const Word* s,int n,Finish& result){
    check(n>=0&&n<=10,"ten-word bound");
    int edges[10]={};
    Route routes[10][10];
    for(int i=0;i<arows;++i){
        int r=available[i],c[3]={},t=0;
        Word blocks[3][4];int idx[3][4];
        for(;t<n;t++){
            int a=dot(r,s[t]);if(c[a]==(n==10?4:3))break;
            idx[a][c[a]]=t;blocks[a][c[a]++]=s[t];
        }
        if(t<n)continue;
        Route rule{r,{-1,-1,-1},-1,-1};
        if(n<=9){
            bool ok=true;
            for(int a=0;a<3;a++){
                rule.second[a]=row_sep(blocks[a],c[a]);
                if(rule.second[a]==-2){ok=false;break;}
            }
            if(ok){for(auto& q:result.route)q=rule;return true;}
            continue;
        }
        if(c[0]<3||c[1]<3||c[2]<3) continue;
        int a=c[0]==4?0:c[1]==4?1:2,b=(a+1)%3,e=(a+2)%3;
        rule.second[b]=row_sep(blocks[b],3);
        rule.second[e]=row_sep(blocks[e],3);
        if(rule.second[b]==-2||rule.second[e]==-2)continue;
        int added=0;
        for(int j=0;j<arows;++j){
            int f=available[j], mask=0, d[3]={},p=-1,q=-1,u=-1;
            for(int z=0;z<4;++z) {
                int v=dot(f,blocks[a][z]);
                if(mask&(1<<v)){p=d[v];q=idx[a][z];u=v;}else d[v]=idx[a][z];
                mask|=1<<v;
            }
            if(mask!=7||p<0||q<0||(edges[p]&(1<<q)))continue;
            Word two[]={s[p],s[q]}; rule.last=row_sep(two,2);
            if(rule.last==-2)continue;
            rule.second[a]=f;rule.pairSlot=3*a+u;
            routes[p][q]=routes[q][p]=rule;
            edges[p]|=1<<q;edges[q]|=1<<p;added++;
        }
        if(added&&perfect(1023,edges,routes,result,0))return true;
    }
    return false;
}

bool solve(const Word* s,int n,int h,int index){
    if(--allowance<0)return false;
    if(h==3)return tail(s,n,tips[index]);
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
        if(solve(sets[h][u],c[u],h-1,3*index+u)&&solve(sets[h][v],c[v],h-1,3*index+v)&&solve(sets[h][l],c[l],h-1,3*index+l)){
            common[h][index]=r;return true;
        }
        ++back;
    }
    return false;
}

// Audit the actual row transcripts, not the matching and search data.
int ask(int row,Word x){
    check(0<=row&&row<81,"row range");
    return B[row].at(x);
}
struct List {int size;Word s[10];};
List leaves[bins];
Count sizeCount[11]{},lengths[19]{},sums[91]{};
void verify(const Word* raw,int n){
    for(auto& leaf:leaves)leaf.size=0;
    for(int j=0;j<n;++j){
        int index=0;
        for(int h=height;h>3;--h)index=3*index+ask(common[h][index],raw[j]);
        List& leaf=leaves[index];
        check(leaf.size<10,"oversized terminal list");
        leaf.s[leaf.size++]=raw[j];
    }
    for(int i=0;i<bins;++i){
        const List& leaf=leaves[i];
        int cost[10]={};
        ++sizeCount[leaf.size];
        for(const auto& rule:tips[i].route){
            // A stop at 16 or 17 reserves all its ternary descendants.
            unsigned covered=0;int longCount=0;
            for(int j=0;j<leaf.size;++j){
                Word x=leaf.s[j];
                int a=ask(rule.first,x),b=rule.second[a];
                int depth=16;
                unsigned occupy;
                if(b==-1)occupy=511u<<(9*a);
                else {
                    int slot=3*a+ask(b,x);depth++;
                    if(slot==rule.pairSlot){
                        occupy=1u<<(3*slot+ask(rule.last,x));depth++;longCount++;
                    }else occupy=7u<<(3*slot);
                }
                check(!(covered&occupy),"transcript collision");
                covered|=occupy;
                cost[j]+=depth;++lengths[depth];
            }
            check(longCount==(leaf.size==10?2:0),"late pair count");
        }
        for(int j=0;j<leaf.size;++j){
            check(leaf.size==10?cost[j]==86:cost[j]<=85,"pointwise cost");
            ++sums[cost[j]];
        }
    }
}
void run(int groups){
    make_rows();
    for(int i=0;i<N;++i) if(std::find(prefix,prefix+(18-height),i)==prefix+(18-height)) available[arows++]=i;
    for(int i=0;i<R;++i)for(int j=0;j<R;++j)addTable[i][j]=addDigitwise(i,j);
    generate(leftSide,0,13);generate(rightSide,13,14);
    int trim=three[height-4],width=M/trim;
    std::vector<int> start(width+1),at(width);
    std::vector<Word> words;
    int peak=0,hard=0;
    Count inputs=0;
    // 2^27 bits. Repetition is disallowed, and the final total proves coverage.
    std::vector<Count> seen((FULL+1)/64,0);

    std::cout<<"prefix "<<18-height<<" common 15 plans 5"<<" limit "<<limit<<" groups "<<groups<<"\n";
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
            if(!solve(raw,n,height,0)){
                std::cerr<<"FAIL "<<a<<" "<<k<<" n "<<n<<" left "<<allowance<<"\n";
                throw std::logic_error("no solution detected");
            }
            hard=std::max(hard,limit-allowance);
            verify(raw,n);
        }
        if(a%5==0||a+1==groups)std::cout<<"group "<<a+1<<" words "<<inputs<<" max initial list "<<peak<<" max nodes tried "<<hard<<" retries "<<back<<std::endl;
    }
    Count total=0,checked=0,evaluations=0;
    for(int n=0;n<=10;++n){
        total+=sizeCount[n];checked+=sizeCount[n]*n;
        if(sizeCount[n])std::cout<<"list size "<<n<<" count "<<sizeCount[n]<<"\n";
    }
    for(int j=0;j<19;++j)if(lengths[j]){
        std::cout<<"readings "<<j<<" paths "<<lengths[j]<<"\n";evaluations+=lengths[j];
    }
    for(int j=0;j<91;++j)if(sums[j])std::cout<<"sum of five depths "<<j<<" words "<<sums[j]<<"\n";
    std::cout<<"lists "<<total<<" words "<<checked<<" paths "<<evaluations<<"\n";
    check(checked==inputs&&evaluations==5*inputs,"lost words");
    check(sums[86]==10*sizeCount[10],"missed terminal labels");
    if(groups==A){
        check(total==14348907&&inputs==134217728,"global count mismatch");
        for(auto mask:seen)check(~mask==0,"absent sign word");
        check(sizeCount[10]>0,"missing sharp witness");
    }
}
}
int main(int argc,char** argv){
    try{
        int groups=(argc==1?A:std::stoi(argv[1]));
        check(1<=groups&&groups<=A&&argc<=2,"invalid number of groups");
        pairs::run(groups);
        std::cout<<(groups==A?"ALL PASS":"partial pass")<<"\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
