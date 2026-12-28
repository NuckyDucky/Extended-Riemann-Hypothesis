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
namespace mixed {
constexpr int lim=24000;
constexpr Word early=Word(1)<<H;
constexpr int three[]={1,3,9,27,81,243,729,2187,6561,19683,59049};
int height,coins,late,limit;
Word sets[11][3][lim],input[lim];
Count calls=0,tries=0,back=0;
int allowance=0;
int available[81],arows=0;
// A leaf due a turn early consumes three slots of a complete ternary tree.
// A leaf due at the last turn consumes one slot. Only the search uses weights.
int weight(Word x) {return 1+int((x>>H)*2);}
int dot(int r,Word x){
#ifdef _MSC_VER
    const Row& b=B[r];
    return (2*__popcnt((x^b.neg)&(b.pos|b.neg))+54-b.count)%3;
#else
    return B[r].at(x);
#endif
}
struct Node {
    int row,child[3];
    Word leaf;
};
Node tree[2*lim+4];
int used;
int take(const Word* s,int n,int h){
    int own=used;
    if(n==0)return -1;
    if(n==1){
        if(!h && (*s&early))return -2;
        Node& leaf=tree[used++];leaf.row=-1;leaf.leaf=*s&FULL;
        return own;
    }
    ++calls;
    if(!h||n>three[h])return -2;
    int cap=three[h-1];
    Node &node=tree[used++];
    if(h==1) {
        if(n>3) return -2;
        for(int i=0;i<n;++i)if(s[i]&early)return -2;
        for(int i=0;i<arows;++i) {
            int r=available[i], t0=dot(r,s[0]), t1=dot(r,s[1]);
            if(t0==t1)continue;
            int t2=(n==3?dot(r,s[2]):3-t0-t1);
            if(t2==t0||t2==t1)continue;
            node.row=r;
            node.child[t0]=used;tree[used].row=-1;tree[used++].leaf=s[0];
            node.child[t1]=used;tree[used].row=-1;tree[used++].leaf=s[1];
            node.child[t2]=n==3?used:-1;
            if(n==3){tree[used].row=-1;tree[used++].leaf=s[2];}
            return own;
        }
        return -2;
    }
    int total=0;
    if(h>=4)for(int j=0;j<n;++j) total+=weight(s[j]);
    int spare=3*cap-total;
    if (spare<0) return -2;
    int peak=h<4?cap:cap-spare/5;
    int best=h<5?cap:cap-(spare*3/11);
    if(best>peak)best=peak;
    int phase=(best==peak?1:0);
    if(peak==cap)phase=2;
    for(;phase<3;++phase)for(int a=0;a<arows;++a){
        if(--allowance<0)break;
        ++tries;
        int r=available[a], wt[3]={},c[3]={},j=0;
        int maxw=phase==0?best:(phase==1?peak:cap);
        for(;j<n;++j){
            Word x=s[j];
            int t=dot(r,x);
            wt[t]+=weight(x);
            if(wt[t]>maxw) break;
            sets[h][t][c[t]++]=x;
        }
        if(j!=n||c[0]==n||c[1]==n||c[2]==n)continue;
        int u=0,v=1,l=2;
        if(h>=4){
            if(wt[u]<wt[v])std::swap(u,v);
            if(wt[v]<wt[l])std::swap(v,l);
            if(wt[u]<wt[v])std::swap(u,v);
            if(phase==2&&peak<cap&&wt[u]<=peak)continue;
            if(phase==1&&best<peak&&wt[u]<=best)continue;
        }
        used=own+1;node.row=r;
        if((node.child[u]=take(sets[h][u],c[u],h-1))!=-2 &&
           (node.child[v]=take(sets[h][v],c[v],h-1))!=-2 &&
           (node.child[l]=take(sets[h][l],c[l],h-1))!=-2) return own;
        ++back;
    }
    used=own;
    return -2;
}

// The verifier sees only the tree and actual readings, never the requested
// early set, input order in the bin, or search heuristic.
int decode(Word x){
    int node=0;
    for(int depth=0;depth<=height;depth++){
        check(0<=node&&node<used,"corrupt tree");
        const Node& v=tree[node];
        if(v.row==-1){check(v.leaf==x,"wrong answer");return depth;}
        check(0<=v.row&&v.row<N,"unknown row");
        node=v.child[B[v.row].at(x)];
    }
    throw std::logic_error("over budget");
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
            std::fill_n(cost.data(),n,0);
            for(int color=0;color<coins;color++){
                int w=0;
                for(int j=0;j<n;j++){
                    bool soon=(j*late+color)%coins>=late;
                    input[j]=raw[j]|(soon?early:0);
                    w+=weight(input[j]);
                }
                used=0;allowance=limit;
                if(w>three[height]||take(input,n,height)!=0){
                    std::cerr<<"FAIL a "<<a<<" k "<<k<<" n "<<n<<" tree "<<color<<" weight "<<w<<"/"<<three[height]<<" residual "<<allowance<<" calls "<<calls<<" tries "<<tries<<" back "<<back<<"\n";
                    throw std::logic_error("no plan found");
                }
                hard=std::max(hard,limit-allowance);
                for(int j=0;j<n;j++){
                    int c=18-height+decode(raw[j]);
                    check(c<=18-int((input[j]&early)!=0),"missed deadline");
                    cost[j]+=c;totalReads+=c;++spectrum[c];
                }
                ++trees;
            }
            for(int j=0;j<n;j++){
                attain+=cost[j]==17*coins+late;
                maxcost=std::max(maxcost,cost[j]);check(cost[j]<=17*coins+late,"bad expectation");
            }
        }
        if(a%10==0||a==groups-1)std::cout<<"groups "<<a+1<<" words "<<inputs<<" peak "<<peak<<" max trials "<<hard<<" back "<<back<<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<std::endl;
    }
    std::cout<<"trees "<<trees<<" max sum "<<maxcost<<" mean "<<double(totalReads)/(inputs*coins)<<" calls "<<calls<<" trials "<<tries<<"\n";
    std::cout<<"total reads "<<totalReads<<" worst inputs "<<attain<<"\n";
    for(int j=0;j<=18;++j)if(spectrum[j])std::cout<<"depth "<<j<<" count "<<spectrum[j]<<"\n";
    if(groups==A){
        check(inputs==Count(FULL)+1,"word count");
        for(auto cell:seen)check(~cell==0,"omitted word");
        check(trees==Count(A)*width*coins,"unexpected number of plans");
    }
}
}
int main(int argc,char** argv){
    using namespace mixed;
    try {
        check(argc==6,"usage: SignedCover height coins late groups trial-limit");
        height=std::stoi(argv[1]);coins=std::stoi(argv[2]);late=std::stoi(argv[3]);
        int groups=std::stoi(argv[4]);limit=std::stoi(argv[5]);
        check(4<=height&&height<=10&&0<late&&late<coins&&coins<=32&&groups>=1&&groups<=81,"bad parameters");
        run(groups);
        std::cout<<(groups==A?"ALL PASS":"partial pass")<<"\n";return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
