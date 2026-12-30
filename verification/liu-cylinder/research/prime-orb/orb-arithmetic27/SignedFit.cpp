// Zero-error trees for the physical signed coordinates after the ordinary report.
// Prefix bins are generated directly by the verified Eighteen enumerator.
#define main single_tree_check
#include "WidthAdaptive.cpp"
#undef main
#include <chrono>
#ifdef _MSC_VER
#include <intrin.h>
#endif
namespace mixed {
constexpr int lim=20000;
constexpr Word early=Word(1)<<H;
constexpr int three[]={1,3,9,27,81,243,729,2187,6561,19683};
int height,coins,late,limit;
Word sets[10][3][lim],input[lim];
Count calls=0,tries=0,back=0,cuts=0;
int allowance=0;
int available[81],arows=0;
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
    int peak=cap;
    if (h>=4) {
        int w=0;
        for(int j=0;j<n;++j) w+=weight(s[j]);
        int spare=3*cap-w;
        if (spare<0) return -2;
        peak=cap-spare/6;
    }
    int rounds=peak==cap?1:2;
    for(int phase=0;phase<rounds;phase++)for(int a=0;a<arows;++a){
        if(--allowance<0)break;
        ++tries;
        int r=available[a], wt[3]={},c[3]={},j=0;
        for(;j<n;++j){
            Word x=s[j];
            int t=dot(r,x);
            wt[t]+=weight(x);
            if(wt[t]>(phase==0?peak:cap)) break;
            sets[h][t][c[t]++]=x;
        }
        if(j!=n||c[0]==n||c[1]==n||c[2]==n)continue;
        if(phase==1&&wt[0]<=peak&&wt[1]<=peak&&wt[2]<=peak)continue;
        bool ok=true;
        used=own+1;
        node.row=r;
        for(int v=0;v<3;++v){
            int u=take(sets[h][v],c[v],h-1);
            if(u==-2){ok=false;break;}
            node.child[v]=u;
        }
        if(ok)return own;
        ++back;
    }
    used=own;
    return -2;
}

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
    Count inputs=0,totalReads=0,trees=0;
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
                    cost[j]+=c;totalReads+=c;
                }
                ++trees;
            }
            for(int j=0;j<n;j++){
                maxcost=std::max(maxcost,cost[j]);check(cost[j]<=17*coins+late,"bad expectation");
            }
        }
        if(a%10==0||a==groups-1)std::cout<<"groups "<<a+1<<" words "<<inputs<<" peak "<<peak<<" max trials "<<hard<<" back "<<back<<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<std::endl;
    }
    std::cout<<"trees "<<trees<<" max sum "<<maxcost<<" mean "<<double(totalReads)/(inputs*coins)<<" calls "<<calls<<" trials "<<tries<<"\n";
    if(groups==A)check(inputs==Count(FULL)+1,"word count");
}
}
int main(int argc,char** argv){
    using namespace mixed;
    try {
        check(argc==6,"usage: SignedMix height coins late groups trial-limit");
        height=std::stoi(argv[1]);coins=std::stoi(argv[2]);late=std::stoi(argv[3]);
        int groups=std::stoi(argv[4]);limit=std::stoi(argv[5]);
        check(4<=height&&height<=9&&0<late&&late<coins&&coins<=32&&groups>=1&&groups<=81,"bad parameters");
        run(groups);
        std::cout<<(groups==A?"ALL PASS":"partial pass")<<"\n";return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
