// Exact finite verification of an optimal follow-up after the 277 reading.
// C++20, standard library only. Compile with optimizations. No input files.
// The answer on row i is (signed139 - ordinary277)[i], in F_3.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint32_t;
using Count = std::uint64_t;
constexpr int N=81, H=27, K=14, A=81, R=243, M=R*R;
constexpr Word FULL=(Word(1)<<H)-1;
constexpr int power[] = {1,3,9,27,81};
constexpr int prefix[K] = {29,53,28,7,71,33,49,48,35,12,57,42,50,34};
void check(bool t, const char* msg) { if (!t) throw std::runtime_error(msg); }

// Coefficients stored as positive and negative bit masks, low bit for path 0.
struct Row {
    Word pos=0, neg=0;
    int count=0;
    int at(Word x) const {
        // Bit j set means +1. A cleared bit means -1.
        return (2*std::popcount((x^neg)&(pos|neg))+54-count)%3;
    }
};
std::array<Row,N> B;
std::array<int,N-K> pool;
void make_rows() {
    // Lift each impulse from the terminal through four cyclic interleavings.
    // Its first-component terminal is at digit 0, followed by the three
    // address digits in reverse order. The last lift sees the lowest digit.
    for (int j=0;j<H;++j) {
        std::array<int,N> x{}; x[0]=1;
        for(int t=27, m=1; t>=1; t/=3, m*=3) {
            std::array<int,N> y{};
            int a=j/t%3, r=(j%t==0 && a>0) ? 3-a : a;
            const int e=r==0 ? 4 : 2, o=r==2 ? 1 : 5;
            for (int h=0;h<m;++h) {
                int i=a+3*h;
                y[i]+=x[h];
                y[(i+6*m-e)%(3*m)]-=x[h];
                y[(i+6*m-o)%(3*m)]+=x[h];
            }
            for (int i=0;i<3*m;++i) x[i]=(y[i]+90)%3;
        }
        for (int i=0;i<N;++i) {
            if (x[i]==1) B[i].pos |= Word(1)<<j;
            if (x[i]==2) B[i].neg |= Word(1)<<j;
        }
    }
    int k=0;
    for (int i=0;i<N;++i) {
        B[i].count=std::popcount(B[i].pos|B[i].neg);
        check((B[i].pos & B[i].neg)==0, "overlapping signs");
        if (std::find(prefix,prefix+K,i)==prefix+K) {
            check(k<N-K, "prefix repeats");
            pool[k++]=i;
        }
    }
    check(k==N-K, "invalid prefix");
}

// Encode 14 answers in groups of 4, 5, 5. The two halves of an input
// word are joined by digitwise addition modulo 3, never by integer carry.
struct Half { Word x; int lo,hi; };
using Groups=std::array<std::vector<Half>,A>;
Groups leftSide, rightSide;
int addDigitwise(int a,int b) {
    int z=0;
    for (int t=1; t<R; t*=3) z+=((a/t+b/t)%3)*t;
    return z;
}
int negative(int a) {return addDigitwise(a,a);}
int addTable[R][R];

void generate(Groups& groups,int start,int length) {
    for (Word w=0;w<(Word(1)<<length);++w) {
        Word x=w<<start;
        int parts[3]={0,0,0};
        for(int k=0;k<K;++k) {
            const Row& r=B[prefix[k]];
            int dot=0;
            for (int j=start;j<start+length;++j) {
                int c=int((r.pos>>j)&1)-int((r.neg>>j)&1);
                dot+=((x>>j)&1) ? c : -c;
            }
            int index=(k<4)?0:((k<9)?1:2);
            parts[index]=3*parts[index]+(dot+54)%3;
        }
        groups[parts[0]].push_back({x,parts[1],parts[2]});
    }
}
template<class Visit> void enumerate_bucket(int a,Visit visit) {
    for (int l=0;l<A;++l) {
        int r=addTable[a][negative(l)];
        check(addTable[l][r]==a, "initial four answers");
        for (auto x:leftSide[l]) for (auto y:rightSide[r]) {
            int k=addTable[x.lo][y.lo]*R+addTable[x.hi][y.hi];
            visit(k,x.x|y.x);
        }
    }
}

// At an adaptive node, test rows in increasing order. Take the first
// for which every answer class can be finished within the remaining budget.
// The stack width is bounded by 3^4 and the depth by 4.
struct Tree {
    Count depth[5]{};
    Count nodes[4]{};
    void append(const Tree& other) {
        for (int i=0;i<5;++i) depth[i]+=other.depth[i];
        for (int i=0;i<4;++i) nodes[i]+=other.nodes[i];
    }
    Count leaves() const {return depth[0]+depth[1]+depth[2]+depth[3]+depth[4];}
};
Count backtracks=0;
bool plan(const Word* x, int n, int budget, Tree& result) {
    if (n<=1) {result.depth[4-budget]=n; return true;}
    if (!budget || n>power[budget]) return false;
    const int cap=power[budget-1];
    Word subset[3][27];
    for (int i:pool) {
        int cnt[3]={0,0,0}, j=0;
        for (;j<n;++j) {
            const int t=B[i].at(x[j]);
            if (cnt[t]==cap) break;
            subset[t][cnt[t]++]=x[j];
        }
        if (j<n || cnt[0]==n || cnt[1]==n || cnt[2]==n) continue;
        Tree tree;
        ++tree.nodes[4-budget];
        bool valid=true;
        for (int t=0;t<3;++t) if (cnt[t]) {
            Tree sub;
            if (!plan(subset[t],cnt[t],budget-1,sub)) {valid=false; break;}
            tree.append(sub);
        }
        if (valid) {result=tree; return true;}
        ++backtracks;
    }
    return false;
}

int main(int argc, char** argv) {
    try {
        make_rows();
        if (argc==2 && std::string(argv[1])=="--rows") {
            for (auto r:B) std::cout<<r.pos<<" "<<r.neg<<"\n";
            return 0;
        }
        const bool countOnly=argc==2 && std::string(argv[1])=="--counts";
        check(argc==1 || countOnly, "unknown argument");
        for (int i=0;i<R;++i) for (int j=0;j<R;++j) addTable[i][j]=addDigitwise(i,j);
        generate(leftSide,0,13);
        generate(rightSide,13,14);
        std::cout<<"first 14 coordinates (zero-based)";
        for (int i:prefix) std::cout<<" "<<i;
        std::cout<<"\n";
        std::vector<int> start(M+1), cursor(M);
        std::vector<Word> words;
        Tree total;
        Count nWords=0, nBins=0, sum=0, square=0;
        int worst=0, light=1<<H;
        for (int a=0;a<A;++a) {
            std::fill(start.begin(),start.end(),0);
            enumerate_bucket(a,[&](int k,Word){++start[k+1];});
            for(int k=0;k<M;++k) {
                int n=start[k+1];
                worst=std::max(worst,n); light=std::min(light,n);
                nBins+=(n!=0);
                cursor[k]=start[k];
                start[k+1]+=start[k];
            }
            nWords+=start[M];
            if (countOnly) continue;
            check(worst<=81,"fixed prefix has an oversized class");
            words.resize(start[M]);
            enumerate_bucket(a,[&](int k,Word x){
                check(cursor[k]<start[k+1], "bucket overflow");
                words[cursor[k]++]=x;
                sum+=x;
                square+=Count(x)*x;
            });
            for (int k=0;k<M;++k) {
                check(cursor[k]==start[k+1], "bucket size");
                const int n=start[k+1]-start[k];
                if (n==0) continue;
                Tree t;
                if (!plan(words.data()+start[k],n,4,t)) {
                    std::cerr<<"failed class "<<a<<" "<<k<<" population "<<n<<"\n";
                    return 1;
                }
                check(t.leaves()==Count(n),"lost candidates");
                total.append(t);
            }
            if (a%10==0) std::cout<<"groups "<<a+1<<"/81  inputs "<<nWords<<"  max "<<worst<<std::endl;
        }
        std::cout<<"nonempty classes "<<nBins<<" of "<<A*M<<"  min "<<light<<"  max "<<worst<<"\n";
        check(nWords==Count(FULL)+1,"wrong word count");
        if (countOnly) return 0;
        check(total.leaves()==nWords,"wrong leaf count");
        check(sum==Count(FULL)*(nWords/2), "first moment");
        Count expected=(nWords/2)*FULL*((2*Count(FULL)+1)/3);
        check((2*Count(FULL)+1)%3==0 && square==expected,"second moment modulo 2^64");
        std::cout<<"leaves at depth";
        for (int i=0;i<5;++i) std::cout<<" "<<K+i<<"="<<total.depth[i];
        std::cout<<"\ndecisions at depth";
        for (int i=0;i<4;++i) std::cout<<" "<<K+i<<"="<<total.nodes[i];
        std::cout<<"\nbacktracks "<<backtracks<<"\n";
        std::cout<<"leaves "<<total.leaves()<<"  sum "<<sum<<"  sum of squares mod 2^64 "<<square<<"\n";
        std::cout<<"PASS\n";
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
