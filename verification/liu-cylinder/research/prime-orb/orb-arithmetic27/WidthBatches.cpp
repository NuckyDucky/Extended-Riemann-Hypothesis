// A second exhaustive proof for 18 follow-up coordinates, in three batches.
// C++20. Standard input is WidthResponses.txt, generated from the recursive
// and cyclic displays by WidthProtocol.py --rows. No precomputed decisions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint32_t;
using L=std::uint64_t;
constexpr U count=1u<<27, radix=531441; // 3^12
constexpr int ask[]={29,53,28,7,71,33,49,48,35,12,57,42,50,34};
constexpr int rows=81;
void test(bool ok,const char* why) { if (!ok) throw std::runtime_error(why); }
bool fixed(int i){return std::find(ask,ask+14,i)!=ask+14;}
struct Response {
    U plus=0, minus=0; int shift=0;
    int apply(U x) const {
        int diff=std::popcount(x & plus)-std::popcount(x & minus);
        return (2*diff+shift)%3;
    }
};
Response dataRow[rows];

void readMatrix() {
    for (int i=0;i<rows;++i) {
        std::string s;
        std::cin>>s;
        test(s.size()==27,"row length");
        for (int k=0;k<27;++k) {
            if (s[k]=='+') dataRow[i].plus|=(1u<<k);
            else if (s[k]=='-') dataRow[i].minus|=(1u<<k);
            else test(s[k]=='.',"matrix entries");
        }
        auto& r=dataRow[i];
        r.shift=81+std::popcount(r.minus)-std::popcount(r.plus);
    }
}
int initial(U x) {return 3*dataRow[ask[0]].apply(x)+dataRow[ask[1]].apply(x);}
U key(U x) {
    U k=0;
    for (int i=2;i<14;++i) k=3*k+dataRow[ask[i]].apply(x);
    return k;
}
struct Selection {
    const U* group;
    int n;
    L done[2]{};
    L bin[rows][3];  // filled lazily, one row at a time
    void fill(int r) {
        L flag=L(1)<<(r%64);
        if (done[r/64]&flag) return;
        done[r/64]|=flag;
        bin[r][0]=bin[r][1]=bin[r][2]=0;
        for (int i=0;i<n;++i) bin[r][dataRow[r].apply(group[i])]|=L(1)<<i;
    }
    // Find two simultaneous readings whose ordered pair separates this subset.
    bool finish(L f,int& first,int& second,int prev1,int prev2) {
        if (!(f&(f-1))) { first=second=-1; return true; }
        for (int a=80;a>=1;--a) {
            if (fixed(a) || a==prev1 || a==prev2) continue;
            fill(a);
            L u=f&bin[a][0], v=f&bin[a][1], w=f&bin[a][2];
            if (std::max({std::popcount(u),std::popcount(v),std::popcount(w)})>3) continue;
            if (u==f || v==f || w==f) continue;
            for (int b=a-1;b>=0;--b) {
                if (fixed(b) || b==prev1 || b==prev2) continue;
                fill(b);
                bool ok=true;
                for (int d=0;d<3 && ok;d++) {
                    for (auto h:{u,v,w}) {
                        L s=h&bin[b][d];
                        if (s&(s-1)) {ok=false;break;}
                    }
                }
                if (ok) {first=a;second=b;return true;}
            }
        }
        return false;
    }
    // Choose the next pair, then one final pair per realized response.
    // The last test uses the input words themselves and no bit-plane partition.
    bool batches(L& leaves,L& tries,L& worstTries,L& biggest,L& last) {
        int j1[9],j2[9];
        L local=0;
        for(int a=80;a>=1;--a) {
            if (fixed(a)) continue;
            fill(a);
            for(int b=a-1;b>=0;--b) {
                if (fixed(b)) continue;
                fill(b);
                ++local;
                L cells[9], mx=0;
                for (int r=0;r<9;++r) {
                    cells[r]=bin[a][r/3]&bin[b][r%3];
                    mx=std::max(mx,L(std::popcount(cells[r])));
                }
                if (mx>9) continue;
                int h=0;
                while (h<9 && finish(cells[h],j1[h],j2[h],a,b)) ++h;
                if(h!=9) continue;
                bool used[9][9]{};
                for (int i=0;i<n;++i) {
                    U x=group[i];
                    int t=3*dataRow[a].apply(x)+dataRow[b].apply(x);
                    int z=(j1[t]<0) ? 0 : (3*dataRow[j1[t]].apply(x)+dataRow[j2[t]].apply(x));
                    test(!used[t][z],"identical completed transcript");
                    used[t][z]=true; ++leaves;
                    if (j1[t]>=0) ++last;
                }
                tries+=local; worstTries=std::max(worstTries,local);
                biggest=std::max(biggest,mx);
                return true;
            }
        }
        return false;
    }
};

int main() {
    try {
        readMatrix();
        std::vector<U> countAt(radix+1), endAt(radix), packed;
        L total=0, classes=0, attempts=0, maxAttempts=0, last=0, most=0;
        U mx=0, mn=count;
        // In each pass, scan the entire 27-bit cube directly. Keep only words
        // with this pair of initial answers, then sort on the remaining twelve.
        for (int p=0;p<9;++p) {
            std::fill(countAt.begin(),countAt.end(),0);
            for (U x=0;x<count;++x) if(initial(x)==p) ++countAt[key(x)+1];
            for (U k=0;k<radix;++k) {
                mn=std::min(mn,countAt[k+1]); mx=std::max(mx,countAt[k+1]);
                test(mx<=64,"group too large for one mask");
                endAt[k]=countAt[k]; countAt[k+1]+=countAt[k];
            }
            packed.resize(countAt[radix]);
            for (U x=0;x<count;++x) if (initial(x)==p) {
                U k=key(x);
                test(endAt[k]<countAt[k+1],"sort overflow");
                packed[endAt[k]++]=x;
            }
            for (U k=0;k<radix;++k) {
                test(endAt[k]==countAt[k+1],"incomplete sort");
                int n=int(endAt[k]-countAt[k]);
                if (!n) continue;
                ++classes;
                Selection s;
                s.group=packed.data()+countAt[k]; s.n=n;
                if (!s.batches(total,attempts,maxAttempts,most,last)) {
                    std::cerr<<"failure "<<p<<" "<<k<<" size "<<n<<std::endl;
                    return 1;
                }
            }
            std::cout<<"first pair "<<p/3<<p%3<<" total "<<total<<" max "<<mx<<std::endl;
        }
        test(total==count,"wrong leaf count");
        std::cout<<"prefix classes "<<classes<<" sizes "<<mn<<" through "<<mx<<"\n";
        std::cout<<"second pair options tested "<<attempts<<" maximum per class "<<maxAttempts<<"\n";
        std::cout<<"largest final class "<<most<<"\n";
        std::cout<<"exact leaves at depth 16: "<<total-last<<" and 18: "<<last<<"\n";
        std::cout<<"PASS 14+2+2\n";
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
