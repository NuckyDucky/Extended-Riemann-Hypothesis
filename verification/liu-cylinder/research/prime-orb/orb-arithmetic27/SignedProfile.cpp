#define main original_full_search
#include "WidthAdaptive.cpp"
#undef main
int main() {
 make_rows();
 for(int i=0;i<R;i++) for(int j=0;j<R;j++) addTable[i][j]=addDigitwise(i,j);
 generate(leftSide,0,13);generate(rightSide,13,14);
 std::array<int,15> low{},high{}; low.fill(1<<28);
 int ord[]={1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,1594323,4782969};
 std::vector<int> size(M);
 for(int a=0;a<A;++a) {
  std::fill(size.begin(),size.end(),0);
  enumerate_bucket(a,[&](int k,Word){ ++size[k]; });
  for(int level=14;level>=4;--level) {
   int width=M/ord[14-level];
   for(int k=0;k<width;k++) {
    low[level]=std::min(low[level],size[k]);
    high[level]=std::max(high[level],size[k]);
   }
   for(int k=0;k<width/3;k++)size[k]=size[3*k]+size[3*k+1]+size[3*k+2];
  }
 }
 for(int level=4;level<=14;++level) {
  int cap=ord[18-level];
  std::cout<<level<<" min "<<low[level]<<" max "<<high[level]<<" cap "<<cap<<" best per word "<<double(cap-high[level])/(2*high[level])<<"\n";
 }
}
