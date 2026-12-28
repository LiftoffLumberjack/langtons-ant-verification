// SPDX-License-Identifier: MIT
// Exploratory measurements only. Compare the read at t with the read at t-32.
// A comparison run is maximal, with both mismatches present in the recorded walk.
#include <cstdio>
#include <fstream>
#include <algorithm>
#include <map>
#include <vector>
#include <cstring>
#include <cassert>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
constexpr int R=1700;
static bool colour[2*R][2*R];
int main(){
 puts("w,index,run1,count1,run2,count2");
 for(int n=38;n<=236;n+=2){
  memset(colour,0,sizeof colour);
  int a,b; ifstream f("seed");int marks=0;
  while(f>>a>>b){assert(abs(a)<R&&abs(b)<R);colour[a+R][b+R]=1;marks++;}
  assert(marks==13);
  colour[R+n-26][R+n+28]=colour[R+n-25][R+n+30]=colour[R+n-21][R+n+33]=1;
  int x=R,y=R,h=0,count=0;bool ring[32]={};
  map<int,int> runs;
  for(int t=0;t<7000000;t++){
   assert(min({x,y,2*R-x,2*R-y})>0);
   auto &c=colour[x][y];
   if(t>=32){
     if(c==ring[t%32])count++;
     else {if(t-count-1>=3000000 && count>11)runs[count]++;count=0;}
   }
   ring[t%32]=c;
   h=(h+1-2*c)&3;c=!c;x+=(h==1)-(h==3);y+=(h==0)-(h==2);
  }
  vector<int> fixed;
  for(auto [k,v]:runs)if(v>=15)fixed.push_back(k);
  printf("%d,%d",n,(n-38)/2);
  for(auto k:fixed)printf(",%d,%d",k,runs[k]);
  if(fixed.empty())printf(",,,,");
  puts("");
  if(n<42){assert(fixed.empty());continue;}
  int u=8*n-(n%4?316:313),v=8*n-(n%4?306:309);
  assert(fixed.size()==2&&fixed[0]==u&&fixed[1]==v);
 }
}
