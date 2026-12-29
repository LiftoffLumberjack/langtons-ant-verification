// Standalone finite cross-check. c++ -std=c++17 -O3 check.cpp -o check && ./check
// No table, skips, or saved trajectory inputs. The infinite proofs are in Lean.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Leave assertions enabled.
#endif
using namespace std;
constexpr int n=21, horizon=400000, R=280, W=2*R+1;
constexpr int cut=55209+7592*n+256*n*n;
using Site=pair<int,int>;
const Site seed[]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
const int jump[]={W,1,-W,-1};
int index_of(int x,int y){
 assert(abs(x)<R && abs(y)<R);
 return (y+R)*W+(x+R);
}
struct Grid{
 unsigned char bits[W*W]={};
 int p=index_of(0,0), d=0;
 void set(int x,int y){
  int q=index_of(x,y);assert(bits[q]==0);bits[q]=1;
 }
 Grid(){for(auto [x,y]:seed)set(x,y);}
 void move(){
  auto &b=bits[p];d=(d+5-2*b)%4;b^=1;p+=jump[d];
  assert(p>=W && p<W*(W-1) && p%W!=0 && p%W!=W-1);
 }
};
struct Observation{int p,d,b;};
int main(){
 vector<Observation> history;
 Grid base;
 for(int t=0;t<horizon;++t){
  history.push_back({base.p,base.d,base.bits[base.p]});
  base.move();
 }
 set<Site> anchors;
 int latest=0, changes=0, latest_witnesses=0;
 for(int i=0;i<=n;++i)for(int j=0;j<=n-i;++j)
 for(int e=0;e<2;++e)for(int r=0;r<2;++r){
  int x=24+4*i+2*e, y=52+4*i+4*j+2*e;
  assert(anchors.emplace(x+r,y).second);
  int a=(e?55201:51517)+(e?7560:7304)*i+(e?7592:7336)*j+256*(i+j)*(i+j);
  int first=-1,last=-1,count=0;
  Grid g;
  g.set(x+r,y);g.set(x+r,y+1);g.set(x+r+1,y+1);
  for(int t=0;t<horizon;++t){
   int b=g.bits[g.p];
   if(b!=history[t].b){
    if(first<0)first=t;
    last=t;count++;
   }
   if(t<a+1-r || t>=a+8-r){
    assert(g.p==history[t].p && g.d==history[t].d && b==history[t].b);
   }
   if(t>=a && t<a+8) assert(b==((r?"LLLRRRRL":"RLLLLRRR")[t-a]=='L'));
   g.move();
  }
  assert(first==a+1-r && last==first+6 && count==6);
  assert(g.p==base.p && g.d==base.d);
  for(int q:{index_of(x+1+r,y-1),index_of(x+2+r,y-1),index_of(x+2+r,y)})
   g.bits[q]^=1;
  assert(equal(begin(g.bits),end(g.bits),begin(base.bits)));
  latest=max(last+1,latest);
  changes+=count;
  if(last==cut-1)latest_witnesses++;
 }
 assert(latest==cut && latest_witnesses==1 && anchors.size()==2*(n+1)*(n+2));
 cout<<"Distinct boards: "<<anchors.size()<<"\nSteps each: "<<horizon
     <<"\nLast different turn at time "<<latest-1<<"\nCommon clock: "<<latest
     <<"\nDifferent turns vs. reference in total: "<<changes
     <<"\nAll paths, turn windows and residual differences passed.\n";
}
