// Optional finite cross-check of the independent-detour formulas.
// Build with c++ -std=c++17 -O3 check.cpp -o check
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this test.
#endif
using namespace std;
constexpr int R = 280, W = 2*R+1, H = 400000;
const int delta[] = {W,1,-W,-1};
const pair<int,int> seed[] = {
  {-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},
  {-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
int cell(int x,int y) {
  assert(abs(x)<R && abs(y)<R);
  return (y+R)*W+x+R;
}
struct Frame { int p,d,b; };
struct Grid {
  vector<unsigned char> ink = vector<unsigned char>(W*W);
  int p=cell(0,0), d=0;
  void add(int x,int y) {
    int q=cell(x,y);
    assert(!ink[q]);
    ink[q]=1;
  }
  Grid() { for(auto [x,y]:seed) add(x,y); }
  Frame now() const { return {p,d,ink[p]}; }
  void move() {
    d=(d+5-2*ink[p])%4;
    ink[p]^=1;
    p+=delta[d];
    assert(p>=W && p<W*(W-1) && p%W!=0 && p%W!=W-1);
  }
};
struct Slot { int x,y,s; };
vector<Slot> layout(int k) {
  int n=0;
  while((n+1)*(n+2)<2*k) ++n;
  vector<Slot> v;
  for(int m=n;m>=0;--m) for(int i=0;i<=m;++i) {
    if(int(v.size())==k) return v;
    v.push_back({24+4*i,52+4*m,51517+7336*m-32*i+256*m*m});
  }
  return v;
}
int main() {
  Grid base;
  vector<Frame> ref;
  for(int t=0;t<H;t++){ref.push_back(base.now());base.move();}
  const string words[]={"RLLLLRRR","LLLRRRRL"};
  uint32_t random=42;
  int boards=0;
  for(auto [k,target]:vector<pair<int,int>>{{0,0},{1,51525},{10,75837},
                                             {50,138285},{100,190157},{300,355677}}) {
    auto slots=layout(k);
    assert(int(slots.size())==k);
    int end=0, pairs=0, samples=k<=10?(1<<k):32;
    vector<int> last(samples,-1);
    vector<vector<int>> choices;
    vector<vector<unsigned char>> turns;
    for(int m=0;m<samples;m++) {
      Grid g;
      vector<int> v, scars;
      vector<signed char> want(H,-1);
      vector<unsigned char> observed(H);
      int predicted=0, actual=0, changes=0;
      for(int j=0;j<k;j++) {
        random=1664525u*random+1013904223u;
        int r=k<=10?((m>>j)&1):(m<2?m:int(random>>31));
        v.push_back(r);
        auto [x,y,s]=slots[j];
        x+=r;
        g.add(x,y);g.add(x,y+1);g.add(x+1,y+1);
        for(int q:{cell(x+1,y-1),cell(x+2,y-1),cell(x+2,y)})scars.push_back(q);
        assert(s+8 < H);
        for(int u=0;u<8;u++){
          assert(want[s+u]==-1);
          want[s+u]=(words[r][u]=='L');
        }
        predicted=max(predicted,s+8-r);
      }
      assert(count(g.ink.begin(),g.ink.end(),1)==13+3*k);
      for(int t=0;t<H;t++) {
        auto [p,d,b]=g.now();
        observed[t]=b;
        if(b!=ref[t].b){actual=t+1;changes++;}
        if(want[t]>=0)assert(b==want[t]);
        if(want[t]<0 || t>=predicted) {
          assert(p==ref[t].p && d==ref[t].d && b==ref[t].b);
        }
        g.move();
      }
      assert(g.p==base.p && g.d==base.d && changes==6*k && predicted==actual);
      for(int j=0;j<k;j++)assert(int(observed[slots[j].s+7])==v[j]);
      sort(scars.begin(),scars.end());
      assert(adjacent_find(scars.begin(),scars.end())==scars.end());
      for(int q:scars)g.ink[q]^=1;
      assert(g.ink==base.ink);
      // For each new board, compare its entire recorded turn suffix with
      // the preceding board, then recover the pair cutoff from the choices.
      if(m>0) {
        int expect=0;
        for(int j=0;j<k;j++) if(v[j]!=choices.back()[j])expect=max(expect,slots[j].s+8);
        int cut=H;
        while(cut>0 && observed[cut-1]==turns.back()[cut-1])--cut;
        assert(cut==expect);
        pairs++;
      }
      choices.assign(1,v);
      turns.assign(1,observed);
      last[m]=int(observed[target?target-1:0]);
      end=max(end,actual);
      boards++;
    }
    if(k)assert(*min_element(last.begin(),last.end())!=*max_element(last.begin(),last.end()));
    assert(end==target);
    cout<<"k="<<k<<" initial="<<13+3*k<<" boards="<<samples
        <<" adjacent pairs="<<pairs<<" cutoff="<<end<<endl;
  }
  cout<<"PASS. "<<boards<<" boards and the reference, "<<H<<" moves each."<<endl;
}
