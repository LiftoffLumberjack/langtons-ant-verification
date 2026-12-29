// A finite-computation check. Times denote numbers of completed moves; read t happens in transition t -> t+1.
// A is the modified ant, S the baseline ant. Compare A(first+ad) to S(first+sd).
#include <vector>
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <map>
using namespace std;
constexpr int W=4096,N=W*W,OR=(W/2)*W+W/2;
static int P(int x,int y){assert(abs(x)<W/2&&abs(y)<W/2);return OR+x+y*W;}
static int X(int p){return p%W-W/2;}
static int Y(int p){return p/W-W/2;}
constexpr int dx[]={W,1,-W,-1};
struct Pose{int p=OR,d=0; bool operator==(Pose s) const{return p==s.p&&d==s.d;}};
using Grid=vector<unsigned char>;
inline void step(Grid &g, Pose &s) {
 assert(0<=s.p&&s.p<N&&s.p%W>0&&s.p%W<W-1);
 s.d=(s.d+(g[s.p]?3:1))&3;
 g[s.p]^=1;
 s.p+=dx[s.d];
}
struct Case{
 int i,k,q,ad,sd,first=-1,before=-1; vector<int> dif;
 void verify(Grid &g,Pose s,int t) {
  assert(t>0&&s.p==q&&!g[q]); first=t;
  auto trace=[&](bool modified,int stop){
   Pose w=s;vector<int> toggles;
   if(modified){g[q]^=1;toggles.push_back(q);}
   Pose back;
   for(int j=0;j<stop;j++) {
    if(modified)assert(w.p!=P(-3,3)&&w.p!=P(-2,9));
    back=w;toggles.push_back(w.p);step(g,w);
   }
   for(int p:toggles){g[p]^=1;dif.push_back(p);}
   return pair<Pose,Pose>(w,back);
  };
  auto a=trace(true,ad), b=trace(false,sd);
  if(!(a.first==b.first)){fprintf(stderr,"FAIL index %d k%d t%d q=(%d,%d) ad%d sd%d\n",i,k,t,X(q),Y(q),ad,sd);abort();}
  before=(a.second==b.second);
  sort(dif.begin(),dif.end());vector<int> reduced;
  for(int p:dif) {if(!reduced.empty()&&reduced.back()==p) reduced.pop_back();else reduced.push_back(p);}
  dif.swap(reduced);
 }
};
Grid init(){
 Grid g(N);
 int start[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
 for(auto &z:start)g[P(z[0],z[1])]=1;
 return g;
}
int main(int argc,char**argv){
 int K=argc>=2?atoi(argv[1]):225, T=argc>=3?atoi(argv[2]):40000000;
 int rays[][6]={{-15,-9,-4,-4,159,143},{-9,6,-4,4,159,143},{0,-9,4,-4,159,143},{10,8,4,4,159,143},{-8,-15,0,-4,43,31},{10,-2,4,0,43,31},{-8,-14,0,-4,21,49},{9,-2,4,0,21,49}};
 int points[][4]={{-7,-9,348,360},{-4,10,0,32},{1,12,55,43},{3,1,881,881},{5,-4,669,653},{-5,2,18,10}};
 vector<Case> cases;
 for(int i=0;i<8;++i){
  auto &r=rays[i];for(int k=0;k<=K;++k)cases.push_back({i+1,k,P(r[0]+k*r[2],r[1]+k*r[3]),r[4],r[5]});
 }
 for(int i=0;i<6;++i){auto &p=points[i];cases.push_back({9+i,-1,P(p[0],p[1]),p[2],p[3]});}
 // Query only at first read. Trace both short continuations in place and undo each.
 vector<int> last(N,-1);
 for(int i=0;i<cases.size();++i){assert(last[cases[i].q]==-1);last[cases[i].q]=-2-i;}
 auto g=init();
 Pose s;
 int h1=P(-3,3),h2=P(-2,9);
 for(int t=0;t<T;t++){
  int &l=last[s.p];if(l<-1)cases[-2-l].verify(g,s,t);
  l=t;step(g,s);
 }
 assert(last[h1]==-1&&last[h2]==-1);
 printf("group,k,x,y,first_read,A_elapsed,S_elapsed,n_defects,prev_pose_agrees,latest_defect_read_on_S,confirmed_following_steps\n");
 for(auto &c:cases){
  assert(c.first>=0);
  int high=-1;
  for(int p:c.dif)high=max(high,last[p]);
  assert(high<c.first+c.sd);assert(c.first+c.sd<T);
  printf("%d,%d,%d,%d,%d,%d,%d,%zu,%d,%d,%d\n",c.i,c.k,X(c.q),Y(c.q),c.first,c.ad,c.sd,c.dif.size(),c.before,high,T-c.first-c.sd);
 }
 // The remaining singleton has no asserted fixed rejoin. Check its omissions directly.
 g=init();g[P(-5,-8)]=1;s={};int rad=0;
 for(int t=0;t<T;++t){assert(s.p!=h1&&s.p!=h2);rad=max(rad,max(abs(X(s.p)),abs(Y(s.p))));step(g,s);}
 fprintf(stderr,"Checked %zu matches in S through %d transitions, k=0..%d. (-5,-8) separately misses both points for %d transitions, radius %d.\n",cases.size(),T,K,T,rad);
}
