// Compute the exact common diagonal width for all proper subsets of W.
// Recheck the highway independently of Lean. See Corridors.md.
#include <map>
#include <tuple>
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cstdio>
#include <cstdlib>
#include <array>
#include <algorithm>
#include <vector>
#include <cassert>
using namespace std;
static const int N=2048, O=N*N/2+N/2;
unsigned char b[N*N];
int seed[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{-4,8},{2,9},{-2,8}};
int D[]={N,1,-N,-1};
int x(int q){return q%N-N/2;}
int y(int q){return q/N-N/2;}
int main(){
 long long sum=0;int longest=0;
 int best=-1,bm=0,bt=0,bx=0,by=0;
 auto record=[&](int mask,int t,int X,int Y){
  int m=min(abs(X+Y),abs(X-Y));
  if(m>best){best=m;bm=mask;bt=t;bx=X;by=Y;}
 };
 map<tuple<int,int,int,int>,int> rays;
 for(int mask=0;mask<8191;mask++){
  vector<int> touched;
  for(int i=0;i<13;i++)if(mask>>i&1){
    int q=O+seed[i][0]+N*seed[i][1];touched.push_back(q);b[q]=1;
  }
  int p=O,h=0;int pp[8]={};bool done=false;
  for(int i=0;i<5000;i++){
    pp[i%8]=p;int old=h;
    int r[104];
    for(int j=0;j<104;j++){
      assert(abs(x(p))<N/2-8&&abs(y(p))<N/2-8);
      r[j]=p;touched.push_back(p);record(mask,104*i+j,x(p),y(p));
      h=(h+1+2*b[p])%4;b[p]^=1;p+=D[h];
    }
    int dx=x(p)-x(r[0]),dy=y(p)-y(r[0]);
    if(i<4||h!=old||abs(dx)!=2||abs(dy)!=2||p-pp[(i-3)%8]!=4*(dx+N*dy))continue;
    auto U=[&](int q){return (dx*x(q)+dy*y(q))/2;};
    int low=1000000;
    for(auto q:r)low=min(low,U(q));
    for(auto q:r)b[q]^=1;
    vector<int> A;
    for(auto q:touched)if(U(q)>=low&&b[q])A.push_back(q+dx+N*dy);
    for(auto q:r)b[q]^=1;
    vector<int> B;
    for(auto q:touched)if(U(q)>=low+4&&b[q])B.push_back(q);
    auto uniq=[](vector<int>& u){sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());};
    uniq(A);uniq(B);
    if(A!=B)continue;
    for(int j=0;j<104;j++){
      int X=x(r[j]),Y=y(r[j]),sx=dx/2,sy=dy/2;
      int u=U(r[j]),v=sx*X-sy*Y;
      int k=max(0,(abs(v)-u+3)/4);
      assert(u+4*k>=abs(v));
      record(mask,104*i+j+104*k,X+k*dx,Y+k*dy);
      auto key=make_tuple(sx,sy,v,(u%4+4)%4);
      if(!rays.count(key)||rays[key]>u)rays[key]=u;
    }
    sum+=104*i;longest=max(longest,104*i);
    done=true;break;
  }
  assert(done);for(auto q:touched)b[q]=0;
 }
 printf("checked 8191 prefixes %lld longest %d\n",sum,longest);
 printf("width %d mask %d time %d point (%d,%d)\n",best,bm,bt,bx,by);
 printf("rays %zu\n",rays.size());
 for(auto &z:rays){
  auto [sx,sy,v,r]=z.first;
  printf("%d %d %d %d %d\n",sx,sy,v,r,z.second);
 }
}
