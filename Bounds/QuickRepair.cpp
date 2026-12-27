// An adaptation of the FirstThree.cpp verifier from the companion four-mark study.
// Fix the first 10 marks of the covering start, preserve the first 1,232 reads,
// and restrict the first extra mark's first read to the stated deadline.
// The second extra mark has no time or location restriction.
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <set>
#include <tuple>
using namespace std;
constexpr int W=2048, O=W*(W/2)+W/2, T=1000000, P=104;
struct Pos {
 int a;
 int x()const{return a%W-W/2;}
 int y()const{return a/W-W/2;}
 int val(int sx,int sy)const{return x()*sx+y()*sy;}
};
int cell(int x,int y){return O+x+y*W;}
int step[4]={W,1,-W,-1};
unsigned char b[W*W],seen[W*W];
Pos tr[T+1];
int seed[12];
long long trials=0, checked=0, infinite=0, totalSteps=0;
int longest=0;
struct Cert{int sx,sy,stop;}; // displacement (2*sx,2*sy) from stop-104 to stop
// At time t we know the board and the entire trace. Compare the
// two ends of the last block on all sites ahead of the lowest read.
// For the unperturbed board also compare the sets ever read.
bool cert(int t,int sx,int sy,int howmany,bool includeSeen) {
 int low=100000000,delta=2*(sx+W*sy);
 for(int i=t-P;i<t;i++)low=min(low,tr[i].val(sx,sy));
 // Any nonwhite (or seen) point at either end must be a seed or a read.
 // Because only 104 steps are undone, compare by toggling XOR records.
 vector<int> diff;
 vector<int> V;
 for(int i=-howmany;i<t;i++){
  Pos p=(i<0?Pos{seed[i+howmany]}:tr[i]);
  int u=p.val(sx,sy);
  if(u>=low) V.push_back(p.a);
 }
 sort(V.begin(),V.end());V.erase(unique(V.begin(),V.end()),V.end());
 for(int a:V)if(b[a] && Pos{a}.val(sx,sy)>=low+4)diff.push_back(a);
 for(int i=t-P;i<t;i++)b[tr[i].a]^=1;
 for(int a:V)if(b[a])diff.push_back(a+delta);
 for(int i=t-P;i<t;i++)b[tr[i].a]^=1;
 sort(diff.begin(),diff.end());
 if(diff.size()%2)return false;
 for(int i=0;i<(int)diff.size();i+=2)if(diff[i]!=diff[i+1])return false;
 if(includeSeen){
  set<int> old,fresh;
  for(int i=0;i<t;i++){
   int u=tr[i].val(sx,sy);
   if(u>=low+4)fresh.insert(tr[i].a);
   if(i<t-P&&u>=low)old.insert(tr[i].a+delta);
  }
  if(fresh!=old)return false;
 }
 return true;
}
// Exact alternative certificate for the perturbed walk. Future read
// sites lie on finitely many rays of step d. Tabulate the least u on
// each line with transverse coordinate v, separating the x mod 2 classes.
// For each such p check B_before[p] = B_after[p+d] algebraically.
bool raycheck(int t,int sx,int sy){
 int low[211][2],origin=tr[t-P].val(sx,-sy);
 static unsigned char toggled[W*W];
 for(auto&r:low)r[0]=r[1]=10000000;
 for(int i=t-P;i<t;i++){
  Pos p=tr[i];
  int &u=low[p.val(sx,-sy)-origin+105][p.a&1];
  u=min(u,p.val(sx,sy));
  toggled[p.a]^=1;
 }
 int d=2*(sx+W*sy);
 int hi=0,lo=W*W;
 for(int i=0;i<t;i++){hi=max(hi,tr[i].a);lo=min(lo,tr[i].a);}
 for(int z:seed){hi=max(hi,z);lo=min(lo,z);}
 bool ok=true;
 for(int i=t-P;i<t&&ok;i++){
  Pos p=tr[i];
  int &u=low[p.val(sx,-sy)-origin+105][p.a&1];
  if(u!=p.val(sx,sy))continue;
  u=10000000;
  // All real black squares are strictly inside the boundary.
  for(;p.a>=lo&&p.a<=hi;p.a+=d){
    int q=p.a+d;
    bool last=(q<0||q>=W*W||abs(Pos{q}.x()-p.x())!=2||b[q]>1);
    bool later=!last&&b[q]==1;
    if((b[p.a]^toggled[p.a])!=later){ok=false;break;}
    if(last)break;
  }
 }
 for(int i=t-P;i<t;i++)toggled[tr[i].a]^=1;
 return ok;
}
Cert trace(int start,int h,int howmany,bool wantSeen=false){
 int a=tr[start].a;
 int dirs[8]={};
 int blocks=0;
 dirs[0]=h;
 for(int t=start;t+P<=T;t+=P){
  for(int i=t;i<t+P;i++){
   unsigned c=b[a];
   if(c>1){fprintf(stderr,"boundary reached\n");exit(2);}
   b[a]^=1;
   h=(h+1+2*c)&3;
   a+=step[h];tr[i+1].a=a;
  }
  ++blocks;
  int s=t+P;
  dirs[blocks&7]=h;
  int dx=tr[s].x()-tr[t].x(),dy=tr[s].y()-tr[t].y();
  if(blocks<4||abs(dx)!=2||abs(dy)!=2||h!=dirs[(blocks-1)&7])continue;
  if(a-tr[s-4*P].a!=4*(dx+W*dy))continue;
  if(wantSeen?cert(s,dx/2,dy/2,howmany,true):raycheck(s,dx/2,dy/2)){
   totalSteps+=s-start;longest=max(longest,s);
   return {dx/2,dy/2,s};
  }
 }
 fprintf(stderr,"timeout");for(int i=0;i<howmany;i++)fprintf(stderr," (%d,%d)",Pos{seed[i]}.x(),Pos{seed[i]}.y());fprintf(stderr,"\n");exit(3);
}
// Crossings of cuts in the original direction. Sign and transverse
// coordinates determine both endpoints. The unit step also fixes
// the direction of the ant at arrival.
using Crossing=tuple<int,int,int>;
vector<Crossing> list(int k,int sx,int sy,int stop){
 vector<Crossing>v;
 for(int i=0;i<stop;i++){
   bool l=tr[i].val(sx,sy)<k, r=tr[i+1].val(sx,sy)<k;
   if(l!=r)v.emplace_back(l?1:-1,tr[i].val(sx,-sy),tr[i+1].val(sx,-sy));
 }
 return v;
}
// The pre-contact highway points southwest. Its coordinate is U = -x-y.
const int MID = 92;
int U(int i){return tr[i].val(-1,-1);}
long long lefts=0,rights=0,mids=0;
int sx2,sy2,k2;
int spare,returnfail;
bool pump(int sx,int sy,Cert c){
 int back=1;for(int i=0;i<11;i++)back=max(back,1+Pos{seed[i]}.val(sx,sy));
 int front=Pos{seed[11]}.val(sx,sy)-4;
 int delta=2*(c.sx+c.sy*W);
 {
  if(c.stop+50*P>T)return false;
  for(int i=c.stop+1;i<=c.stop+50*P;i++){
   tr[i].a=tr[i-P].a+delta;
   if(abs(tr[i-P].x())>W/2-4||abs(tr[i-P].y())>W/2-4)return false;
  }
  c.stop+=50*P;
 }
 int low=10000000,high=-10000000;
 for(int i=c.stop-P;i<c.stop;i++){
  int u=tr[i].val(sx,sy);low=min(low,u);high=max(high,u);
 }
 int d=c.sx*sx+c.sy*sy;
 for(int k=front-80; k>=back; k-=4){
  if(((d<=0&&high<k)||(d>=0&&low>=k+4))&& list(k,sx,sy,c.stop)==list(k+4,sx,sy,c.stop)){
    sx2=sx;sy2=sy;k2=k;spare=c.stop;return true;
  }
 }
 return false;
}

// Inserting a band normal to (-1,-1) at k duplicates 4 levels of U.
// A second, perpendicular band must leave all these crossings on its low side.
vector<Crossing> grouped[900];
void collect(Cert c){
 for(auto &x:grouped)x.clear();
 for(int i=0;i<c.stop;i++){
   int u=U(i),v=U(i+1),z=max(u,v);
   if(17<=z&&z<900)grouped[z].emplace_back(v-u,tr[i].val(-1,1),tr[i+1].val(-1,1));
 }
}
bool cut(int k,Cert c,bool far){
 int speed=-c.sx-c.sy;
 for(int i=c.stop-P;i<c.stop;i++){
  if(speed>0&&U(i)<k+4)return false;
  if(speed<0&&U(i)>=k)return false;
  if(!speed&&(U(i)<k)!=(U(c.stop-P)<k))return false;
  if(!speed&&U(i)>=k&&U(i)<k+4)return false;
 }
 if(far && sx2==sy2){
   if(sx2==-1&&k+4>k2)return false;
   if(sx2==1&& -k2>=k)return false;
 }
 if(!far)return k>=17&&k+4<900&&grouped[k]==grouped[k+4];
 vector<Crossing> a,b;int e1=0,e2=0;
 for(int i=0;i<c.stop;i++){
  int u=U(i),v=U(i+1);
  if(far&&sx2!=sy2){
    int z1=tr[i].val(sx2,sy2),z2=tr[i+1].val(sx2,sy2);
    e1+=max(z1,z2)==k2;
    e2+=max(z1,z2)==k2+4;
  }
  int z=max(u,v);if(z!=k&&z!=k+4)continue;
  if(far&&sx2!=sy2){
    int z1=tr[i].val(sx2,sy2),z2=tr[i+1].val(sx2,sy2);
    if(max(z1,z2)>=k2&&min(z1,z2)<k2+4)return false;
    (z==k?a:b).emplace_back(10,e1,e2);
  }
  (z==k?a:b).emplace_back(v-u,tr[i].val(-1,1),tr[i+1].val(-1,1));
 }
 return a==b;
}
int main(){
 for(int i=0;i<W;i++)b[i]=b[W*(W-1)+i]=b[i*W]=b[i*W+W-1]=2;
 int u,far,sx,sy,a1,a2,b1,b2,n=0,ntr=0,depth=0;
 while(scanf("%d%d%d%d%d%d%d%d",&u,&far,&sx,&sy,&a1,&a2,&b1,&b2)==8){
  
  if(u!=-b1-b2||(far&&(u<MID||sx==sy))){fprintf(stderr,"bad group %d\n",u);return 2;}
  int marks[10][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1}};
  for(int i=0;i<10;i++)seed[i]=cell(marks[i][0],marks[i][1]);
  n++;if(n%25==0)fprintf(stderr,"board %d trials=%d max=%d\n",n,ntr,depth);
  bool wantL=u<MID,wantR=u>=MID-4;
  set<pair<int,int>> seen;
  vector<pair<int,int>> todo={{0,0}};
  while(!todo.empty()){
    auto [i,j]=todo.back();todo.pop_back();
    if(!seen.insert({i,j}).second)continue;
    if(i+j>120)return 8;
    seed[10]=cell(a1-2*i-2*j,a2-2*i-2*j);seed[11]=cell(b1-2*j,b2-2*j);
    for(int r=0;r<12;r++)b[seed[r]]=1;
    tr[0].a=O;
    Cert c=trace(0,0,12,false);
    for(int r=c.stop-1;r>=0;r--)b[tr[r].a]^=1;
    for(int r=0;r<12;r++)b[seed[r]]=0;
    ntr++;depth=max(depth,i+j);
    if(far){
      if(!pump(sx,sy,c))return 5;
      c.stop=spare;
    }
    int ua=Pos{seed[10]}.val(-1,-1),ub=Pos{seed[11]}.val(-1,-1);
    while((c.sx+c.sy>0&&U(c.stop-P)>-10)||(c.sx+c.sy<0&&U(c.stop-P)<ua+8)){
      int delta=2*(c.sx+c.sy*W);
      if(c.stop+P>T)return 6;
      for(int t=c.stop+1;t<=c.stop+P;t++){
       if(abs(tr[t-P].x())>W/2-4||abs(tr[t-P].y())>W/2-4)return 7;
       tr[t].a=tr[t-P].a+delta;
      }
      c.stop+=P;
    }
    if(!far)collect(c);
    bool L=!wantL,R=!wantR;
    if(!L)for(int k=max(17,ub+1);k<=ua-4;k+=4)if(cut(k,c,far)){L=true;break;}
    if(!R)for(int k=min(ua,ub)-4;k>=17;k-=4)if(cut(k,c,far)){R=true;break;}
    if(!L)todo.emplace_back(i+1,j);
    if(!R)todo.emplace_back(i,j+1);
  }
 }
 printf("PASS listed=%d additional tests=%d max depth=%d\n",n,ntr,depth);
}
