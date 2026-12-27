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
 // Every one of the 12 marks has now been read, so these bounds cover both boards.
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
bool extraCuts(int sx,int sy,Cert c,bool far){
 if(far){if(!pump(sx,sy,c))return false;c.stop=spare;}
 else if(c.sx+c.sy!=0){
   int delta=2*(c.sx+c.sy*W);
   if(c.stop+50*P>T)return false;
   for(int i=c.stop+1;i<=c.stop+50*P;i++){
    if(abs(tr[i-P].x())>W/2-4||abs(tr[i-P].y())>W/2-4)return false;
    tr[i].a=tr[i-P].a+delta;
   }
   c.stop+=50*P;
 }
 while((c.sx+c.sy>0&&U(c.stop-P)>-10)||(c.sx+c.sy<0&&U(c.stop-P)<200)){
   int delta=2*(c.sx+c.sy*W);
   if(c.stop+P>T)return false;
   for(int i=c.stop+1;i<=c.stop+P;i++){
    if(abs(tr[i-P].x())>W/2-4||abs(tr[i-P].y())>W/2-4)return false;
    tr[i].a=tr[i-P].a+delta;
   }
   c.stop+=P;
 }
 int u=Pos{seed[11]}.val(-1,-1),a=Pos{seed[10]}.val(-1,-1);
 if(far&&((sx==sy&&sx==-1&&u<MID)||(sx==sy&&sx==1&&u>=MID-4)))return false;
 if(u<MID){
   ++lefts;bool found=false;
   for(int k=MID+8;k<=a-4;k++)if(cut(k,c,far)){found=true;break;}
   if(!found){fprintf(stderr,"cut failure U=%d phase=%d ",u,far);return false;}
 }
 if(u>=MID-4){
   ++rights;bool found=false;
   for(int k=MID-8;k>=17;k--)if(cut(k,c,far)){found=true;break;}
   if(!found){fprintf(stderr,"cut failure U=%d phase=%d ",u,far);return false;}
 }
 if(u>=MID-4&&u<MID)mids++;
 return true;
}

void test(int extra,int first){
 ++trials;
 for(int i=0;i<11;i++)b[seed[i]]=1;
 tr[0].a=O;
 Cert c=trace(0,0,11,true);
 int sx=c.sx,sy=c.sy,delta=2*(sx+W*sy);
 int maxu=0;
 for(int i=0;i<c.stop;i++)maxu=max(maxu,tr[i].val(sx,sy));
 for(int i=0;i<11;i++)maxu=max(maxu,Pos{seed[i]}.val(sx,sy));
 int head=c.stop+extra*P;
 while(head<=first)head+=P;
 int end=head+P;
 if(end>T){fprintf(stderr,"long prefix\n");exit(4);}
 // extend by translated blocks already proven, never access a border
 for(int i=c.stop+1;i<=end;i++){
  tr[i].a=tr[i-P].a+delta;
  if(abs(tr[i].x())>=W/2-2 || abs(tr[i].y())>=W/2-2){fprintf(stderr,"outside\n");exit(4);}
 }
 if(!cut(MID-4,{sx,sy,end},false)||list(MID-4,-1,-1,first)!=list(MID,-1,-1,first)){fprintf(stderr,"first cut failure at %d\n",first);exit(9);}
 vector<Pos> initial(tr,tr+end+1);
 for(int i=c.stop-1;i>=0;i--)b[tr[i].a]^=1;
 int h=0,n=0;
 for(int i=0;i<end;i++){
  int p=initial[i].a;
  if(!seen[p]&&!b[p]&&i>first&&i>=head){
   seed[11]=p;
   b[p]=1;
   Cert out=trace(i,h,12);
   checked++;
   {
    if(i>=head){infinite++;n++;}
    if(!extraCuts(sx,sy,out,i>=head)){
     fprintf(stderr,"failed pump t=%d sx=%d sy=%d used=%d limit=%d",i,sx,sy,out.stop,maxu);
     for(int j=0;j<12;j++)fprintf(stderr," (%d,%d)",Pos{seed[j]}.x(),Pos{seed[j]}.y());fprintf(stderr,"\n");returnfail++;
    }
   }
   for(int j=out.stop-1;j>=i;j--)b[tr[j].a]^=1;
   b[p]=0;
  }
  seen[p]=1;
  tr[i].a=p;
  h=(h+1+2*b[p])&3;
  b[p]^=1;
  tr[i+1]=initial[i+1];
  if(p+step[h]!=tr[i+1].a){fprintf(stderr,"restore error\n");exit(6);}
 }
 if(initial[first].a!=seed[10]){fprintf(stderr,"contact mismatch\n");exit(8);}
 if(n!=22){fprintf(stderr,"unexpected #phases %d\n",n);exit(6);}
 for(int i=end-1;i>=0;i--){b[tr[i].a]^=1;seen[tr[i].a]=0;}
 for(int i=0;i<11;i++)b[seed[i]]=0;
}

int main(int argc,char**argv){
 int limit=12103;
 int extra=argc>1?atoi(argv[1]):36;
 if(limit<1232||limit>20000||extra<30||extra>100)return 10;
 for(int i=0;i<W;i++)b[i]=b[W*(W-1)+i]=b[i*W]=b[i*W+W-1]=2;
 int m[10][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1}};
 for(int i=0;i<10;i++)b[seed[i]=cell(m[i][0],m[i][1])]=1;
 tr[0].a=O;
 Cert c=trace(0,0,10,true);
 if(c.sx!=-1||c.sy!=-1||c.stop>=12000)return 12;
 for(int i=c.stop-1;i>=0;i--)b[tr[i].a]^=1;
 for(int i=0;i<10;i++)b[seed[i]]=0;
 set<int> known,black(seed,seed+10);
 int p=O,h=0;
 for(int t=0;t<=limit;t++){
   if(abs(Pos{p}.x())>=W/2-2||abs(Pos{p}.y())>=W/2-2)return 7;
   if(t>=12000&&!known.count(p)){
      seed[10]=p;
      printf("contact=%d\n",t);fflush(stdout);
      test(extra,t);
   }
   known.insert(p);
   if(black.erase(p))h=(h+3)&3;
   else{black.insert(p);h=(h+1)&3;}
   p+=step[h];
   if(t%500==0&&t>=1232){printf("t=%d first=%lld second=%lld families=%lld longest=%d steps=%lld\n",t,trials,checked,infinite,longest,totalSteps);fflush(stdout);}
 }
 if(trials!=22)return 13;
 printf("left=%lld right=%lld middle=%lld\n",lefts,rights,mids);
 printf("deferred=%d\n",returnfail);printf("AUDIT t=%d first=%lld second=%lld families=%lld longest=%d steps=%lld\n",limit,trials,checked,infinite,longest,totalSteps);
}
