// Compile with c++ -O3 -std=c++17 Jump.cpp -o Jump
// Two-parameter growth proof for Langton's ant. Run with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
const int Z=2048,W=2*Z,O=Z*(W+1),D[]={W,1,-W,-1},T=4000000;
int X(int p){return p%W-Z;}int Y(int p){return p/W-Z;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int I(int x,int y){return O+x+y*W;}
int sign(int x){return (x>0)-(x<0);}
struct Board{
 unsigned char b[W*W]{};
 vector<int> points;
 int p=O,h=0;
 void clear(){for(int z:points)b[z]=0;points.clear();}
 void flip(int z){if(!b[z])points.push_back(z);b[z]^=1;}
 void step(){assert(R(p)<Z-10);h=(h+1+2*b[p])&3;flip(p);p+=D[h];}
 void run(int t){for(int i=0;i<t;i++)step();}
 vector<int> get(){
    vector<int> result;
    for(int z:points)if(b[z]){result.push_back(z);b[z]=0;}
    points=result;for(int z:result)b[z]=1;
    return result;
 }
} ant;
int a[]={2,1,7,6,2,3,3,3,7,8,2,4},u[]={1,1,2,2,1,1,1,1,2,2,1,1},l[]={108,181,69,181,44,181,44,69,181,69,108,69};
int marks[11][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
map<int,vector<int>> lap;
void setup(int M){
 for(auto &z:marks)ant.flip(I(z[0],z[1]));
 ant.run(6076);
 for(int n=0;n<=M;n++){
  assert(ant.p==I(14+4*n,-14-4*n)&&ant.h==0);
  lap[n]=ant.get();ant.run(2840+512*n);
 }
 ant.clear();
}
int n0,c0,r[2],dc[2],row,m,cut[2],w[2],B;
void sample(int i,int j){
 int n=n0+r[0]*i+r[1]*j,c=c0+dc[0]*i+dc[1]*j;
 assert(lap.count(n)&&0<=c&&c<=a[row]+u[row]*n);
 ant.clear();ant.p=I(14+4*n,-14-4*n);ant.h=0;
 for(int z:lap[n])ant.flip(z);
 for(int h=0;h<row;h++)ant.run(32*(a[h]+n*u[h])+l[h]);
 ant.run(32*c+m);ant.flip(ant.p);
}
struct Tag{
 int base[2],axis,id,level;
 bool operator==(Tag y)const{return base[0]==y.base[0]&&base[1]==y.base[1]&&axis==y.axis&&id==y.id&&level==y.level;}
};
Tag tag(int p){
 int x=X(p),y=Y(p),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 bool below=(sy==-1&&y>x+B);
 if(abs(x-y)<=B)y=x;
 Tag t={{0,0},0,-1,0};
 for(int i=0;i<2;i++)if(w[i]){
  int k=cut[i],z=k+w[i];
  int yy=y;
  if(below){
    int delta=4*(n0-c0);
    if(i==0)yy=y>delta+x+B?y-delta:x;
    if(i==1)yy=y+cut[1]-cut[0];
  }
  t.base[i]=(x>=z?sx:0)+(yy>=z?W*sy:0);
  int e=(k<=x&&x<z?sx:0)+(k<=yy&&yy<z?W*sy:0);
  if(e){if(t.id>=0){t.id=2;return t;}t.id=i;t.axis=e;
    t.level=k;
    if(below&&e==-W)t.level+=(i?cut[0]-cut[1]:4*(n0-c0));}
 }
 return t;
}
int Xd(int d){return X(O+d);}int Yd(int d){return Y(O+d);}
vector<int> seed;
int q0,h0;
bool prior(){
 // The true and proposed initial states satisfy scalar recurrences
 // of order at most ten in each independent growth parameter.
 auto start=tag(q0); if(start.id!=-1)return false;
 vector<Tag> tg;
 for(int z:seed){assert(R(z)+9*(w[0]+w[1])<Z-8);auto t=tag(z);if(t.id==2)return false;tg.push_back(t);}
 for(int i=0;i<=(w[0]?9:0);i++)for(int j=0;j<=(w[1]?9:0);j++){
  if(!i&&!j)continue;
  sample(i,j);
  if(q0+start.base[0]*w[0]*i+start.base[1]*w[1]*j!=ant.p||ant.h!=h0)return false;
  for(int k=0;k<(int)seed.size();k++){
    auto t=tg[k];int z=seed[k]+t.base[0]*w[0]*i+t.base[1]*w[1]*j;
    int n=t.id<0?0:(t.id?j:i);
    for(int h=0;h<=n;h++){
      int v=z+(t.id<0?0:t.axis*h*w[t.id]);
      if(!ant.b[v])return false;
      ant.b[v]=0;
    }
  }
  for(int v:ant.points)if(ant.b[v])return false;
 }
 return true;
}
int path[T+1],hs[T+1],stop,side,drift;
bool travel(){
 sample(0,0);seed=ant.get();q0=ant.p;h0=ant.h;
 int maxX=0,minX=0,maxY=0,minY=0;
 for(int z:seed){
  maxX=max(maxX,X(z));minX=min(minX,X(z));
  maxY=max(maxY,Y(z));minY=min(minY,Y(z));
 }
 for(int t=0;t<T-5201;t++){
  int p=path[t]=ant.p;hs[t]=ant.h;
  if(R(p)>=Z-150)return false;
  if(t>=416&&t%64==0&&ant.h==hs[t-104]){
   int d=p-path[t-104];
   int dx=Xd(d),dy=Yd(d);
   if(abs(dx)==2&&abs(dy)==2&&p-path[t-416]==4*d){
    for(int s:{dx/2,W*(dy/2)}){
     auto U=[s](int z){return X(z)*Xd(s)+Y(z)*Yd(s);};
     int peak=s==1?maxX:s==-1?-minX:s==W?maxY:-minY;
     int low=Z;
     for(int i=t-104;i<t;i++)low=min(low,U(path[i]));
     if(low<=peak)continue;
     for(int i=0;i<t-104;i++)peak=max(peak,U(path[i]));
     if(low<=peak-10)continue;
     bool ok=true;
     for(int i=t-104;i<t;i++)ant.b[path[i]]^=2;
     for(int i=t-104;i<t&&ok;i++){
      for(int z=path[i];R(z)<Z-6;z+=d)if((ant.b[z]^(ant.b[z]>>1)^ant.b[z+d])&1){ok=false;break;}
     }
     for(int i=t-104;i<t;i++)ant.b[path[i]]^=2;
     if(ok){
       for(int k=0;k<50*104;k++){ant.step();path[t+k+1]=ant.p;hs[t+k+1]=ant.h;}
       stop=t+50*104;side=s;drift=d;return true;}
    }
   }
  }
  ant.step();
  if(ant.points.size()>500000)ant.get();
 }
 return false;
}
using Edge=array<int,3>;


// Find a complete triangular scan, including the final jump from x=12 to x=8.
int beginScan, endScan;
bool scan(){
 int X=4*n0+12;
 int p=I(X,1),length=(n0+1)*(24*n0+132);
 for(int t=0;t+length<=stop-105;t++){
  if(path[t]!=p||hs[t]!=3||path[t+length]!=I(8,1)||hs[t+length]!=3)continue;
  int h=t;
  auto cat=[&](string s,int repeats=1){
    for(int i=0;i<repeats;i++)for(char c:s){
       int d=D[string("NESW").find(c)];
       if(path[h]+d!=path[h+1])return false;
       h++;
    }
    return true;
  };
  bool ok=true;
  for(int x=X;x>=12&&ok;x-=4){
    int k=x/2-4;
    ok=cat("NWNE",k)&&cat("NWNENWNWSWSESWNENWNESWSESENWSWSESWNENWNES")
       &&cat("WSESENWSWSWNESESWNEN",k)&&cat("WSESENENESWNWNESWSENWNWNESWSWNESENWSWSWSENW");
  }
  if(ok){assert(h==t+length);beginScan=t;endScan=h;return true;}
 }
 return false;
}
int scanPump(){
 int t=stop;
 Tag first=tag(q0),last=tag(path[t]);
 if(first.id!=-1||last.id!=-1)return 1;
 auto U=[](int z){return X(z)*Xd(side)+Y(z)*Yd(side);};
 for(int i=0;i<2;i++)if(w[i]&&U(O+last.base[i])!=1)return 2;
 int low=Z;for(int k=t-104;k<t;k++)low=min(low,U(path[k]));
 for(int z:seed)if(U(z)>=low||tag(z).id==2)return 3;
 if(beginScan>=0){
   if(low<=4*n0+13||B<10||cut[0]<B+16||cut[1]+w[1]+B>=4*n0)return 13;
   if(cut[0]+w[0]+B>=cut[1]||cut[0]%4||cut[1]%4)return 14;
 }
 Tag prev=first,active={{0,0},0,-1,0};
 vector<Edge> L,H;
 for(int k=1;k<=t;k++){
  if(k-1==beginScan){
    if(L!=H)return 15;
    L.clear();H.clear();active={{0,0},0,-1,0};
    k=endScan;prev=tag(path[k]);continue;
  }
  int p=path[k-1],q=path[k];Tag a=prev,b=tag(q);prev=b;
  if(b.id==2)return 4;
  if(U(q)>=low&&!(b==last))return 5;
  if(k>=t-104&&!(b==last))return 6;
  if(a==b)continue;
  if((a.id<0)==(b.id<0))return 7;
  Tag band=a.id>=0?a:b,f=a.id<0?a:b;
  int i=band.id,axis=band.axis;
  if(f.base[1-i]!=band.base[1-i])return 8;
  bool far=(f.base[i]==band.base[i]+axis);
  if(!far&&f.base[i]!=band.base[i])return 9;
  int s=band.level+(far?w[i]:0);
  auto Zed=[&](int z){return Xd(axis)?X(z)*Xd(axis):Y(z)*Yd(axis);};
  if(min(Zed(p),Zed(q))!=s-1||max(Zed(p),Zed(q))!=s)return 10;
  if(!(band==active)){
   if(L!=H)return 11;
   L.clear();H.clear();active=band;
  }
  (far?H:L).push_back({X(p)-s*Xd(axis),Y(p)-s*Yd(axis),q-p});
 }
 return L==H?0:12;
}
int main(){
 constexpr int L=118,H=118;
 setup(L+H+8+9*(4+6));
 row=11;m=10;
 int passed=0;
 puts("lo hi scan_start scan_end stop dx dy cut0 cut1 B");
 for(int lo=L;lo<L+4;lo++)for(int hi=H;hi<H+6;hi++){
   if(lo%2==0&&hi%2)continue;
   n0=lo+hi;c0=lo;
   r[0]=4;r[1]=6;dc[0]=4;dc[1]=0;w[0]=16;w[1]=24;
   beginScan=endScan=-1;
   assert(travel());
   if(hi%2==0)assert(scan());
   cut[0]=2*(lo&~1);cut[1]=4*lo+2*(hi&~1);B=64;
   assert(cut[0]>B+15&&B>=max(w[0],w[1]));
   assert(cut[0]+w[0]+B<cut[1]&&cut[1]+w[1]+B<4*n0);
   assert(scanPump()==0);
   assert(prior());
   passed++;
   printf("%d %d %d %d %d %d %d %d %d %d\n",lo,hi,beginScan,endScan,stop,Xd(drift),Yd(drift),cut[0],cut[1],B);
   fflush(stdout);
 }
 assert(passed==18);
 puts("18 residue pairs passed");
}
