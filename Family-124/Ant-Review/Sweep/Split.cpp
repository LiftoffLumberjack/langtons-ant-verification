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
const int Z=2560,W=2*Z,O=Z*(W+1),D[]={W,1,-W,-1},T=4000000;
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

bool mirror;int mode,pieces[2];
int lo,hi;
int Ldir(int x){return mirror?Y(O+x):X(O+x);}
int Hdir(int x){return mirror?X(O+x):Y(O+x);}
int kx[2],ky[2];

Tag tag(int p){
 int x=Ldir(p-O),y=Hdir(p-O),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 bool diag=abs(x-y)<=B;
 bool cross=(mode==1||mode==3)&&abs(x-y-4*hi)<=B;
 bool opp=(mode==2&&abs(x+y-4*(n0+lo))<=B)||(mode==3&&abs(x+y-4*hi)<=B);
 bool outer=(mode==3&&x>4*hi+2*lo-100&&x>y+B);
 if(sx>=0)opp=cross=outer=false;
 Tag t={{0,0},0,-1,0};
 int ex=mirror?W*sx:sx, ey=mirror?sy:W*sy;
 for(int i=0;i<2;i++){
  auto add=[&](int d,int h,int off){
    if(!d)return;
    if(t.id>=0){t.id=2;return;}
    t.id=i;t.axis=d;t.level=h;
  };
  for(int r=0;r<pieces[i];r++){
   int k=kx[i]+2*r*hi,ky0=ky[i]+2*r*hi;
   if(outer)ky0=i?4*lo+hi+2*r*hi:2*lo;
   int vx=x-k,vy=(diag?vx:(cross?(i?-999:vx):y-ky0));
   if(opp&&i==1){
    t.base[i]+=(vx>=w[i]?ex:ey);
    if(0<=vx&&vx<w[i])add(ex-ey,k,0);
   }else{
    t.base[i]+=(vx>=w[i]?ex:0)+(vy>=w[i]?ey:0);
    int dx=(0<=vx&&vx<w[i]?ex:0),dy=(0<=vy&&vy<w[i]?ey:0);
    if(dx&&dy&&!diag&&!cross)return {{0,0},0,2,0};
    add(dx+dy,dx?k:ky0,0);
   }
  }
 }
 return t;
}
int Xd(int d){return X(O+d);}int Yd(int d){return Y(O+d);}
vector<int> seed;
int q0,h0;
bool prior(){
 // The true and proposed initial states satisfy scalar recurrences
 // of orders at most 10 and 26 in the two parameters respectively.
 auto start=tag(q0); if(start.id!=-1)return false;
 vector<Tag> tg;
 for(int z:seed){assert(R(z)+9*w[0]+(pieces[1]==2?25:9)*pieces[1]*w[1]<Z-8);auto t=tag(z);if(t.id==2)return false;tg.push_back(t);}
 for(int i=0;i<=(w[0]?9:0);i++)for(int j=0;j<=(pieces[1]==2?25:9);j++){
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
// Find a truncated triangular scan, ending at x=16.
int beginScan, endScan;
bool scan(){
 int J=n0-n0%2;int X=4*J+12;
 int p=I(X,1),length=(J+1)*(24*J+132)-312;
 for(int t=0;t+length<=stop-105;t++){
  if(path[t]!=p||hs[t]!=3||path[t+length]!=I(16,1)||hs[t+length]!=3)continue;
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
  for(int x=X;x>=20&&ok;x-=4){
    int k=x/2-4;
    ok=cat("NWNE",k)&&cat("NWNENWNWSWSESWNENWNESWSESENWSWSESWNENWNES")
       &&cat("WSESENWSWSWNESESWNEN",k)&&cat("WSESENENESWNWNESWSENWNWNESWSWNESENWSWSWSENW");
  }
  if(ok){assert(h==t+length);beginScan=t;endScan=h;return true;}
 }
 return false;
}
int pump(){
 int t=stop;
 Tag first=tag(q0),last=tag(path[t]);
 assert(B>=max(w[0],w[1]));
 if(first.id!=-1||last.id!=-1)return 1;
 auto U=[](int z){return X(z)*Xd(side)+Y(z)*Yd(side);};
 for(int i=0;i<2;i++)if(w[i]&&U(O+last.base[i])!=pieces[i])return 2;
 int low=Z;for(int k=t-104;k<t;k++)low=min(low,U(path[k]));
 for(int z:seed)if(U(z)>=low||tag(z).id==2)return 3;
 Tag prev=first,active={{0,0},0,-1,0};
 vector<Edge> L,H;
 for(int k=1;k<=t;k++){

  if(k-1==beginScan){
    assert(low>4*n0+9);
    Tag firstPose=tag(path[beginScan]),lastPose=tag(path[endScan]);
    assert(firstPose.id<0&&lastPose.id<0);
    assert(firstPose.base[0]==1&&firstPose.base[1]==2);
    assert(lastPose.base[0]==0&&lastPose.base[1]==0);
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
  auto Zed=[&](int z){return Ldir(axis)?Ldir(z-O)*Ldir(axis):Hdir(z-O)*Hdir(axis);};
  if(min(Zed(p),Zed(q))!=s-1||max(Zed(p),Zed(q))!=s)return 10;
  if(!(band==active)){
   if(L!=H)return 11;
   L.clear();H.clear();active=band;
  }
  (far?H:L).push_back({X(p)-s*Xd(axis),Y(p)-s*Yd(axis),q-p});
 }
 return L==H?0:12;
}


// Injective embedding of the footprint in the thicker board.
bool separate(){
 vector<pair<int,int>> pts;
 auto add=[&](int z){pts.emplace_back(Ldir(z-O),Hdir(z-O));};
 for(int p:seed)add(p);
 for(int t=0;t<=stop;t++)if(t<=beginScan||t>=endScan)add(path[t]);
 sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());
 int prev=Z+5;Tag last{};
 for(auto [x,y]:pts){
  Tag g=tag(mirror?I(y,x):I(x,y));
  if(g.id==2)return false;
  if(x==prev&&!(g==last)){
   for(int k=0;k<2;k++)for(int edge=0;edge<=1;edge++){
     auto score=[&](Tag a,bool high){
       int q=Hdir(a.base[k]);
       if(a.id==k){
         if(Ldir(a.axis))q+=edge*Hdir(a.axis);
         else if((Hdir(a.axis)>0)==high)q+=Hdir(a.axis);
       }
       return q;
     };
     if(score(last,true)>score(g,false))return false;
   }
  }
  prev=x;last=g;
 }
 return true;
}
void config(int j,int s,int off,int l0,int h0,int per,int selector,int k0,int k1,int width){
  mode=selector;lo=l0;hi=h0;row=j;m=off;
  int f=(u[j]==2||s<0);
  n0=lo+hi;c0=f*n0+s*lo;
  mirror=(mode==1||mode==3)&&(j==2||j==4||j==5||(j>=8&&j!=9));
  r[0]=r[1]=per;pieces[0]=1;pieces[1]=mode>=2?2:1;
  assert(per%pieces[1]==0);
  w[0]=4*per;w[1]=4*per/pieces[1];
  dc[0]=(f+s)*per;dc[1]=f*per;
  B=width;
  if(mode==3){
   kx[1]=ky[1]=hi+k0;kx[0]=ky[0]=4*hi+2*lo+k1;
   assert(kx[1]>w[1]&&kx[1]+w[1]+2*hi<kx[0]&&4*hi>2*B);
  }else if(mode==1){
    kx[1]=2*hi+k0;kx[0]=4*hi+2*lo+k0;
    ky[0]=2*lo+k0;ky[1]=4*lo+2*hi+k0;
    assert(kx[1]>B&&ky[0]>B&&kx[1]+w[1]<kx[0]&&ky[0]+w[0]<ky[1]&&4*hi>2*B);
  }else{
    kx[0]=ky[0]=k0;kx[1]=ky[1]=k1;
    assert(k0>B&&k0+w[0]<k1&&2*hi>w[1]);
    if(mode==2)assert(hi>B/2+5&&k1>4*lo&&k1+2*hi+w[1]<4*n0);
  }
}
int main(){
 setup(500);
 puts("L H scan_start scan_end stop dx dy");
 for(int h:{128,132}){
   config(10,-1,2,131,h,4,3,0,0,80);
   r[1]=dc[1]=8;w[1]=16;
   assert(mirror&&n0==131+h&&c0==h&&w[0]==16&&dc[0]==0);
   assert(travel());beginScan=endScan=-1;
   assert(scan());assert(!pump());assert(separate());assert(prior());
   printf("%d %d %d %d %d %d %d\n",lo,hi,beginScan,endScan,stop,Xd(drift),Yd(drift));fflush(stdout);
 }
}
