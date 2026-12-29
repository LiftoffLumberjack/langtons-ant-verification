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

bool mirror;int mode,pieces[2];
int lo,hi;
int Ldir(int x){return mirror?Y(O+x):X(O+x);}
int Hdir(int x){return mirror?X(O+x):Y(O+x);}
int kx[2],ky[2];

Tag basic(int p){
 int x=Ldir(p-O),y=Hdir(p-O),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 bool diag=abs(x-y)<=B;
 bool cross=mode==1&&abs(x-y-4*hi)<=B;
 bool opp=(sx==-1&&sy==1)&&mode==2&&abs(x+y-4*(n0+lo))<=B;
 Tag t={{0,0},0,-1,0};
 int ex=mirror?W*sx:sx, ey=mirror?sy:W*sy;
 for(int i=0;i<2;i++){
  auto add=[&](int d,int h){
    if(!d)return;
    if(t.id>=0){t.id=2;return;}
    t.id=i;t.axis=d;t.level=h;
  };
  for(int r=0;r<pieces[i];r++){
   int k=kx[i]+2*r*hi,ky0=ky[i]+2*r*hi;
   int vx=x-k,vy=(diag?vx:(cross?(i?-999:vx):y-ky0));
   if(opp&&i==1){
    t.base[i]+=(vx>=w[i]?ex:ey);
    if(0<=vx&&vx<w[i])add(ex-ey,k);
   }else{
    t.base[i]+=(vx>=w[i]?ex:0)+(vy>=w[i]?ey:0);
    int dx=(0<=vx&&vx<w[i]?ex:0),dy=(0<=vy&&vy<w[i]?ey:0);
    if(dx&&dy&&!diag&&!cross&&!(sy>0&&abs(x-y-4*hi)<=B))return {{0,0},0,2,0};
    add(dx+dy,dx?k:ky0);
   }
  }
 }
 return t;
}
int branch;
int gside;
Tag tag(int p){
 if(!branch)return basic(p);
 // First coordinate y, secondary x.
 int x=Y(p),y=X(p),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 const int ex=W*sx,ey=sy;
 Tag t={{0,0},0,-1,0};
 bool high=sx==-gside;
 bool diag=abs(x-y)<=B;
 bool opp=(sy<0&&!high&&abs(x+y-4*hi)<=B)||(sy<0&&high&&abs(x+y-4*(n0+lo))<=B);
 bool cross=high&&sy<0&&abs(y-x-4*hi)<=B;
 for(int i=0;i<2;i++){
  auto add=[&](int d,int h){
   if(!d)return;
   if(t.id>=0){t.id=2;return;}
   t.id=i;t.axis=d;t.level=h;
  };
  for(int r=0;r<pieces[i];r++){
   int a=i?hi+2*r*hi:4*hi+2*lo;
   int b=i?4*lo+hi+2*r*hi:2*lo;
   int k=high?b:a,ky0=k;
   if(high&&x<4*lo-B)ky0=a;
   if(gside==1&&!high&&sy>0&&x>4*hi-B)ky0=b;
   int vx=x-k,vy=(diag?vx:(cross?(i?999:vx):y-ky0));
   if(gside==1&&!high&&sy>0&&abs(x-y-4*hi)<=B)vy=i?-999:vx;
   if(opp&&i==1){
    t.base[i]+=(vx>=w[i]?ex:ey);
    if(0<=vx&&vx<w[i])add(ex-ey,k);
   }else{
    t.base[i]+=(vx>=w[i]?ex:0)+(vy>=w[i]?ey:0);
    int dx=(0<=vx&&vx<w[i]?ex:0),dy=(0<=vy&&vy<w[i]?ey:0);
    if(dx&&dy&&!diag&&!cross&&!(sy>0&&abs(x-y-4*hi)<=B))return {{0,0},0,2,0};
    add(dx+dy,dx?k:ky0);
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
 // of order at most 10, or 26 for the split second parameter.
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

int beg=-1,endScan=-1,lastSweep;
int scan(){
 int z=-4*n0-20,t=0;
 for(t=0;t<stop;t++)if(path[t]==I(z,z+18)&&hs[t]==0){
  int h=t;
  auto cat=[&](const char*word,int k=1){
    for(int j=0;j<k;j++)for(const char*c=word;*c;c++){
       if(h>=stop||path[h]+D[string("NESW").find(*c)]!=path[h+1])return false;
       h++;
    }
    return true;
  };
  for(int a=3;a<=lastSweep;a++){
    int k=2*a;
    assert(path[h]==I(z,z+4*a+6)&&hs[h]==0);
    if(!(cat("ENES",k)&&cat("ENENWNESWSESWN")&&cat("ENWNWNESWSWNESENWSWS",k)&&cat("ENWNWSENESWNWNESWSWSESESWNENESWNWSENENWSESESWNENESWNWSENENESWNWNESWSENWNWSWNWNWSEN")))break;
    if(a==lastSweep){
      assert(path[h]==I(z,z+4*a+10)&&hs[h]==0);
      assert(h-t==(lastSweep-2)*(24*lastSweep+168));
      beg=t;endScan=h;
      return 1;
    }
  }
 }
 return 0;
}
// P and Q, the black subsets of the scan domain immediately before and after.
using Sets=array<vector<int>,2>;
Sets colors(int n,int last){
 Sets values;
 int M=-4*n-20;
 for(int a=3;a<=last;a++){
   int d=4*a,Y=M+d+6;
   auto black=[&](int phase,int y,int x){
     int z=I(M+x,Y+y);
     assert(abs(M+x)<Z-8 && abs(Y+y)<Z-8);
     values[phase].push_back(z);
   };
   for(int x=a==3?1:d-2;x<=d+1;x++)black(0,0,x);
   for(int x:{-1,d+2})black(0,1,x);
   for(int x:{-1,0,d+2})black(0,2,x);
   for(int x:{-1,0})black(0,3,x);
   black(0,4,-1);
   for(int x=0;x<=3;x++)black(1,-1,x);
   for(int x:{4,d+1,d+2})black(1,0,x);
   for(int x:{5,d+1})black(1,1,x);
   for(int x:{0,1,2,3,5})black(1,2,x);
   for(int x:{4,d+2})black(1,3,x);
   if(a==last)for(int x=1;x<=d+1;x++)black(1,4,x);
 }
 return values;
}
Sets mapped;
void check_colors(){
 mapped=colors(n0,lastSweep);
 for(int i=0;i<10;i++)for(int j=0;j<26;j++){
   Sets expected=colors(n0+4*i+4*j,lastSweep+(gside<0?4*i:0)+4*j);
   for(int b=0;b<2;b++){
     vector<int> img;
     for(int z:mapped[b]){
       auto t=tag(z);
       assert(t.id!=2);
       int base=z+16*i*t.base[0]+8*j*t.base[1];
       assert(R(z)+16*(i+j)<Z-8);
       int N=t.id<0?0:(t.id?j:i);
       for(int h=0;h<=N;h++)img.push_back(base+(t.id<0?0:t.axis*w[t.id]*h));
     }
     sort(img.begin(),img.end());
     sort(expected[b].begin(),expected[b].end());
     assert(adjacent_find(img.begin(),img.end())==img.end()&&img==expected[b]);
   }
 }
}
// For a site and a parameter increment, all shift coefficients between its
// possible endpoints preserve membership in W. The two growth axes are independent.
bool domain(int z){
 if(beg<0)return true;
 int M=-4*n0-20,T=M+4*lastSweep+10;
 int x=X(z),y=Y(z),l=M+17;
 auto t=tag(z);assert(t.id!=2);
 for(int a=0;a<2;a++)for(int e:{0,1}){
  int v=t.base[a]+(t.id==a?t.axis*e:0);
  int dx=Xd(v)*w[a],dy=Yd(v)*w[a],dm=-16,dt=(a==0&&gside>0)?-16:0;
  if(y<l){if(dy>dm)return false;continue;}
  if(y>T){if(dy<dt)return false;continue;}
  if((y<=l+1&&dy!=dm)||(y>=l+2&&dy<dm))return false;
  if((y==T&&dy!=dt)||(y<T&&dy>dt))return false;
  int xmin=M-(y>l+1);
  int xmax=y==l?M+3:y==T?y-9:y-4-(y-M-6)%4;
  if(x<xmin){if(dx>dm)return false;continue;}
  if(x>xmax){if(dx<(y==l?dm:dy))return false;continue;}
  if(dx<dm||dx>(y==l?dm:dy))return false;
 }
 return true;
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


  if(k-1==beg){
    assert(tag(path[beg]).id<0&&tag(path[endScan]).id<0);
    assert(low>4*n0+21);
    for(int a=0;a<2;a++){
      assert(tag(path[beg]).base[a]*w[a]==-16*(W+1));
      assert(tag(path[endScan]).base[a]*w[a]==-16*((a==0&&gside>0?W:0)+1));
    }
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
 for(auto &v:mapped)for(int p:v)add(p);
 for(int t=0;t<=stop;t++)if(t<=beg||t>=endScan)add(path[t]);
 sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());
 int prev=Z+5;Tag last{};
 for(auto [x,y]:pts){
  int z=mirror?I(y,x):I(x,y);Tag g=tag(z);
  if(!domain(z)){fprintf(stderr,"domain failure x %d y %d\n",X(z),Y(z));return false;}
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
  mirror=mode==1&&(j==2||j==4||j==5||(j>=8&&j!=9));
  r[0]=r[1]=per;pieces[0]=1;pieces[1]=mode==2?2:1;
  assert(per%pieces[1]==0);
  w[0]=4*per;w[1]=4*per/pieces[1];
  dc[0]=(f+s)*per;dc[1]=f*per;
  B=width;
  if(mode==1){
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
 setup(400);
 puts("family L H begin end stop dx dy");
 int passed=0;
 for(int side:{-1,1})for(int l=128;l<132;l++)for(int h=128;h<132;h++){
  branch=(side==1||(l+h)%2==0);gside=side;
  config(3,side,2,l,h,4,2,2*l,4*l+h,80);
  mirror=branch;
  assert(travel());beg=endScan=-1;mapped={};
  if(n0%2){
    lastSweep=side<0?n0-2:hi+4;
    assert(scan());
    check_colors();
  }
  assert(!pump());assert(separate());assert(prior());
  passed++;
  printf("%d %d %d %d %d %d %d %d\n",side<0?35:43,l,h,beg,endScan,stop,Xd(drift),Yd(drift));
  fflush(stdout);
 }
 assert(passed==32);
}
