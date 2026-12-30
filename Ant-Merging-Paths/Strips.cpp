// Family 124, L = 2 (mod 4), H odd. MIT, Payden Miller, 2026.
// Specialization of the mode-3 construction in Extra.cpp.
// Build with C++17, keeping assertions enabled. Axes are swapped for tagging:
// Ldir reads the primary (vertical) coordinate, Hdir the secondary (horizontal).
// A width of zero freezes that parameter. For active axes add 4 at each step.
#include "Trace.hpp"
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
  if((n&1)&&n>=157)lap[n]=ant.get();else if(!(n%20))ant.get();ant.run(2840+512*n);
 }
 ant.clear();
}
int n0,c0,w[2];
constexpr int B=90,row=11,m=10;
void sample(int i,int j){
 int n=n0+4*i+4*j,c=c0+4*i;
 assert(lap.count(n)&&0<=c&&c<=a[row]+u[row]*n);
 ant.clear();ant.p=I(14+4*n,-14-4*n);ant.h=0;
 for(int z:lap[n])ant.flip(z);
 for(int h=0;h<row;h++)ant.run(32*(a[h]+n*u[h])+l[h]);
 ant.run(32*c+m);
 assert(ant.p==I(4*c-1,-4*n-24) && ant.h==1 && !ant.b[ant.p]);
 ant.flip(ant.p);
}
struct Tag{
 int base[2],axis,id,level;
 bool operator==(Tag y)const{return base[0]==y.base[0]&&base[1]==y.base[1]&&axis==y.axis&&id==y.id&&level==y.level;}
};

constexpr int pieces[2]={1,2};
int lo,hi;
int Ldir(int x){return Y(O+x);}
int Hdir(int x){return X(O+x);}
int cuts[2];

Tag tag(int p){
 int x=Ldir(p-O),y=Hdir(p-O),sx=sign(x),sy=sign(y);x=abs(x);y=abs(y);
 bool diag=abs(x-y)<=B;
 bool cross=abs(x-y-4*hi)<=B;
 bool opp=abs(x+y-4*hi)<=B;
 bool outer=(x>4*hi+2*lo-100&&x>y+B);
 Tag t={{0,0},0,-1,0};
 int ex=W*sx, ey=sy;
 for(int i=0;i<2;i++){
  if(!w[i])continue;
  auto add=[&](int d,int h){
    if(!d)return;
    if(t.id>=0){t.id=2;return;}
    t.id=i;t.axis=d;t.level=h;
  };
  for(int r=0;r<pieces[i];r++){
   int k=cuts[i]+2*r*hi,ky0=k;
   if(outer)ky0=i?4*lo+hi+2*r*hi:2*lo;
   int vx=x-k,vy=(diag?vx:(cross?(i?-999:vx):y-ky0));
   if(opp&&i==1){
    t.base[i]+=(vx>=w[i]?ex:ey);
    if(0<=vx&&vx<w[i])add(ex-ey,k);
   }else{
    t.base[i]+=(vx>=w[i]?ex:0)+(vy>=w[i]?ey:0);
    int dx=(0<=vx&&vx<w[i]?ex:0),dy=(0<=vy&&vy<w[i]?ey:0);
    if(dx&&dy&&!diag&&!cross)return {{0,0},0,2,0};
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
 // of orders at most 10 and 26 in the two parameters respectively.
 auto start=tag(q0); if(start.id!=-1)return false;
 vector<Tag> tg;
 for(int z:seed){assert(R(z)+9*w[0]+(pieces[1]==2?25:9)*pieces[1]*w[1]<Z-8);auto t=tag(z);if(t.id==2)return false;tg.push_back(t);}
 for(int i=0;i<=(w[0]?9:0);i++)for(int j=0;j<=(w[1]?25:0);j++){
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
int pump(int split){
 int t=stop;
 Tag first=tag(q0),last=tag(path[t]);
 assert(B>=max(w[0],w[1]));
 if(first.id!=-1||last.id!=-1)return 1;
 auto U=[](int z){return X(z)*Xd(side)+Y(z)*Yd(side);};
 for(int i=0;i<2;i++)if(w[i]&&U(O+last.base[i])!=pieces[i])return 2;
 int low=Z;for(int k=t-104;k<t;k++)low=min(low,U(path[k]));
 if(U(q0)>=low)return 3;
 for(int z:seed)if(U(z)>=low||tag(z).id==2)return 3;
 Tag prev=first,active={{0,0},0,-1,0};
 vector<Edge> L,H;
 for(int k=1;k<=t;k++){
  int p=path[k-1],q=path[k];Tag a=prev,b=tag(q);prev=b;
  // Split at the ordinary site one step before the claimed meeting.
  // The prefix and the remaining events must each balance separately.
  if(k==split+1){
   if(a.id!=-1||L!=H)return 13;
   active={{0,0},0,-1,0};L.clear();H.clear();
  }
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
 static unsigned char recorded[W*W];
 auto add=[&](int z){
   if(!recorded[z]){recorded[z]=1;pts.emplace_back(Ldir(z-O),Hdir(z-O));}
 };
 for(int p:seed)add(p);
 for(int t=0;t<=stop;t++)add(path[t]);
 sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());
 int prev=Z+5;Tag last{};
 for(auto [x,y]:pts){
  int site=I(y,x);recorded[site]=0;
  Tag g=tag(site);
  assert(g.id>=-1 && g.id<=1);
  // Verify primary-coordinate insertion on the entire footprint.
  int inside=-1;
  for(int i=0;i<2;i++){
    int passed=0;
    if(w[i])for(int j=0;j<pieces[i];j++){
      int s=cuts[i]+2*j*hi;
      if(abs(x)>=s+w[i])passed++;
      else if(abs(x)>=s){assert(inside<0);inside=i;}
    }
    assert(Ldir(g.base[i])==passed*sign(x));
    for(int end=0;end<2;end++){
      int v=g.base[i]+(g.id==i?end*g.axis:0);
      assert(abs(Ldir(v))<=pieces[i] && abs(Hdir(v))<=pieces[i]);
      if(!w[i])assert(v==0);
    }
  }
  if(inside>=0)assert(g.id==inside && Ldir(g.axis)==sign(x));
  else assert(g.id<0 || Ldir(g.axis)==0);
  if(g.id>=0){
    assert(w[g.id] && g.axis && abs(Ldir(g.axis))<=1 && abs(Hdir(g.axis))<=1);
    int z=Ldir(g.axis)?x*Ldir(g.axis):y*Hdir(g.axis);
    assert(g.level>0 && z>=g.level && z<g.level+w[g.id]);
  }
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


// A read r in a copied horizontal band occurs at r+152*k in copy k.
// The 152 strip reads are not contiguous. Check their six transition points.
void suffix(int t,bool alongL,bool alongH){
 const int M=trace124::length(lo);
 assert(t>M+1 && stop>=t+104);
 if(alongL)assert(lo==146 && M==7152);
 int count=0;
 for(int r=-104;r<=M+1;r++){
    int z=path[t-r];
    trace124::match(lo,n0,r,X(z),Y(z),hs[t-r]);
    bool band=alongL && ((3873<=r&&r<=3874)||(3877<=r&&r<=4024)||(4027<=r&&r<=4028));
    bool far=alongL && ((4025<=r&&r<=4026)||r>=4029);
    Tag expected={{alongL? -W-int(far):0,alongH?-2*W:0},band?-1:0,band?0:-1,band?292:0};
    assert(tag(z)==expected);
    if(band) count++;
 }
 assert(count==(alongL?152:0));
}

// Verify the whole suffix from the last failed comparison, count inserted reads.
void certify(int L,int H,bool alongL,bool alongH){
 lo=L;hi=H;n0=L+H;c0=L;
 w[0]=alongL?16:0;w[1]=alongH?8:0;
 cuts[0]=4*H+2*L;cuts[1]=H;
 assert((alongL||alongH)&&L%4==2&&L>=30&&H%2==1&&H>=29);
 assert(H>0 && H+8<=3*H && 3*H+8<=cuts[0]);
 assert(travel());
 assert(drift==-2-2*W && side==-W);
 int predicted=3602*L+3774*H+149006;
 assert(predicted>trace124::length(L)+1 && stop>=predicted+104);
 int split=predicted-trace124::length(L)-1;
 int code=pump(split);
 if(code)fprintf(stderr,"L=%d H=%d pump error %d\n",L,H,code);
 assert(code==0);
 assert(separate());
 assert(prior());
 int t=stop-104;
 while(t>0&&path[t-1]+drift==path[t+103]&&hs[t-1]==hs[t+103])--t;
 assert(t>0 && t==predicted);
 suffix(t,alongL,alongH);
 assert(path[t]==I(-11,-4*n0-38)&&hs[t]==3);
 Tag last=tag(path[stop]);
 assert(last.id==-1 && last.base[0]==(alongL?-W:0) && last.base[1]==(alongH?-2*W:0));
 for(int k=t-1;k<=stop;k++)assert(tag(path[k])==last);
 int before[2]={};
 for(int k=0;k<split;k++){int i=tag(path[k]).id;if(i>=0)++before[i];}
 assert(before[0]==(alongL?14256:0) && before[1]==(alongH?15096:0));
 int copies[2]={};
 for(int k=0;k<t;k++){int i=tag(path[k]).id;if(i>=0)++copies[i];}
 assert(copies[0]==(alongL?14408:0) && copies[1]==(alongH?15096:0));
 printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",L,H,t,copies[0],copies[1],
          X(path[t]),Y(path[t]),hs[t],stop,(alongL?10:1)*(alongH?26:1));
 fflush(stdout);
}
int main(){
 setup(411);
 puts("L,H,T,addedL,addedH,x,y,heading,stop,boards");
 for(int h:{127,129})certify(146,h,true,true);
 for(int L=30;L<146;L+=4)for(int h:{127,129})certify(L,h,false,true);
 for(int h=29;h<127;h+=2)certify(146,h,true,false);
 fprintf(stderr,"PASS 2 grids, 58 fixed L, 49 fixed H\n");
}
