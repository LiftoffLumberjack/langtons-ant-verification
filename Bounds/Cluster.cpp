// Check arbitrarily translated finite patches for Langton's ant.
// Standalone C++17. Every detection of a highway is certified on infinite rays.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <ctime>
using namespace std;
constexpr int W=2048,Z=W/2,O=Z*(W+1),P=104,F=9977,T=1500000;
constexpr int D[]={W,1,-W,-1};
int X(int p){return p%W-Z;}
int Y(int p){return p/W-Z;}
int U(int p){return -X(p)-Y(p);}
int V(int p){return X(p)-Y(p);}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int I(int x,int y){return O+x+y*W;}
int path[T+1],first[W*W],blank[T+1],heading[T+1];
unsigned char b[W*W];
void require(bool ok){if(!ok){fprintf(stderr,"failed check\n");exit(1);}}
struct Pattern{
 int n;
 int a[10];
};
vector<Pattern> catalog;
// The minimum x and minimum y of a normalized patch must both be zero.
// Point it in every possible way by specifying the first mark to be read.
void enumerate(int side,int count,bool wide){
 int shapes=0;
 require(1<=side&&side<=5&&count>=0&&count<=9);
 for(int mask=1;mask<(1<<(side*side));mask++){
  int n=__builtin_popcount((unsigned)mask);
  if(count&&n!=count)continue;
  require(n<=9);
  bool left=false,bottom=false;
  int pts[10],m=0;
  for(int x=0;x<side;x++)for(int y=0;y<side;y++)if(mask&(1<<(x+side*y))){
    if(!x)left=true;
    if(!y)bottom=true;
    pts[m++]=I(x,y);
  }
  if(!left||!bottom)continue;
  if(wide && none_of(pts,pts+n,[](int p){return X(p)==4||Y(p)==4;}))continue;
  shapes++;
  for(int j=0;j<n;j++){
    Pattern e{};e.n=n;
    for(int k=0;k<n;k++)e.a[k]=pts[k]-pts[j];
    catalog.push_back(e);
  }
 }
 printf("side=%d count=%d shapes=%d pointed=%zu\n",side,count,shapes,catalog.size());
}
int high=0;
long long steps=0,tests=0,families=0;

// Exact period comparison. At t, path[t] is the current position.
// The displacement vector (dx,dy) has both components +/-2.
// The board flags use bit zero for the color, bit one for flip parity.
// Compare the colors before this block at z and after it at z+delta,
// on the union of the half-infinite arithmetic progressions of its reads.
bool match(int t,int dx,int dy,int radius){
 int sd=dx/2,td=dy/2,d=dx+W*dy;
 int low[211][2],center=sd*X(path[t-P])-td*Y(path[t-P]);
 for(auto &r:low)r[0]=r[1]=100000;
 for(int j=t-P;j<t;j++){
  int p=path[j],u=sd*X(p)+td*Y(p),v=sd*X(p)-td*Y(p);
  int &lo=low[v-center+105][p&1];lo=min(lo,u);b[p]^=2;
 }
 bool ok=true;
 for(int j=t-P;j<t&&ok;j++){
  int p=path[j],u=sd*X(p)+td*Y(p),v=sd*X(p)-td*Y(p);
  int &lo=low[v-center+105][p&1];
  if(lo!=u)continue;
  lo=100000;
  for(;R(p)<=radius;p+=d)if((b[p]^(b[p]>>1)^b[p+d])&1){ok=false;break;}
 }
 for(int j=t-P;j<t;j++)b[path[j]]^=2;
 return ok;
}
bool cert(int start,int t,int h,int radius){
 int s=t-P,p=path[t],d=p-path[s];
 if(p-path[t-3*P]!=3*d||path[s]-path[s-1]!=D[h])return false;
 int dx=X(p)-X(path[s]),dy=Y(p)-Y(path[s]);
 if(abs(dx)!=2||abs(dy)!=2)return false;
 for(int j=start;j<t;j++)radius=max(radius,R(path[j]));
 require(radius<=Z-4);
 return match(t,dx,dy,radius);
}
int run(int t,int p,int h,int radius){
 int s=t;
 path[t]=p;
 while(t+256<=T){
   for(int j=0;j<256;j++){
     int c=b[p];if(c>1){fprintf(stderr,"bounded array overflow t=%d\n",t);exit(2);}
     b[p]^=1;
     h=(h+1+2*c)&3;
     p+=D[h];path[++t]=p;
   }
   if(t-s>=512&&cert(s,t,h,radius)){
     steps+=t-s;high=max(high,t);return t;
   }
 }
 return -1;
}
int crossings[2][T+1];
// One exact crossing is a signed direction in u together with
// departure and arrival v. Require the entire sequences to coincide.
bool cuts(int t,int k){
 int n=0,m=0;
 for(int i=0;i<t;i++){
   int p=path[i],q=path[i+1];
   int c=max(U(p),U(q));
   if(c!=k&&c!=k+4)continue;
   int value=4*V(p)+(U(q)>U(p)?2:0)+(V(q)>V(p)?1:0);
   if(c==k)crossings[0][n++]=value;
   else crossings[1][m++]=value;
 }
 return n==m&&equal(crossings[0],crossings[0]+n,crossings[1]);
}

int maxShift=0,extra=0, maxStride=0;
// Require matching crossing lists at k and k+4*r, with the terminal
// highway entirely outside on one side. Extend it when necessary.
int width(int t,int hi,int stride){
 int d=path[t]-path[t-P],dd=U(path[t])-U(path[t-P]);
 int low=100000,high=-100000;
 for(int i=t-P;i<t;i++){low=min(low,U(path[i]));high=max(high,U(path[i]));}
 while((dd<0&&high>=1)||(dd>0&&low<hi)){
   require(t+P<T);
   for(int i=t+1;i<=t+P;i++){
     require(R(path[i-P])<=Z-4);
     path[i]=path[i-P]+d;
   }
   low+=dd;high+=dd;t+=P;
 }
 auto good=[&](int k,int r){
   if(k<1||k+4*r>hi)return false;
   return (dd<=0&&high<k)||(dd>=0&&low>=k+4*r);
 };
 if(stride==1)for(int k:{96,64,128,48,160})if(good(k,1)&&cuts(t,k))return 1;
 vector<vector<int>> table(hi+1);
 for(int i=0;i<t;i++){
   int p=path[i],q=path[i+1],c=max(U(p),U(q));
   if(1<=c&&c<=hi)table[c].push_back(4*V(p)+(U(q)>U(p)?2:0)+(V(q)>V(p)?1:0));
 }
 for(int r=stride;r<=32;r+=stride)for(int k=1;k+4*r<=hi;k++)
    if(good(k,r)&&table[k]==table[k+4*r])return r;
 return 0;
}
// Re-simulate a single translated patch from its origin. This board
// starts white. Earlier tests have been undone before calling this.
void delay(Pattern e,int a,int shift,int stride){
 require(shift>=1&&shift<=260);
 maxShift=max(maxShift,shift);
 int radius=0,hi=100000,base=a-2*(1+W)*shift;
 for(int j=0;j<e.n;j++){
  int p=base+e.a[j];
  require(R(p)<=Z-6&&b[p]==0);
  b[p]=1;radius=max(radius,R(p));hi=min(hi,U(p));
 }
 int stop=run(0,O,0,radius);
 require(stop>0);
 int r=width(stop,hi,stride);
 extra++;
 for(int i=0;i<stop;i++)b[path[i]]^=1;
 for(int j=0;j<e.n;j++){int p=base+e.a[j];require(b[p]==1);b[p]=0;}
 if(r==0)delay(e,a,shift+stride,stride);
 else{
   maxStride=max(maxStride,r);
   for(int i=stride;i<r;i+=stride)delay(e,a,shift+i,r);
 }
}
struct Deferred{Pattern e;int a,r;};
vector<Deferred> jobs;
int main(int argc,char**argv){
 int side=argc>1?atoi(argv[1]):4,count=argc>2?atoi(argv[2]):4;
 int cycles=argc>3?atoi(argv[3]):60;
 int mode=argc>4?atoi(argv[4]):0;  // 1 finite, 2 families, 3 gap from F, 4 5x5 only before F
 require(20<=cycles&&cycles<=200&&mode>=0&&mode<=4);
 int start=F+cycles*P,end=start+P;
 int reach=max(side-1,3);
 require(mode!=4||(side==5&&count==4));
 enumerate(side,count,mode==4);
 for(int i=0;i<W*W;i++)if(R(i)>=Z-3)b[i]=4;
 int p=O,h=0,radius=0,maxU=-100000;
 for(int t=0;t<=end;t++){
   require(R(p)<Z-10-reach);
   path[t]=blank[t]=p;heading[t]=h;
   if(t==end)break;
   if(t<F){maxU=max(maxU,U(p));require(R(p)<=29);}
   // After translating an encounter back to the probe cycle, no other
  // member of the patch can collide with the initial nonperiodic trace.
  if(t>=F)require(U(p)-4*((t-F)/P)-2*reach>maxU-4*cycles);
   if(!first[p])first[p]=t+1;
   radius=max(radius,R(p));
   h=(h+1+2*b[p])&3;b[p]^=1;p+=D[h];
   if(t+1==F+P){
      require(heading[F]==h&&p==blank[F]-2-2*W);
      require(match(F+P,-2,-2,radius));
   }
 }
 int distinct=0;for(int t=0;t<F;t++)distinct+=(first[blank[t]]==t+1);
 require(distinct==1376);
 for(int t=0;t<end;t++)b[blank[t]]^=1;
 radius=0;

 for(int t=0;t<end;t++){
   int a=blank[t];radius=max(radius,R(a));path[t]=a;
   bool test=(mode==4 ? t<F : mode==3 ? t>=F&&t<start : (t<start?mode!=2:mode!=1));
   if(test&&first[a]==t+1){
    for(auto e:catalog){
     bool ok=true;
     for(int j=0;j<e.n;j++)if(first[a+e.a[j]]&&first[a+e.a[j]]<=t){ok=false;break;}
     if(!ok)continue;
     int m=100000;
     for(int j=0;j<e.n;j++){
       int q=a+e.a[j];require(!b[q]);b[q]=1;m=min(m,U(q));
     }
     int stop=run(t,a,heading[t],radius+reach);
     tests++;
     if(t>=start)families++;
     require(stop>0);
     if(t>=start){
       int r=width(stop,m,1);
       maxStride=max(maxStride,r);
       if(r!=1)jobs.push_back({e,a,r});
     }
     for(int j=stop-1;j>=t;j--)b[path[j]]^=1;
     for(int j=0;j<e.n;j++){int q=a+e.a[j];require(b[q]==1);b[q]=0;}
    }
   }
   b[a]^=1;
   if(t%2000==0)fprintf(stderr,"t=%d tests=%lld steps=%lld cpu=%.1f\n",t,tests,steps,double(clock())/CLOCKS_PER_SEC);
 }
 for(int t=0;t<end;t++)b[blank[t]]^=1;
 for(const auto &job:jobs){
   int r=job.r;
   if(r==0)delay(job.e,job.a,1,1);
   else for(int i=1;i<r;i++)delay(job.e,job.a,i,r);
 }
 if(!jobs.empty())printf("deferred=%zu extra=%d max_shift=%d max_stride=%d\n",jobs.size(),extra,maxShift,maxStride);
 printf("PASS cycles=%d mode=%d finite=%lld families=%lld max=%d steps=%lld\n",cycles,mode,tests-families,families,high,steps);
}
