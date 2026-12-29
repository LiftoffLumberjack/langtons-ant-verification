// One extra mark on the eleven-cell spiral. C++17. Lanes are independent.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <ctime>
#include <vector>
using namespace std;
#ifndef LANES
#define LANES 4
#endif
constexpr int L=LANES, W=4160, Z=2048, O=Z*(W+1), D[4]={W,1,-W,-1}, P=104;
constexpr int A=O-3+3*W,B=O-2+9*W;
int X(int p){return p%W-Z;}
int Y(int p){return p/W-Z;}
int R(int p){return max(abs(X(p)),abs(Y(p)));}
int I(int x,int y){return O+x+y*W;}
void check(bool ok){if(!ok){fprintf(stderr,"invalid certificate or size limit\n");exit(2);}}
alignas(64) unsigned char grid[L][W*W+17*64],master[W*W],used[W*W];
int tail[128][L];
struct Job{int p,h,time;};
vector<Job> jobs;
vector<int> base;
int marks[11][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
bool unchanged(int p){
 int x=X(p),y=Y(p);
 int ray[8][4]={{-15,-9,-4,-4},{4,-13,4,-4},{-13,10,-4,4},{10,8,4,4},{-8,-15,0,-4},{-8,-14,0,-4},{10,-2,4,0},{9,-2,4,0}};
 for(auto &a:ray){
   int k=a[2]?(x-a[0])/a[2]:(y-a[1])/a[3];
   if(k>=0&&x==a[0]+k*a[2]&&y==a[1]+k*a[3])return true;
 }
 return false;
}

// Independent audit of Boersma's list. Phases 0 and 1 check the first 201 laps,
// phase 2 checks the family anchors, first steps and progression anchors.
bool exceptional(int p){
 if(unchanged(p))return true;
 for(auto z: {I(-7,-9),I(-5,-8),I(-4,10),I(1,12),I(3,1),I(5,-4),I(-5,2),I(-9,6),I(0,-9)})if(z==p)return true;
 return false;
}
int phase,part,parts;
int baseline(){
 int wanted=0,seen=0,ex=0,n=0,k=0;
 int p=O,h=0;
 for(auto &q:marks)master[I(q[0],q[1])]=1,used[I(q[0],q[1])]=1;
 if(phase==2){
   int x,y;
   while(scanf("%d%d",&x,&y)==2){
      check(abs(x)<=1450&&abs(y)<=1450&&!used[I(x,y)]);
      used[I(x,y)]=2; wanted++;
   }
   check(feof(stdin)&&wanted);
 }
 for(int t=0;t<48000000;t++){
   check(R(p)<Z-100);
   if(used[p]!=1 && p==I(10+4*k,8+4*k)){
     if(k==201 && phase!=2)break;
     k++;
   }
   if(used[p]!=1){
     bool need=phase==2 ? used[p]==2 : phase==0 ? R(p)>640 : R(p)<=640;
     used[p]=1;seen++;
     if(need){
       if(exceptional(p))ex++;
       else if(n++%parts==part)jobs.push_back({p,h,t});
       if(phase==2)wanted--;
     }
   }
   base.push_back(p);
   int c=master[p];master[p]^=1;
   h=(h+1+2*c)&3;p+=D[h];
   if(phase==2 && !wanted)break;
 }
 check(phase==2 ? !wanted : (seen==2683030&&k==201));
 check(!used[A]&&!used[B]);
 for(int a:base)master[a]^=1;
 fprintf(stderr,"phase %d shard %d/%d highways %d ex %d jobs %zu reads %zu\n",phase,part,parts,n,ex,jobs.size(),base.size());
 return n;
}
struct Trial{
 int id=-1,elapsed=0,last=0,bound=0;
 unsigned long long rows[64]={};
};
Trial info[L];
int stepPos[L],head[L];
int nextID=0,master_t=0,master_r=10;
void begin(int i){
 Trial &l=info[i]; l.elapsed=0;
 if(nextID==int(jobs.size())){l.id=-1;stepPos[i]=O;head[i]=0;return;}
 l.id=nextID++;
 auto j=jobs[l.id];
 unsigned char *b=grid[i];
 while(master_t<j.time){int a=base[master_t++];master[a]^=1;master_r=max(master_r,R(a));}
 while(l.last<j.time)b[base[l.last++]]^=1;
 // Union of the tiles which could have been touched by the previous trial.
 for(int y=0;y<64;y++){
   auto &bits=l.rows[y];
   while(bits){
    int c=__builtin_ctzll(bits);
    int e=(~bits>>c)?__builtin_ctzll(~bits>>c)+c:64;
    for(int z=y*64;z<y*64+64;z++)memcpy(b+z*W+c*64,master+z*W+c*64,64*(e-c));
    bits=e==64?0:(bits>>e)<<e;
   }
 }
 check(!b[j.p]&&!master[j.p]);
 b[j.p]=1;
 b[O]|=2;b[A]|=2;b[B]|=2;
 stepPos[i]=j.p;head[i]=j.h;l.bound=max(master_r,R(j.p));
}
bool certificate(int i){
 int t=128-P,p=stepPos[i],a=tail[t][i];
 int dx=X(p)-X(a),dy=Y(p)-Y(a);
 if(abs(dx)!=2||abs(dy)!=2||a-tail[t-1][i]!=D[head[i]])return false;
 int bound=info[i].bound,s=dx/2,r=dy/2,d=p-a;
 int low[211][2],z0=s*X(a)-r*Y(a);
 for(auto &pair:low)pair[0]=pair[1]=100000;
 auto b=grid[i];
 for(int j=t;j<128;j++){
   int q=tail[j][i],u=s*X(q)+r*Y(q),v=s*X(q)-r*Y(q);
   int &x=low[v-z0+105][q&1];x=min(x,u);b[q]^=4;
 }
 bool ok=true;
 for(int j=t;j<128&&ok;j++){
   int q=tail[j][i],u=s*X(q)+r*Y(q),v=s*X(q)-r*Y(q);
   int &x=low[v-z0+105][q&1];
   if(x!=u)continue;
   x=100000;
   for(;R(q)<=bound;q+=d)if((b[q]^(b[q]>>2)^b[q+d])&1){ok=false;break;}
 }
 for(int j=t;j<128;j++)b[tail[j][i]]^=4;
 return ok;
}
// Every 64 steps the ant can have changed either coordinate by at most 32.
inline void cover(int p,Trial &l){
 int r=R(p);
 check(r<=Z-68);
 l.bound=max(l.bound,r+32);
 int x=(p%W-32)/64,y=(p/W-32)/64;
 auto mask=3ULL<<x;
 l.rows[y]|=mask;l.rows[y+1]|=mask;
}
template<bool save>
inline void advance64(int offset){
 int p[L],h[L];
 for(int i=0;i<L;i++){
   p[i]=stepPos[i];h[i]=head[i];cover(p[i],info[i]);
 }
 for(int t=0;t<64;t++){
#pragma clang loop unroll(full)
  for(int i=0;i<L;i++){
   if(save)tail[t+offset][i]=p[i];
   int c=grid[i][p[i]];
   grid[i][p[i]]=(c+1)&1;
   h[i]=(h[i]+1+2*c)&3;
   p[i]+=D[h[i]];
  }
 }
 for(int i=0;i<L;i++){stepPos[i]=p[i];head[i]=h[i];}
}
int main(int argc,char**argv){

 check(argc==4);
 phase=atoi(argv[1]);part=atoi(argv[2]);parts=atoi(argv[3]);check(phase>=0&&phase<=2&&part>=0&&part<parts);
 baseline();
 for(int i=0;i<L;i++){
   for(auto &q:marks)grid[i][I(q[0],q[1])]=1;
   begin(i);
 }
 int done=0,miss=0,stats[8]={},longest=-1,qmax=0;
 long long steps=0;
 while(done<(int)jobs.size()){
   for(int k=0;k<14;k++)advance64<false>(0);
   advance64<true>(0);advance64<true>(64);
   for(int i=0;i<L;i++){
    auto &l=info[i];
    if(l.id<0){stepPos[i]=O;head[i]=0;continue;}
    l.elapsed+=1024;
    bool ok=certificate(i);
    if(!ok&&l.elapsed<30000000)continue;
    int mask=0;
    auto b=grid[i];
    if(!(b[A]&2))mask|=1;
    if(!(b[B]&2))mask|=2;
    if(!(b[O]&2))mask|=4;
    b[A]&=1;b[B]&=1;b[O]&=1;
    int q=jobs[l.id].p;
    if(!ok){printf("UNRESOLVED %d %d %d %d\n",X(q),Y(q),l.elapsed,mask);fflush(stdout);miss++;}
    else{stats[mask]++;if(l.elapsed>longest||(l.elapsed==longest&&q<qmax)){longest=l.elapsed;qmax=q;}}

    if(phase==2||!ok){
     int d=stepPos[i]-tail[24][i],dx=X(stepPos[i])-X(tail[24][i]),dy=Y(stepPos[i])-Y(tail[24][i]);
     int lo=100000,hi=-100000;
     for(int v=24;v<128;v++){
       int a=tail[v][i],b=(X(a)*dy-Y(a)*dx)/2;
       lo=min(lo,b);hi=max(hi,b);
     }
     printf("%d %d %d %d %d %d %d %d\n",X(q),Y(q),jobs[l.id].time,l.elapsed,dx,dy,lo,hi);
    }
    steps+=l.elapsed;
    if(++done%5000==0)fprintf(stderr,"done=%d/%zu unresolved=%d steps=%lld cpu=%.1f\n",done,jobs.size(),miss,steps,double(clock())/CLOCKS_PER_SEC);
    begin(i);
   }
 }

 fprintf(stderr,"DONE %d %d %d %d %d %lld %d %.2f\n",phase,part,parts,done,miss,steps,longest,double(clock())/CLOCKS_PER_SEC);
 return miss!=0;
}
