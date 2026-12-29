// Exact geometry of the union. No lap-repetition inference.
// Payden Miller and OpenAI Codex, 2026. MIT.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
constexpr int N=1152,J=192,W=N+J;
struct Z {int e,a,b;};
Z coord(int x,int y){
 int u=abs(x),v=abs(y);
 return {2*(v>=u?(y<0?2:0):(x<0?3:1))+((v>=u?x:y)<0),min(u,v),abs(u-v)};
}
bool legal(int e,int a,int b){return !((e&1)&&!a)&&!((e&2)&&!b)&& (a+b || !e);}
struct Family {int a,b,t,w,id;};
vector<Family> all[8];
int first[8][W][W];
int near[8][N][N];
constexpr int L=3072, O=L/2;
unsigned char color[L][L],seen[L][L];
int seeds[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6}};
int rays[][4]={{-15,-9,-4,-4},{-9,6,-4,4},{0,-9,4,-4},{10,8,4,4},{-8,-15,0,-4},{10,-2,4,0},{-8,-14,0,-4},{9,-2,4,0}};
int rayIndex(int x,int y){
 for(int i=0;i<8;i++){
  auto r=rays[i];int k=r[2]?(x-r[0])/r[2]:(y-r[1])/r[3];
  if(k>=0&&x==r[0]+k*r[2]&&y==r[1]+k*r[3])return i+1;
 }
 return 0;
}
int main(){setbuf(stdout,nullptr);
 FILE* f=fopen("families.txt","r");assert(f);
 int k,x,y,t,w,d,o,count=0,types[4]={};
 map<pair<int,int>,int> lap;
 set<int> back;
 while(fscanf(f,"%d%d%d%d%d%d%d",&k,&x,&y,&t,&w,&d,&o)==7){
  auto [e,a,b]=coord(x,y);
  assert(legal(e,a,b)&&a<N&&b<N&&w>0&&t>=1&&t<=3&&k>=100&&k<=258);
  assert(lap.emplace(make_pair(x,y),k).second);
  assert((a||t==1)&&(b||t==2));
  if(t==3)assert(J%w==0);
  all[e].push_back({a,b,t,w,++count});types[t]++;
  if(int r=rayIndex(x,y)){
    assert(w==4&&t==(r<=4?2:1)&&back.insert(r).second);
    printf("Return family %d ray %d anchor %d %d\n",count,r,x,y);
  }
  for(int i=a;i<W;i+=t&2?w:W)
   for(int j=b;j<W;j+=t&1?w:W){
    assert(legal(e,i,j));
    first[e][i][j]=count;
   }
 }
 assert(feof(f)&&count==22354&&back.size()==8); fclose(f);
 printf("Families %d by type %d %d %d\n",count,types[1],types[2],types[3]);
 // Pin every anchor to its true first read. Include the 11 initial marks and two untouched holes only as exclusions.
 for(auto &s:seeds)color[s[0]+O][s[1]+O]=1;
 x=y=0;int h=0,n=0,pre=0,anchors=0,non=0;
 int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 for(int time=0;time<30000000;time++){
  assert(abs(x)<O&&abs(y)<O);
  if(!seen[x+O][y+O]){
   if(x==10+4*n&&y==8+4*n){if(n==259)break;n++;}
   seen[x+O][y+O]=1;
   auto [e,a,b]=coord(x,y);
   if(n<=201){
    assert(a<N&&b<N);near[e][a][b]=1;pre++;
    if(rayIndex(x,y))non++;
   }
   auto it=lap.find({x,y});
   if(it!=lap.end()){assert(it->second==n-1);anchors++;}
  }
  auto &c=color[x+O][y+O];h=(h+1+2*c)&3;c^=1;
  x+=dx[h];y+=dy[h];
 }
 assert(anchors==count&&pre==2683041&&non+7==1624);
 for(auto &s:seeds)assert(seen[s[0]+O][s[1]+O]);
 for(auto z:{make_pair(-3,3),make_pair(-2,9)}){
   auto [e,a,b]=coord(z.first,z.second);assert(!seen[z.first+O][z.second+O]);near[e][a][b]=2;
 }
 printf("First-read laps confirmed %d. Near eligible %d, ray exceptions %d plus 7 individual\n",anchors,pre-11,non);
 long long finite=0,unclaimed=0,corner=0,lines=0,checks=0;int maxperiod=0,rad=0;
 for(int e=0;e<8;e++){
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(legal(e,a,b)){
    finite++;
    if(!first[e][a][b]){unclaimed++;rad=max(rad,a+b);assert(near[e][a][b]);}
  }
  for(int a=N;a<W;a++)for(int b=N;b<W;b++){
    assert(first[e][a][b]);corner++;
  }
  for(int axis:{1,2})for(int fix=0;fix<N;fix++){
   if(!legal(e,axis==1?fix:N,axis==1?N:fix))continue;
   // Candidate type-3 families are periodic in the moving coordinate with period J.
   // Type 1 or 2 rays parallel to that coordinate can have a different period.
   vector<Family> v;int period=J;
   for(auto g:all[e])if(g.t==axis&&(axis==1?g.a:g.b)==fix){
     assert((long long)period/gcd(period,g.w)*g.w<10000000);
     period=lcm(period,g.w);v.push_back(g);
   }
   lines++;maxperiod=max(maxperiod,period);
   for(int r=N;r<W;r++){
    int id=axis==1?first[e][fix][r]:first[e][r][fix];
    assert(id);
    // If this entry was supplied by a ray, independently handle its whole residue.
    if(period==J)continue;
    bool grid=false;
    for(auto g:all[e])if(g.t==3){
      int a=axis==1?fix:r,b=axis==1?r:fix;
      if(a>=g.a&&b>=g.b&&(a-g.a)%g.w==0&&(b-g.b)%g.w==0){grid=true;break;}
    }
    if(grid)continue;
    for(int j=r;j<N+period;j+=J){
     bool yes=false;for(auto g:v)if((j-(axis==1?g.b:g.a))%g.w==0){yes=true;break;}
     assert(yes);checks++;
    }
   }
  }
 }
 printf("Finite cells %lld. Outside family union %lld, max radius %d. Large corner residues %lld. Infinite lines %lld. Max period %d, extra comparisons %lld\n",finite,unclaimed,rad,corner,lines,maxperiod,checks);
 // Express every source progression as singleton prefix witnesses followed by complete congruence classes.
 f=fopen("tails-after-97.csv","r");assert(f);
 char buf[1024];assert(fgets(buf,sizeof(buf),f));
 int src,fam,u,v,removed;int num=0,early=0,unmatched=0,allfam=0,nosplit=0;
 set<int> sources,used;long long cls=0;int maxK=0,maxP=0;
 FILE *m=fopen("mapping.csv","w");assert(m);
 fprintf(m,"tail_line,source_row,k0,k_stride,family_line\n");
 while(fscanf(f,"%d,%d,%d,%d,%d,%d,%d",&src,&fam,&x,&y,&u,&v,&removed)==7){
  num++;sources.insert(src);auto [e,a,b]=coord(x,y);
  auto [e1,a1,b1]=coord(x+u,y+v);
  int s=max(abs(u),abs(v));assert(s>0&&e==e1&&x*u>=0&&y*v>=0);
  int axis=u&&v?2:1;
  assert(a1-a==(axis==2?s:0)&&b1-b==(axis==1?s:0));assert((axis==2&&abs(u)==abs(v))||(axis==1&&(!u||!v)));
  assert((abs(y)>=abs(x))==(abs(v)>=abs(u))||axis==2);
  int f0=axis==1?a:b,z=axis==1?b:a;
  vector<Family> subset;int period=1;
  for(auto g:all[e])if(g.t&axis){
   int r=axis==1?g.a:g.b,l=axis==1?g.b:g.a;
   if(f0<r||(f0!=r&&(g.t!=3||(f0-r)%g.w)))continue;
   if((z-l)%gcd(s,g.w))continue;
   subset.push_back(g);int v=g.w/gcd(s,g.w);
   assert((long long)period/gcd(period,v)*v<1000000);period=lcm(period,v);
  }
  assert(!subset.empty());maxP=max(maxP,period);
  auto emit=[&](int k,int dk,int id){
    if(id){assert(!rayIndex(x+u*k,y+v*k));used.insert(id);}
    fprintf(m,"%d,%d,%d,%d,%d\n",num,src,k,dk,id);
  };
  int miss=0;
  for(int j=0;j<period;j++){
   int best=10000000,winner=0;
   for(auto g:subset){
    int l=axis==1?g.b:g.a;
    if((z+s*j-l)%g.w)continue;
    int i=j;while(z+s*i<l)i+=period;
    if(i<best)best=i,winner=g.id;
   }
   assert(winner);emit(best,period,winner);cls++;maxK=max(maxK,best);
   for(int i=j;i<best;i+=period){
    auto [q,r,t]=coord(x+i*u,y+i*v);
    assert(q==e&&r<W&&t<W);
    int fid=first[q][r][t];if(!fid){assert(r<N&&t<N&&near[q][r][t]==1&&!rayIndex(x+i*u,y+i*v));miss++;unmatched++;}
    emit(i,0,fid);early++;
   }
  }
  if(!miss)allfam++;
  if(period==1)nosplit++;
 }
 assert(feof(f)&&num==46413&&sources.size()==8400);fclose(m);
 printf("Tails %d on %zu rows. All terms in families %d. Period one %d. Infinite classes %lld, singletons %d of which near-only %d. Largest k0 %d, period %d. Distinct families used %zu\n",num,sources.size(),allfam,nosplit,cls,early,unmatched,maxK,maxP,used.size());
}
