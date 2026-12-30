// One-square calculations independent of prior formulas. C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Keep assertions enabled
#endif
constexpr int R=1024,W=2*R+1,P=104;
static unsigned char board[W*W];
constexpr char NEWS[]="NESW";
int indexOf(int x,int y){assert(x>=-R && x<=R && y>=-R && y<=R);return x+R+W*(y+R);}
int xdir[4]={0,1,0,-1},ydir[4]={1,0,-1,0};
struct Pose{int x,y,h;};
struct Record{
 int A,u,v,p,b,g;
 string word;
 Pose onset;
};
vector<Pose> path;
map<pair<int,int>, string> words;
bool good(int X,int Y){return X>=-R&&X<=R&&Y>=-R&&Y<=R;}
bool black(int X,int Y){return good(X,Y)&&board[indexOf(X,Y)];}
// At t the board is the end state. Compare it with the state P turns earlier.
// Outside [-R,R]^2 the board is white because the entire finite trace was checked.
bool rays(int t,int u,int v){
 set<pair<int,int>> toggle;
 for(int i=t-P;i<t;i++){
  auto z=make_pair(path[i].x,path[i].y);
  if(!toggle.erase(z))toggle.insert(z);
 }
 for(int i=t-P;i<t;i++){
  int x=path[i].x,y=path[i].y;
  while(good(x,y)){
   if((black(x,y) != (bool)toggle.count({x,y}))!=black(x+u,y+v))return false;
   x+=u;y+=v;
  }
 }
 return true;
}
Record run(int sx,int sy,bool active,int contact){
 path.clear();
 if(active)board[indexOf(sx,sy)]=1;
 int x=0,y=0,h=0,streak=0,u=0,v=0;
 bool hit=false;
 for(int t=0;t<=3000000;t++){
  if(active&&!hit&&x==sx&&y==sy){assert(t==contact);hit=true;}
  path.push_back({x,y,h});
  if(t>=P){
   auto q=path[t-P];
   int dx=x-q.x,dy=y-q.y;
   if(q.h==h && abs(dx)==2&&abs(dy)==2){
    streak=(u==dx&&v==dy)?streak+1:1;
    u=dx;v=dy;
   }else streak=0;
   if(streak>=2*P && (!active||hit) && (streak%P==0) && rays(t,u,v)){
    int A=t-P-streak+1;
    assert(A>=0);
    if(A>0){auto r=path[A-1],s=path[A-1+P];assert(r.h!=s.h||r.x+u!=s.x||r.y+v!=s.y);}
    for(int j=A;j<=t-P;j++){
     auto r=path[j],s=path[j+P];assert(r.h==s.h&&r.x+u==s.x&&r.y+v==s.y);
    }
    string w;
    for(int j=A;j<A+P;j++)w+=NEWS[path[j].h];
    int a=0;
    w+=w;
    for(int j=1;j<P;j++){int d=w.compare(j,P,w,a,P);assert(d);if(d<0)a=j;}
    auto word=w.substr(a,P);
    assert(words.emplace(make_pair(u,v),word).first->second==word);
    auto z=path[A+a];
    int p=(z.x%2+2)%2,k=(z.x-p)/u;
    assert(z.x==p+k*u);
    for(auto r:path)board[indexOf(r.x,r.y)]=0;
    if(active)board[indexOf(sx,sy)]=0;
    return {A,u,v,p,z.y-v*k,A+a-P*k,word,path[A]};
   }
  }
  int i=indexOf(x,y);
  h=(h+(board[i]?3:1))%4;
  board[i]^=1;
  x+=xdir[h];y+=ydir[h];
 }
 cerr<<"uncertified "<<sx<<","<<sy<<" contact "<<contact<<endl;
 abort();
}
void write(ostream&out,int x,int y,int t,const Record&r){
 out<<x<<","<<y<<","<<t<<","<<r.A<<","<<r.onset.x<<","<<r.onset.y<<","<<NEWS[r.onset.h]<<","<<r.u<<","<<r.v<<","<<r.p<<","<<r.b<<","<<r.g<<"\n";
}
int main(int argc,char**argv){
 int blocks=argc>1?stoi(argv[1]):24;
 Record blank=run(0,0,false,-1);
 ofstream out("one.csv");
 out<<"x,y,contact,A,X,Y,H,u,v,p,B,G\n";
 write(out,0,0,-1,blank);write(cerr,0,0,-1,blank);
 vector<Pose> raw=path;
 set<pair<int,int>> seen;
 int maxA=0,delay=0;
 for(int t=0;t<blank.A+blocks*P;t++){
  if(t>=blank.A&&(t-blank.A)%P==0)cerr<<"first "<<t<<": "<<seen.size()<<" sites, max onset "<<maxA<<" max delay "<<delay<<"\n";
  int k=t<blank.A?0:(t-blank.A)/P;
  Pose z=raw[t-k*P];
  int x=z.x+k*blank.u,y=z.y+k*blank.v;
  if(seen.emplace(x,y).second){
   auto r=run(x,y,true,t);
   write(out,x,y,t,r);
   maxA=max(maxA,r.A);delay=max(delay,r.A-t);
  }
 }
 ofstream ws("words.csv");
 ws<<"u,v,W\n";
 for(auto i:words)ws<<i.first.first<<","<<i.first.second<<","<<i.second<<"\n";
 cerr<<"done "<<seen.size()<<" sites, max onset "<<maxA<<" max delay "<<delay<<"\n";
}
