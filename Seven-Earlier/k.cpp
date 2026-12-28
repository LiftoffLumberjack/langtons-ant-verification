// SPDX-License-Identifier: MIT
// Proposes data only. Lean checks it independently.
#include <map>
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cmath>
#include <cassert>
#include <cstdlib>
#ifdef NDEBUG
#error Enable assertions for this program
#endif
using namespace std;
constexpr int D=58,W=4*D+5, K=21;
using Key=array<int,8>;
using Row=array<double,6>;
using Seq=vector<int>;
using Block=array<Seq,16>;
using Table=array<Block,6>;
Key key(int x,int y,int z){
 Key k={x,y,x+y,x-y,0,0,0,0};
 for(int i=0;i<8;i++)k[i]=clamp(k[i],-K,K);
 return k;
}
struct Group{
 Row a[6]={};
 Block obs[6];
 int rank=0,p[6];
 int x0=0,y0=0,z0=0;
 void push(int x,int y,int z,Block &b){
   Row u={1.,double(x),double(y),double(x*x),double(y*y),double(z)};
   if(!rank){x0=x;y0=y;z0=z;}
   for(int i=0;i<rank;i++){
     for(int j=0;j<16;j++)if(b[j].size()!=obs[i][j].size()){cerr<<"bad lengths "<<x<<' '<<y<<' '<<z<<" vs "<<x0<<' '<<y0<<' '<<z0<<endl;exit(1);}
     double f=u[p[i]];
     for(int j=0;j<6;j++)u[j]-=f*a[i][j];
     for(int j=0;j<16;j++)for(int l=0;l<int(b[j].size());l+=2){
       if(obs[i][j][l+1]!=b[j][l+1]){cerr<<"different poses "<<x<<' '<<y<<' '<<z<<" vs "<<x0<<' '<<y0<<' '<<z0<<endl;exit(1);}
       b[j][l]-=lround(f*obs[i][j][l]);
     }
   }
   int q=0;while(q<6&&abs(u[q])<1e-7)q++;
   if(q==6){
    for(auto &s:b)for(int l=0;l<int(s.size());l+=2)if(s[l]){cerr<<"bad fit "<<x<<' '<<y<<' '<<z<<" vs "<<x0<<' '<<y0<<' '<<z0<<endl;exit(1);}
    return;
   }
   double f=u[q];for(auto &v:u)v/=f;
   for(auto &s:b)for(int l=0;l<int(s.size());l+=2){
     double v=s[l]/f; if(abs(v-round(v))>1e-6){cerr<<"fractional "<<x<<' '<<y<<' '<<z<<' '<<q<<' '<<v<<endl;exit(1);} s[l]=lround(v);}
   a[rank]=u;p[rank]=q;obs[rank++]=std::move(b);
 }
 Seq out(){
   Seq vals;
   for(int j=0;j<16;j++){
    for(int l=0;l<int(obs[0][j].size());l+=2){
     Row v{};
     for(int i=rank-1;i>=0;i--){
       double f=obs[i][j][l];for(int k=0;k<6;k++)f-=v[k]*a[i][k];
       v[p[i]]=f;
     }
     for(auto f:v)vals.push_back(lround(f));
     vals.push_back(obs[0][j][l+1]);
    }
    vals.push_back(-99999999);
   }
   return vals;
 }
};
map<Key,Group> g;
bool B[2000][2000];
Seq cells[2*W][2*W];
int main(int argc,char **argv){
 assert(argc==2);int n=stoi(argv[1]); assert((-18<=n && n<=-13)||n==-4); int d=38+2*n;
 for(int z=0;z<=0;z++){
  for(auto &row:B)fill_n(row,2000,false);
  int x,y,h=0;ifstream f("seed");assert(f);while(f>>x>>y){assert(x>=-9&&x<=9&&y>=-9&&y<=9);B[x+1000][y+1000]=true;}
  x=4*z+d-25;y=4*z+d+26;
  B[x-1+1000][y+2+1000]=B[x+1000][y+4+1000]=B[x+4+1000][y+7+1000]=true;
  x=y=0;
  for(int t=0;t<1900000;t++){
    assert(abs(x)<1000 && abs(y)<1000);
    auto &b=B[x+1000][y+1000];
    if(x>=-4*D&&x<=4*D+3&&y>=-4*D&&y<=4*D+3){
     auto &s=cells[x+W][y+W];s.push_back(t);s.push_back(h+4*b);
    }
    h=(h+1-2*b)&3;b=!b;x+=(h==1)-(h==3);y+=(h==0)-(h==2);
  }
  for(x=-D;x<=D;x++)for(y=-D;y<=D;y++){
   Block b; for(int i=0;i<16;i++)b[i].swap(cells[4*x+i/4+W][4*y+i%4+W]);
   g[key(x,y,z)].push(x,y,z,b);
  }
 }
 ofstream kf("keys"+to_string(n)),tf("tiles"+to_string(n));map<Seq,int> codes;
 for(auto &[key,grp]:g){
   auto vals=grp.out();
   if(!codes.count(vals)){
    int id=codes.size();codes[vals]=id;bool first=true;
    for(auto v:vals)if(v==-99999999){tf<<":";first=true;}else{if(!first)tf<<",";tf<<v;first=false;}
    tf<<'\n';
   }
   for(auto n:key)kf<<n<<',';kf<<codes.at(vals)<<'\n';
 }
 cerr<<g.size()<<" keys, "<<codes.size()<<" tiles\n";
}
