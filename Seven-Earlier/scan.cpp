// SPDX-License-Identifier: MIT
#include <cassert>
#include <cstdlib>
#ifdef NDEBUG
#error Enable assertions for this program
#endif
#include <algorithm>
#include <iostream>
#include <map>
#include <fstream>
#include <vector>
using namespace std;
static constexpr int R=1600;
static bool black[2*R][2*R];
static int hits[601][601];
int main(){
 for(int n:{-18,-17,-16,-15,-14,-13,-4}){
  for(auto &a:black)fill(a,a+2*R,false);
  for(auto &a:hits)fill(a,a+601,0);
  ifstream f("seed");int x,y;
  assert(f);while(f>>x>>y){assert(x>=-9&&x<=9&&y>=-9&&y<=9);black[R+x][R+y]=true;}
  black[R+12+2*n][R+66+2*n]=black[R+13+2*n][R+68+2*n]=black[R+17+2*n][R+71+2*n]=true;
  x=y=0;int u=0,v=1,d=0,firstBox=0,missing=601*601;vector<int> starts;
  for(int t=0;t<9000000;t++){
   assert(abs(x)<R && abs(y)<R);
   if(abs(x)<=300&&abs(y)<=300){
    int &c=hits[300+x][300+y];
    if(!c&&--missing==0)firstBox=t;
    ++c;
   }
   auto &b=black[R+x][R+y];
   d=((d<<1)+b)&255;
   if(d==83&&t>=3000007)starts.push_back(t-7);
   int a=b?-v:v;v=b?u:-u;u=a;b=!b;x+=u;y+=v;
  }
  int lo=100,hi=0;for(auto &a:hits)for(int c:a){lo=min(lo,c);hi=max(hi,c);}
  assert(lo==1&&hi==12&&firstBox>0);
  map<int,int> gaps;for(int i=1;i<int(starts.size());i++)gaps[starts[i]-starts[i-1]]++;
  cout<<"n="<<n<<" R="<<71+2*n<<" filled300="<<firstBox<<" visits="<<lo<<".."<<hi<<" starts="<<starts.size()<<" repeated:";
  for(auto [gap,count]:gaps)if(count>=10)cout<<" "<<gap<<"("<<count<<")";
  cout<<" first:";for(int i=0;i<12;i++) cout<<" "<<starts.at(i);
  cout<<endl;
 }
}
