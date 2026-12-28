// SPDX-License-Identifier: MIT
// Direct simulation separate from the table-based proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
constexpr int R=1600;
static bool black[2*R][2*R];
int main(int argc,char **argv){
 bool starts=argc==2 && strcmp(argv[1],"--starts")==0;
 assert(argc==1 || starts);
 if(!starts)cout<<"index,w,words,gap,frequency_44,frequency_gap,largest_other_frequency,exact_starts\n";
 set<int> ids;
 for(int i=0;i<100;i++){
   const int w=38+2*i;
   memset(black,0,sizeof black);
   int x,y,m=0,d=0,code=0,last=-1,count=0;
   ifstream f("seed");while(f>>x>>y){assert(abs(x)<R&&abs(y)<R);black[R+x][R+y]=true;m++;}
   assert(m==13);
   black[R+w-26][R+w+28]=black[R+w-25][R+w+30]=black[R+w-21][R+w+33]=true;
   x=y=R;
   map<int,int> gaps;
   // Construct the predicted list without consulting any visit table.
   // Use w directly. The -48z and -80z corrections are -12(w+2)
   // and -20(w+2) on the odd table, -12w and -20w otherwise.
   set<int> predicted;
   const int phase=w%4;
   for(int k=0;k<=200;k++){
     int base=256*k*k, a=base-12*(w+phase), b=base-20*(w+phase);
     int north=phase?984:728;
     const int slots[]={
       a+728*k-(phase?626:682),a+984*k-(phase?354:346),
       b+north*k-(phase?122:558),b+north*k-(phase?78:514),
       a+856*k-(phase?492:548),a+920*k-(phase?331:387)};
     for(int start:slots)if(start>=3000000&&start+7<7000000)
       assert(predicted.insert(start).second);
   }
   int size=predicted.size();
   for(int t=0;t<7000000;t++){
     assert(x>=0&&x<2*R&&y>=0&&y<2*R);
     auto& b=black[x][y];
     code=((code<<1)|int(b))&255;
     if(t>=3000007&&code==0b01010011){
       if(last>=0)gaps[t-last]++;
       // t is the time of the last turn of the observed word.
       assert(predicted.erase(t-7)==1);
       if(starts)cout<<i<<" "<<t-7<<"\n";
       count++;last=t;
     }
     d=(d+(b?3:1))%4;b=!b;x+=(d==1)-(d==3);y+=(d==0)-(d==2);
   }
   assert(predicted.empty() && size==count);
   int g=(i%2?152:44)+32*(i/2),other=0;
   for(auto [delta,n]:gaps)if(delta!=44&&delta!=g)other=max(other,n);
   assert(gaps[44]>=15&&gaps[g]>=15&&other<=1&&ids.insert(g).second);
   if(!starts)cout<<i<<","<<w<<","<<count<<","<<g<<","<<gaps[44]<<","<<gaps[g]<<","<<other<<","<<size<<"\n";
 }
}
