// SPDX-License-Identifier: MIT
// All proper subsets of the ThirteenCover board.
// c++ -std=c++17 -O3 subsets.cpp -o subsets
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using Point = std::pair<int,int>;
const Point seed[]={{2,9},{-4,8},{-2,8},{-3,1},{4,1},{-5,-1},{-4,-2},{-3,-2},{-9,-6},{-6,-6},{-8,-7},{-6,-7},{-7,-8}};
constexpr int side=1024, period=104;
int index(Point p){
    int i=p.first+side/2,j=p.second+side/2;
    if(i<0||i>=side||j<0||j>=side)throw std::out_of_range("grid");
    return i+side*j;
}
std::vector<unsigned char> grid(side*side);
struct Step{int x,y,h,c;};
int main(){
 int bins[5]={},missing=0,largest=0;
 std::vector<int> touched;
 for(int mask=0;mask<8191;mask++){
    for(int k:touched)grid[k]=0;
    touched.clear();
    for(int i=0;i<13;i++)if((mask>>i)&1){
       int k=index(seed[i]);grid[k]=1;touched.push_back(k);
    }
    int x=0,y=0,h=0,found=0;
    std::array<Step,period> earlier{},now{};
    for(int t=0;t<500000;t+=period){
       int x0=x,y0=y,h0=h;
       for(int j=0;j<period;j++){
          int k=index({x,y});int bit=grid[k];now[j]={x,y,h,bit};
          grid[k]^=1;touched.push_back(k);
          h=(h+(bit?3:1))%4;
          x+=(h==1)-(h==3);y+=(h==0)-(h==2);
       }
       int dx=x-x0,dy=y-y0;
       bool match=t>0&&abs(dx)==2&&abs(dy)==2&&h==h0;
       for(int j=0;match&&j<period;j++){
          auto a=earlier[j],b=now[j];
          match=a.x+dx==b.x&&a.y+dy==b.y&&a.h==b.h&&a.c==b.c;
       }
       if(match){
          // The entire 104-step block lies in a forward half-plane.
          // Reconstruct black cells at block end, then undo the block.
          std::set<Point> after;
          for(int k:touched)if(grid[k])after.insert({k%side-side/2,k/side-side/2});
          auto before=after;
          int sign=dx/2,low=sign*x0;
          for(auto s:now){
             Point p={s.x,s.y};if(!before.erase(p))before.insert(p);
             low=std::min(low,sign*s.x);
          }
          // On the translated half-plane, the black set at block end
          // must equal the translated black set from the start.
          std::set<Point> expected,actual;
          for(auto p:before)if(sign*p.first>=low)expected.insert({p.first+dx,p.second+dy});
          for(auto p:after)if(sign*p.first>=low+2)actual.insert(p);
          if(expected==actual){
             found=1+(dx<0)*2+(dy<0);
             largest=std::max(largest,t+period);
             std::cout<<mask<<","<<t<<","<<dx<<","<<dy<<"\n";
             break;
          }
       }
       earlier=now;
    }
    bins[found]++;
    if(!found){if(missing<20)std::cerr<<"unresolved "<<mask<<"\n";missing++;}
 }
 if(missing)throw std::runtime_error("missing subset certificates");
 std::cerr<<"unresolved NE SE NW SW: ";for(int b:bins)std::cerr<<b<<" ";
 std::cerr<<"latest certificate end "<<largest<<"\n";
}
