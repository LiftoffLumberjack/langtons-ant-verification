// SPDX-License-Identifier: MIT
// Direct test, independent of Python and of the grammar. Compile with C++17.
// Counts are pre-move.  The initial data come from the 15-cell listing at
// https://nasqret.github.io/langton/ attributed to Not a chance and a friend.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <map>
#include <utility>
using namespace std;
using I=long long;
void require(bool ok) { if(!ok) throw runtime_error("audit failed"); }
int main(){
    constexpr int B=2400,S=2*B+1;
    auto index=[](int x,int y){require(abs(x)<=B && abs(y)<=B);return (y+B)*S+x+B;};
    // Board transcription by horizontal rows, north to south.
    vector<unsigned char> board(S*S,0), visits(S*S,0);
    const char* rows[] = {"..#....",".......","..#....","...#...","....##.",
                          "...#.##","#..##..","..##...",".......","..#....",".......",".#....."};
    int black=0;
    for(int j=0;j<12;j++) for(int i=0;i<7;i++)
        if(rows[j][i]=='#'){board[index(i-1,3-j)]=1;black++;}
    require(black==15);
    int x=0,y=0,dx=0,dy=1,marks=0,total=0,first=0;
    I last=0;
    constexpr I steps=256LL*512*512+2008LL*512+3480;
    vector<int> ref;
    vector<unsigned char> alt(S*S,0);
    int count[4]={};
    // Coordinates and times are predictions only. The simulation runs the
    // update rule, and compares the first visits at the specified squares.
    struct Case {int x0,y0,sx,sy,linear,constant;};
    const Case cases[]={{13,-7,1,-1,1624,2130},{-5,-16,-1,-1,1816,2797},
                        {8,13,1,1,1944,3283},{-14,6,-1,1,2008,3480}};
    // Independent strip checks. Expand 9 classes x 5 laps x 7 copy
    // positions. Values are derived from the predicted strip formulas.
    // Use coordinates in the original frame for the actual experiments.
    struct Strip {int k,X,Y,a,b,sgn,base,rate;};
    Strip cases2[]={{3,12,-4,1,1,1,14644,60},{2,14,-5,0,1,-1,11190,32},
        {2,16,-5,0,1,1,14488,60},{1,15,-9,4,2,1,14328,60},
        {0,11,-8,4,2,-1,11030,32},{0,13,-8,4,2,1,14328,60},
        {3,12,-6,1,1,-1,11190,32},{3,14,-6,1,1,1,14488,60},
        {2,18,-7,1,1,1,14644,60}};
    struct Prediction{int t,u,v;};
    map<int,Prediction> more;
    for(auto c:cases2)for(int n:{242,259,300,374,490})
        for(int j=0;j<=6;j++){
            int last=c.a+c.b*n-1;
            int z=100+(last-201)*j/6,w=last-z;
            int X=c.X+4*n,Y=c.Y-4*n+4*z,u=2,v=2*c.sgn;
            for(int h=0;h<(c.k+3)%4;h++){
                int tmp=X;X=Y;Y=-tmp;tmp=u;u=v;v=-tmp;
            }
            require(!more.count(index(X,Y))&&z>=100&&w>=101);
            more[index(X,Y)]={c.base+c.rate*(z-100)+76*(w-101),u,v};
        }
    const int sampleSize=int(more.size());require(sampleSize==315);
    for(I t=0;t<steps;t++){
        const int id=index(x,y);
        if(!visits[id]&&max(abs(x),abs(y))>950){
            auto it=more.find(id);
            if(it!=more.end()){
                const Prediction pred=it->second;more.erase(it);
                int a=x,b=y,u=dx,v=dy;
                require(!board[id]);alt[id]=1;
                vector<int> flips{id};
                array<int,104> rx{},ry{},rb{};
                for(int j=0;j<pred.t+104*24;j++){
                    int z=index(a,b),bit=board[z]^alt[z];
                    if(j>=pred.t){
                        int l=(j-pred.t)%104,h=(j-pred.t)/104;
                        if(!h){rx[l]=a;ry[l]=b;rb[l]=bit;}
                        require(rx[l]+h*pred.u==a&&ry[l]+h*pred.v==b&&rb[l]==bit);
                    }
                    flips.push_back(z);alt[z]^=1;
                    int old=u;u=bit?-v:v;v=bit?old:-old;a+=u;b+=v;
                }
                for(int z:flips)alt[z]=0;
            }
        }
        if(!visits[id] && abs(abs(x)-abs(y))<=12) for(int which=0;which<4;which++) {
            auto c=cases[which];
            int q=(x-c.x0)*c.sx;
            if(q<0 || q%4 || q>=2048 || (y-c.y0)*c.sy!=q)continue;
            I n=q/4;
            ++marks;
            require(n==count[which]++ && t==256*n*n+c.linear*n+c.constant && !board[id]);
            // Run an actual alternative ant from this first contact.
            // A separate XOR board avoids copying the unchanged region.
            alt[id]=1;
            int a=x,b=y,u=dx,v=dy;
            vector<int> flips{id},word;
            for(int j=0;j<174+104*128;j++) {
                int z=index(a,b); int bit=board[z]^alt[z];
                int da=a-x,db=b-y;
                int turns[]={0,1,3,2};for(int k=0;k<turns[which];k++){int tmp=da;da=-db;db=tmp;}
                if(marks==1){ref.push_back(da);ref.push_back(db);ref.push_back(bit);}
                require(da==ref[j*3] && db==ref[j*3+1] && bit==ref[j*3+2]);
                if(j>=278)require(word[j-104]==bit && ref[3*(j-104)]+2==da && ref[3*(j-104)+1]-2==db);
                word.push_back(bit); flips.push_back(z); alt[z]^=1;
                int newx=bit?-v:v;v=bit?u:-u;u=newx;a+=u;b+=v;
            }
            require(word[173]!=word[277]);
            for(int z:flips)alt[z]=0;
        }
        if(abs(x)<=2000&&abs(y)<=2000&&!visits[id]){first++;last=t;}
        ++visits[id]; require(visits[id]<=12+(x==0&&y==0));
        int nx=board[id]?-dy:dy;
        dy=board[id]?dx:-dx;dx=nx;board[id]^=1;x+=dx;y+=dy;
    }
    require(more.empty());
    require(marks==2048 && first==4001*4001 && visits[index(0,0)]==13);
    array<int,14> hist{};
    for(int j=-2000;j<=2000;j++)for(int i=-2000;i<=2000;i++)++hist[visits[index(i,j)]];
    cout<<"Baseline moves "<<steps<<"\nVisited "<<first<<" cells in Q_2000, covered at t="<<last
        <<"\nStrip predictions tested "<<sampleSize<<", 24 repeats from predicted offset"
        <<"\nTrigger positions tested "<<marks<<", 128 repeats after each transition\nVisit histogram (0..13):";
    for(int n:hist){cout<<" "<<n;total+=n;}
    require(total==first && !hist[0]);cout<<"\nPASS\n";
}
