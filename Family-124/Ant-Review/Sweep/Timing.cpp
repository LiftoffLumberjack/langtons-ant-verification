// Independent replay from time zero. No shared trajectory, geometry or certificate code.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
constexpr int Z=9000,W=2*Z+1,O=Z*W+Z;
int cell(int x,int y){return O+x+y*W;}
int x(int p){return p%W-Z;}
int y(int p){return p/W-Z;}
int rad(int p){return max(abs(x(p)),abs(y(p)));}
int main(){
    vector<unsigned char> board(W*W);
    int marks[][2]={{-3,-2},{-4,-2},{-5,-1},{-3,1},{-9,-6},{-8,-7},{-7,-8},{-6,-7},{-6,-6},{4,1},{0,6},{3999,-8028}};
    for(auto &q:marks)board[cell(q[0],q[1])]=1;
    constexpr int at=1041846222;
    int p=O,h=0,delta[]={W,1,-W,-1},first=-1;
    int pose[210],heading[210];
    for(int t=0;t<=at+208;t++){
        if(t%512==0)assert(rad(p)<Z-300);
        if(p==cell(3999,-8028)&&first<0)first=t;
        if(t>=at-1){
            int i=t-at+1;
            pose[i]=p;heading[i]=h;
            if(t==at+208)break;
        }
        h=(h+1-2*board[p]+4)%4;
        board[p]^=1;p+=delta[h];
    }
    assert(first==1031196049&&at-first==4622*1000+5586*1001+436587);
    int d=-2-2*W;
    assert(pose[1]==cell(-8043,123)&&heading[1]==0);
    for(int i=0;i<=105;i++){
        bool repeat=(pose[i+104]==pose[i]+d&&heading[i]==heading[i+104]);
        assert(repeat==(i>0));
    }
    // Compare the colors before the second block with those after it translated by d.
    // Repeat visits to a site cancel in pairs.
    for(int i=105;i<209;i++)board[pose[i]]^=2;
    for(int i=105;i<209;i++)
        for(int z=pose[i];rad(z)<Z-3;z+=d)
            assert(((board[z]^(board[z]>>1)^board[z+d])&1)==0);
    printf("first read %d, translation begins %d, delay %d, pose (%d,%d) north\n",first,at,at-first,x(pose[1]),y(pose[1]));
    puts("PASS. Preceding pose fails, followed by permanent period-104 translation (-2,-2).");
}
