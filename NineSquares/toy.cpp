// Additional differential tests on small artificial charts.
#define TOY
#include "check.cpp"

struct Brute {
    // Independent direct enumeration of residues and parity choices.
    int needs[2][4]={};
    vector<array<int,3>> lines;
    int cost[2]={};
    Brute(const Data& d,const vector<Point>& gaps,int mask,Limits keep,Pose p) {
        vector<Point> on(d.black.begin(),d.black.end());
        for(int i=0;i<(int)gaps.size();i++) if((mask>>i)&1) on.push_back(gaps[i]);
        for(int axis=0;axis<2;axis++) for(int k=-keep[axis+2];k<=keep[axis];k++) {
            auto posePart=[&](Pose q) {
                if(!axis) {
                    if(q.x!=k) return 2*int(q.x>k);
                    if(q.d==1) return -1;
                    if(q.d==0) return 0;
                    if(q.d==3) return 1;
                    return 2;
                }
                if(q.y!=k) return 2*int(q.y>k);
                if(q.d==1) return 0;
                if(q.d==0) return -1;
                if(q.d==3) return 2;
                return 1;
            };
            int sum=posePart(d.end)-posePart(p);
            for(auto [x,y]:on) if((axis==0?x:y)==k) sum+=(x+y)%2==0?1:-1;
            int r=(sum+400)%4;
            if(r) {
                cost[axis]+=r==2?2:1;
                lines.push_back({axis,k,r});
            }
        }
    }
    bool possible(int at,Cost cap) {
        if(cap[0]<0 || cap[1]<0) return false;
        if(at==(int)lines.size()) {
            int used=0;
            for(int k=0;k<4;k++) used+=max(needs[0][k],needs[1][k]);
            return used<=8;
        }
        auto [axis,k,r]=lines[at];
        for(int val:{r,r-4}) {
            int p=(k+100)%2;
            int q=val>0?p:1-p;
            int xy=axis==0?2*p+q:2*q+p;
            needs[axis][xy]+=abs(val);
            auto next=cap;
            next[axis]-=abs(val);
            bool ok=possible(at+1,next);
            needs[axis][xy]-=abs(val);
            if(ok) return true;
        }
        return false;
    }
};
Count compare(const Circuit& c,const vector<bool>& feasible,vector<int>& fixed,int i) {
    if(i<(int)fixed.size()) {
        Count n=0;
        for(int b=-1;b<=1;b++) {
            fixed[i]=b;
            n+=compare(c,feasible,fixed,i+1);
        }
        return n;
    }
    bool works=false;
    for(int mask=0;mask<(int)feasible.size()&&!works;mask++) if(feasible[mask]) {
        works=true;
        for(int j=0;j<i;j++) if(fixed[j]>=0 && fixed[j]!=((mask>>j)&1)) works=false;
    }
    require(works==direct(c,fixed),"brute partial coloring");
    return 1;
}
// Two targeted examples where a cheaper necessary test is insufficient.
void directed() {
    Pose p{0,0,1};
    Data d;
    for(int j=-8;j<8;j+=2) {
        d.black.emplace(j,10);      // the retained columns need even/even
        d.black.emplace(11,j+1);    // the retained rows need odd/odd
    }
    Network n(d,{8,8,8,8},{20,20,20,20});
    Tables t(n);
    require(t.cheap(p,{8,8}) && !t.detailed(p,{8,8}),"incompatible parity classes");
    Data e;
    e.black.emplace(0,1);
    e.gaps.emplace_back(0,0);
    Network q(e,{0,0,0,0},{2,2,2,2});
    Tables v(q);
    require(v.cheap(p,{0,1}) && v.cheap(p,{1,0}) && !v.cheap(p,{0,0}),"coupled gap cost");
}
void checkCorrections() {
    for(int x=-2;x<=2;x++) for(int y=-2;y<=2;y++) for(int h=0;h<4;h++)
        if((x+y+h+10)%2==1) for(int b:{0,1}) {
            int g=(h+(b?1:3))%4;
            Pose p{x,y,h},q{x+DX[g],y+DY[g],g};
            for(int a:{0,1}) for(int k=-3;k<=3;k++) {
                int w=(a?y:x)==k?((x+y)%2==0?1:-1):0;
                int before=b*w+correction(p,a,k);
                int after=(1-b)*w+correction(q,a,k);
                require((before-after)%4==0,"invariance on one step");
            }
        }
}

int main() {
    try {
        directed(); checkCorrections();
        mt19937 gen(2003321);
        Count comparisons=0,full=0,trials=0;
        int cost_ok=0,both_ok=0;
        for(int test=0;test<36;test++) {
            Data d;
            int a=test%2==0?1:3;
            Limits keep={a+int(gen()%2),a+int(gen()%2),a+int(gen()%2),a+int(gen()%2)};
            set<Point> used;
            while(used.size()<7) {
                int x=int(gen()%7)-3,y=int(gen()%7)-3;
                if((-keep[2]<=x&&x<=keep[0]) || (-keep[3]<=y&&y<=keep[1])) used.emplace(x,y);
            }
            d.gaps.assign(used.begin(),used.end());
            for(int i=0;i<(test%2?18:9);i++) {
                Point p={int(gen()%11)-5,int(gen()%11)-5};
                if(!used.count(p)) d.black.insert(p);
            }
            if(test==0) {
                // A seven-gap version of the parity conflict. Each free
                // choice has two otherwise empty retained lines.
                d.gaps.clear(); d.black.clear();
                keep={8,8,8,8};
                for(int j=-8;j<8;j+=2) {
                    d.black.emplace(j,10);
                    d.black.emplace(11,j+1);
                }
                for(int j=0;j<7;j++) d.gaps.emplace_back(2*j-7,2*j-6);
            }
            Network n(d,keep,{20,20,20,20});
            require(n.points.size()==7,"toy dimension");
            Tables t(n);
            Cost cap={int(gen()%7)+2,int(gen()%7)+2};
            if(test==0) cap={8,8};
            Circuit c(7);
            vector<bool> allowed(128);
            for(int h=0;h<15;h++) {
                int x=int(gen()%7)-3,y=int(gen()%7)-3;
                Pose p{x,y,1-(x+y+8)%2+2*int(gen()%2)};
                if(test==0 && h==0) p=d.end;
                bool cheap=false,both=false;
                vector<bool> masks(128);
                for(int mask=0;mask<128;mask++) {
                    ++full;
                    Brute b(d,n.points,mask,keep,p);
                    if(b.cost[0]>cap[0] || b.cost[1]>cap[1]) continue;
                    cheap=true; masks[mask]=true;
                    if(b.possible(0,cap)) both=true;
                }
                require(cheap==t.cheap(p,cap),"brute total costs");
                require(both==t.detailed(p,cap),"brute parity");
                cost_ok+=cheap;
                if(both) {
                    ++both_ok;
                    compile(c,t,cap);
                    for(int m=0;m<128;m++) if(masks[m]) allowed[m]=true;
                }
            }
            c.connect();
            trials+=exercise(c,7);
            vector<int> fixed(7,-1);
            comparisons+=compare(c,allowed,fixed,0);
        }
        require(both_ok>0 && both_ok<cost_ok && cost_ok<540,"test diversity");
        cout<<"TOY PASS "<<full<<" "<<comparisons<<" "<<trials<<" "<<cost_ok<<" "<<both_ok<<endl;
    } catch(const exception& e) {cerr<<"INCONCLUSIVE "<<e.what()<<endl;return 1;}
}
