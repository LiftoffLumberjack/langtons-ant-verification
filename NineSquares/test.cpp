// Alternative boundary-strip exclusion. Uses meet-in-the-middle local search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using Bits = uint32_t;
using Count = uint64_t;
void require(bool okay) {
    if(!okay) { cerr << "verification failed" << endl; abort(); }
}
Bits bit(int i) { return Bits(1)<<i; }

struct Query {
    int w,h,closed,parity; // closed 0=left or 1=right
    Bits area,start,end;
    bool operator==(const Query& b) const {
        return w==b.w && h==b.h && closed==b.closed && parity==b.parity &&
               area==b.area && start==b.start && end==b.end;
    }
};
struct Hash {
    size_t operator()(const Query& q) const {
        size_t a = ((q.w*8+q.h)*2+q.closed)*2+q.parity;
        for (Bits b : {q.area,q.start,q.end}) a=a*1000000007u+b;
        return a;
    }
};
unordered_map<Query,bool,Hash> cache;
Count max_steps=0, max_seen=0, searches=0, edges=0;
struct Port {int cell,dir;};
struct Board : Query {
    // Directions east, south, west, north in increasing order.  A reverse
    // segment starts at the forward exit, moving opposite the forward move.
    array<vector<Port>,2> inputs;
    struct Hop {int next, dir;};
    Hop hop[28][4][2]{};
    Board(Query q):Query(q) {
        require(w*h<=28 && w>0 && h>0 && !((start|end)&~area));
        auto input = [&](int x,int z,int dir){
            int i=z*w+x;
            if(area&bit(i)) {
                int forwardVertical=1-((parity+x+z)&1);
                inputs[forwardVertical^(dir&1)].push_back({i,dir});
            }
        };
        for(int x=0;x<w;x++) input(x,h-1,3);
        for(int z=0;z<h;z++) input(closed?0:w-1,z,closed?0:2);
        for(int i=0;i<w*h;i++) for(int d=0;d<4;d++) for(int b=0;b<=1;b++) {
            int a=(d+(b?3:1))%4;
            int x=i%w+(a==0)-(a==2);
            int z=i/w+(a==1)-(a==3);
            // -1 is an open exit, -2 an inadmissible step.
            int j=-2;
            if(z==h || x==(closed?-1:w)) j=-1;
            else if(x>=0 && x<w && z>=0 && z<h && (area&bit(z*w+x))) j=z*w+x;
            hop[i][d][b]={j,a};
        }
    }
    bool advance(Port entry, Bits &s, Port &back) const {
        int i=entry.cell, d=entry.dir;
        Count steps=0;
        while(true) {
            require(++steps<=(Count(4*w*h)<<(w*h)));
            Hop r=hop[i][d][(s>>i)&1];
            s^=bit(i);
            if(r.next<0) {
                back={i,(r.dir+2)%4};
                max_steps=max(steps,max_steps);
                return r.next==-1;
            }
            i=r.next; d=r.dir;
        }
    }
    bool reachable() const {
        // Two queues with separate seen bits. An empty queue exhausts one
        // complete reachability set, proving no path if still disjoint.
        static array<vector<Bits>,2> queue, seen;
        size_t head[2]={0,0};
        Bits seed[2]={start,end};
        for(int k=0;k<2;k++) {
            auto &mask=seen[k];
            if(mask.size() < 1+((bit(w*h)-1)>>5)) mask.resize(1+((bit(w*h)-1)>>5));
            queue[k].clear();
            queue[k].push_back(seed[k]);
            mask[seed[k]>>5]|=bit(seed[k]&31);
        }
        bool hit=false;
        while(!hit && head[0]<queue[0].size() && head[1]<queue[1].size()) {
            int k=(queue[0].size()-head[0] > queue[1].size()-head[1]);
            Bits here=queue[k][head[k]++];
            for(Port p:inputs[k]) {
                Bits s=here;
                Port back;
                edges++;
                if(!advance(p,s,back)) continue;
                // Audit the orientation, turn and entrance conventions on every
                // successful excursion, even those returning to a known board.
                bool found=false;
                for(Port r:inputs[1-k]) if(r.cell==back.cell && r.dir==back.dir) found=true;
                require(found);
                Bits restored=s;
                Port again;
                require(advance(back,restored,again) && restored==here &&
                        again.cell==p.cell && again.dir==p.dir);
                if(seen[1-k][s>>5]&bit(s&31)) { hit=true; break; }
                if(!(seen[k][s>>5]&bit(s&31))) {
                    seen[k][s>>5]|=bit(s&31);
                    queue[k].push_back(s);
                }
            }
        }
        max_seen=max<Count>(max_seen,queue[0].size()+queue[1].size());
        for(int k=0;k<2;k++) for(Bits s:queue[k]) seen[k][s>>5]=0;
        return hit;
    }
};
bool possible(Query q) {
    if(q.start==q.end) return true;
    auto it=cache.find(q);
    if(it!=cache.end()) return it->second;
    searches++;
    bool hit=Board(q).reachable();
    cache.emplace(q,hit);
    return hit;
}

constexpr int inf=10000;
struct Line {
    int lo=inf, hi=-inf, leftSign=0, rightSign=0;
    int n=0,m=0;
    array<int,3> initial{};
    array<int,8> final{};
};
struct Band {
    int id,h,maxX=0;
    array<vector<int>,5> fixed;
    array<array<vector<Line>,4>,5> opt;
    array<int,5> L{},R{};
    array<const Line*,5> chosen{};
    array<Count,5> checked{}, passed{};
    Count fat[3]={}, survivors=0;
    explicit Band(int index,int height):id(index),h(height) {
        require(h==4||h==5);
        for(int z=0;z<h;z++) {
            int n; require(bool(cin>>n) && n>=0 && n<=8);
            for(int j=0;j<n;j++) {
                int x; require(bool(cin>>x) && x>=24 && x<=500 && (!j || x>fixed[z].back()));
                fixed[z].push_back(x);
                maxX=max(maxX,x+24);
            }
        }
        require(maxX>0);
    }
    void addLine(int z,Line line) {
        // Sorted merge, ignoring the unchanged intersection for extrema only.
        int i=0,j=0,total=0;
        while(i<line.n || j<line.m) {
            int a=i==line.n?inf:line.initial[i];
            int b=j==line.m?inf:line.final[j];
            if(a<=b) i++;
            if(b<=a) j++;
            if(a==b) continue;
            int x=min(a,b);
            int sign=((x+z)%2==0?1:-1)*(b<a?1:-1);
            if(line.lo==inf) {line.lo=x;line.leftSign=sign;}
            line.hi=x;line.rightSign=sign;
            total+=sign;
            if(z==0 && total<0) return;
        }
        if(total%4 || (z==0 && (line.lo==inf || total!=0))) return;
        opt[z][line.n].push_back(line);
    }
    void chooseInitial(int z,Line &line,int from) {
        for(Bits subset=0;subset<bit(int(fixed[z].size()));subset++) {
            line.m=0;
            for(size_t i=0;i<fixed[z].size();i++)
                if(subset&bit(int(i))) line.final[line.m++]=fixed[z][i];
            addLine(z,line);
        }
        if(line.n==h-2) return;
        for(int x=from;x<=maxX;x++) {
            line.initial[line.n++]=x;
            chooseInitial(z,line,x+1);
            line.n--;
        }
    }
    bool window(int top,int bottom,int side,int width) {
        int anchor=side?R[bottom]:L[bottom];
        // The entire closed vertical side is beyond the read interval of
        // every row of the window. Certify the full top edge independently.
        if(top>0) width=min(width,side?anchor-R[top-1]:L[top-1]-anchor);
        if(width<=0) return true;
        int x0=side?anchor-width+1:anchor;
        int height=bottom-top+1;
        Query q{width,height,side,(x0+top+100)&1,0,0,0};
        for(int z=top;z<=bottom;z++) {
            int a=max(L[z],x0), b=min(R[z],x0+width-1);
            if(a>b) continue;
            int shift=width*(z-top)-x0;
            q.area|=(bit(b-a+1)-1)<<(a+shift);
            auto &r=*chosen[z];
            for(int j=0;j<r.n;j++)
                if(a<=r.initial[j] && r.initial[j]<=b) q.start|=bit(r.initial[j]+shift);
            for(int j=0;j<r.m;j++)
                if(a<=r.final[j] && r.final[j]<=b) q.end|=bit(r.final[j]+shift);
        }
        return possible(q);
    }
    bool prefix(int z) {
        if(z==0) return true;
        for(int top=0;top<=z;top++) for(int side=0;side<2;side++)
            if(!window(top,z,side,4)) return false;
        return true;
    }
    void dfs(int z,int budget) {
        if(z==h) {
            for(int width=5;width<=7;width++) {
                fat[width-5]++;
                for(int side=0;side<2;side++) if(!window(0,3,side,width)) return;
            }
            survivors++;
            return;
        }
        int oldL=z?L[z-1]:inf, oldR=z?R[z-1]:-inf;
        for(int n=0;n<=budget;n++) for(const Line &r:opt[z][n]) {
            if((r.lo<oldL && r.leftSign!=1) || (r.hi>oldR && r.rightSign!=-1)) continue;
            chosen[z]=&r;
            L[z]=min(r.lo,oldL); R[z]=max(r.hi,oldR);
            checked[z]++;
            if(prefix(z)) {
                passed[z]++;
                dfs(z+1,budget-n);
            }
        }
    }
    void run() {
        for(int z=0;z<h;z++) {
            Line line;
            chooseInitial(z,line,0);
        }
        dfs(0,h-2);
        cout << "id " << id << " h " << h << " prefix";
        for(int z=0;z<h;z++) cout << ' ' << checked[z] << '/' << passed[z];
        cout << " wide " << fat[0] << ' ' << fat[1] << ' ' << fat[2] << " survivors " << survivors << endl;
        require(survivors==0);
    }
};
int main(){
    int id,h,n=0;
    while(cin>>id>>h) {
        require(id==++n);
        Band(id,h).run();
    }
    require(n>0 && cin.eof());
    cout << "bands " << n << " searches " << searches << " directed trials " << edges
         << " most states " << max_seen << " longest trial " << max_steps << endl;
}
