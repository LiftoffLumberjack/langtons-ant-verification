from pathlib import Path
s=Path('Annulus.cpp').read_text()
s=s[:s.index('int skip=')]+r"""
// Independent audit of Boersma's list. Phases 0 and 1 check the first 201 laps,
// phase 2 checks the family anchors, first steps and progression anchors.
bool exceptional(int p){
 if(unchanged(p))return true;
 for(auto z: {I(-7,-9),I(-5,-8),I(-4,10),I(1,12),I(3,1),I(5,-4),I(-5,2),I(-9,6),I(0,-9)})if(z==p)return true;
 return false;
}
int phase,part,parts;
int baseline(){
 int wanted=0,seen=0,ex=0,n=0,k=0;
 int p=O,h=0;
 for(auto &q:marks)master[I(q[0],q[1])]=1,used[I(q[0],q[1])]=1;
 if(phase==2){
   int x,y;
   while(scanf("%d%d",&x,&y)==2){
      check(abs(x)<=1450&&abs(y)<=1450&&!used[I(x,y)]);
      used[I(x,y)]=2; wanted++;
   }
   check(feof(stdin)&&wanted);
 }
 for(int t=0;t<48000000;t++){
   check(R(p)<Z-100);
   if(used[p]!=1 && p==I(10+4*k,8+4*k)){
     if(k==201 && phase!=2)break;
     k++;
   }
   if(used[p]!=1){
     bool need=phase==2 ? used[p]==2 : phase==0 ? R(p)>640 : R(p)<=640;
     used[p]=1;seen++;
     if(need){
       if(exceptional(p))ex++;
       else if(n++%parts==part)jobs.push_back({p,h,t});
       if(phase==2)wanted--;
     }
   }
   base.push_back(p);
   int c=master[p];master[p]^=1;
   h=(h+1+2*c)&3;p+=D[h];
   if(phase==2 && !wanted)break;
 }
 check(phase==2 ? !wanted : (seen==2683030&&k==201));
 check(!used[A]&&!used[B]);
 for(int a:base)master[a]^=1;
 fprintf(stderr,"phase %d shard %d/%d highways %d ex %d jobs %zu reads %zu\n",phase,part,parts,n,ex,jobs.size(),base.size());
 return n;
}
""" +s[s.index('struct Trial'):]
s=s[:s.index(' int lo=argc')]+r"""
 check(argc==4);
 phase=atoi(argv[1]);part=atoi(argv[2]);parts=atoi(argv[3]);check(phase>=0&&phase<=2&&part>=0&&part<parts);
 baseline();
"""+s[s.index(' for(int i=0;i<L;i++){',s.index('baseline(lo,hi);')):]
s=s.replace('l.elapsed<8000000','l.elapsed<30000000').replace('    steps+=l.elapsed;',r"""
    if(phase==2||!ok){
     int d=stepPos[i]-tail[24][i],dx=X(stepPos[i])-X(tail[24][i]),dy=Y(stepPos[i])-Y(tail[24][i]);
     int lo=100000,hi=-100000;
     for(int v=24;v<128;v++){
       int a=tail[v][i],b=(X(a)*dy-Y(a)*dx)/2;
       lo=min(lo,b);hi=max(hi,b);
     }
     printf("%d %d %d %d %d %d %d %d\n",X(q),Y(q),jobs[l.id].time,l.elapsed,dx,dy,lo,hi);
    }
    steps+=l.elapsed;""")
s=s[:s.index(' printf("annulus')]+r"""
 fprintf(stderr,"DONE %d %d %d %d %d %lld %d %.2f\n",phase,part,parts,done,miss,steps,longest,double(clock())/CLOCKS_PER_SEC);
 return miss!=0;
}
"""
s=s.replace('done%25000','done%5000')
Path('Audit.cpp').write_text(s)
