from select_points import rows,samples
a=samples()
files=list(rows("progressions.csv"))
unbounded={r[0] for r in files if r[-1]=="inf"}
out=set(a['first_open'])
for i,f,x,y,u,v,n in files:
    if i not in unbounded:
        out.update((int(x)+int(u)*j,int(y)+int(v)*j) for j in range(int(n)))
for x,y in sorted(out):print(x,y)
