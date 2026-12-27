"""Read raw gap charts, make normal forms, then invoke test.cpp. No other project imports."""
import collections
import hashlib
import os
import pathlib
import subprocess
import sys
import tempfile

def require(ok):
    if not ok:
        raise ValueError("failed chart or normalization check")

def read_chart(file, name):
    raw = file.read_bytes()
    print(file.name, hashlib.sha256(raw).hexdigest())
    lines = raw.decode("ascii").splitlines()
    key, n, r = lines[0].split()
    n, r = int(n), int(r)
    require(name == key and len(lines) == n+r+2)
    nums = list(map(int, lines[1].split()))
    seeds = set(zip(nums[::2],nums[1::2]))
    require(len(seeds) == 9 and len(nums) == 18)
    finite = {tuple(map(int, s.split())) for s in lines[2:n+2]}
    rays = [tuple(map(int, s.split())) for s in lines[n+2:]]
    require(len(finite) == n)
    for x,y,u,v in rays:
        require(abs(u) == abs(v) == 4 and x*u>0 and y*v>0)
    # Confirm every line of interest is untouched by the first 400 reference reads.
    live = seeds.copy()
    x=y=u=0
    v=1
    radius = 0
    for _ in range(400):
        radius = max(radius,abs(x),abs(y))
        if (x,y) in live:
            u,v = -v,u
        else:
            u,v = v,-u
        live.symmetric_difference_update({(x,y)})
        x,y = x+u,y+v
    require(radius < 14)
    print("max read radius through read 399 =", radius)
    return seeds | finite, rays

def normal(rows, shift):
    # Absorb M and the rotation into the parity of the new abscissa.
    coords = sorted(set().union(*rows))
    require(coords)
    mapping = {coords[0]:24+((shift+coords[0])%2)}
    for a,b in zip(coords,coords[1:]):
        gap = b-a
        mapping[b] = mapping[a] + (gap if gap <= 24 else 32+gap%2)
    require(all((mapping[x]-shift-x)%2 == 0 for x in coords))
    return tuple(tuple(sorted(mapping[x] for x in row)) for row in rows)

def cases(name, fixed, rays):
    large = 5 + max(abs(t) for p in list(fixed)+[s[:2] for s in rays] for t in p)
    for direction in range(4):
        for h in (4,5):
            def get(m):
                rows = [set() for _ in range(h)]
                for x,y in fixed:
                    if 0 <= m-y < h:
                        rows[m-y].add(x)
                for x,y,u,v in rays:
                    for z,row in enumerate(rows):
                        k,r = divmod(m-z-y,v)
                        if k >= 0 and r == 0:
                            row.add(x+k*u)
                return rows
            for m in range(18, large+4):
                rows = get(m)
                pattern = normal(rows,m+direction)
                if m >= large:
                    # Every band point now belongs to an outward, ascending ray.
                    xs = set().union(*rows)
                    require(0 not in xs)
                    require(all(b-a>24 for a in xs for b in xs if a<0<b))
                    next_rows = get(m+4)
                    require(next_rows == [{x+(4 if x>0 else -4) for x in r} for r in rows])
                    require(normal(next_rows,m+4+direction) == pattern)
                yield (name,"NWSE"[direction],h,m,large,pattern)
        fixed = {(y,-x) for x,y in fixed}
        rays = [(y,-x,v,-u) for x,y,u,v in rays]

def main():
    directory = pathlib.Path(sys.argv[1])
    names = sys.argv[2:] or ["9f","9g"]
    registry = collections.OrderedDict()
    links = collections.defaultdict(list)
    for name in names:
        chart = read_chart(directory / (name+".dat"),name)
        for key,side,h,m,large,rows in cases(name,*chart):
            idx = registry.setdefault(rows,len(registry)+1)
            links[(key,side,h,large,idx)].append(m)
    for (key,side,h,large,idx),ms in links.items():
        print(key,side,"h",h,"id",idx,"M",",".join(str(m)+("+4k" if m>=large else "") for m in ms))
    specs = []
    for rows,idx in registry.items():
        print("pattern",idx,*rows)
        specs.append(" ".join(map(str,[idx,len(rows)] + [a for row in rows for a in (len(row),*row)])))
    print("canonical bands",len(specs),flush=True)
    with tempfile.TemporaryDirectory() as temp:
        exe = os.path.join(temp,"check")
        cmd = [os.getenv("CXX","c++"),"-std=c++17","-Wall","-Wextra","-pedantic","-O3",
               str(pathlib.Path(__file__).with_name("test.cpp")),"-o",exe]
        subprocess.run(cmd,check=True)
        subprocess.run([exe],input="\n".join(specs)+"\n",text=True,check=True)

if __name__ == "__main__":
    main()
