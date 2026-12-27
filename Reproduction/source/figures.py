# SPDX-License-Identifier: MIT
"""Regenerate the figure inputs with Python 3.9+ in the source folder."""
from pathlib import Path
from collections import Counter
import csv

root = Path(__file__).resolve().parent
rows = ['..#....','.......','..#....','...#...','....##.','...#.##',
        '#..##..','..##...','.......','..#....','.......','.#.....']
board = {(i-1,3-j) for j,r in enumerate(rows) for i,b in enumerate(r) if b=='#'}
assert len(board)==15
paths = []
for tag,extra in [('plain',set()),('marked',{(12,17)})]:
    ink=board|extra
    x,y,u,v=0,0,0,1
    path=[]
    for t in range(7000):
        path.append((x,y))
        if (x,y) in ink:
            u,v=-v,u
        else:
            u,v=v,-u
        ink.symmetric_difference_update({(x,y)})
        x,y=x+u,y+v
    paths.append(path)
    (root/(tag+'.csv')).write_text(''.join(f'{x},{y}\n' for x,y in path))
assert paths[0][:5484]==paths[1][:5484] and paths[1].index((12,17))==5483
assert paths[0][5484]!=paths[1][5484]
assert all((x+2,y+2)==paths[1][i+104] for i,(x,y) in enumerate(paths[1][:-104]) if i>=5657)
print('Plot extents:',[(min(p[j] for path in paths for p in path), max(p[j] for path in paths for p in path)) for j in [0,1]])
with open(root.parent/'computational/survey.csv') as f:
    records=list(csv.DictReader(f))
result={(int(r['x']),int(r['y'])):r['exit'] for r in records}
assert len(result)==len(records)==10186
assert set(result)=={(x,y) for x in range(-50,51) for y in range(-50,51)}-board
assert Counter(result.values())=={'NE':2317,'NW':2499,'SE':2220,'SW':3062,'?':88}
with open(root.parent/'computational/detour-times.csv') as f:
    timing=list(csv.DictReader(f))
assert {(int(r['x']),int(r['y'])) for r in timing}=={p for p in result if result[p]=='?'}
assert Counter(int(r['new_duration'])-int(r['old_duration']) for r in timing)=={16:45,12:21,-28:21,4:1}
(root/'map.csv').write_text(''.join(f'{x},{y},{["NE","NW","SE","SW","?"].index(outcome)}\n' for (x,y),outcome in sorted(result.items())))
print("Both comparison traces and all outcome cells checked.")

# Companion SVG versions for standard Markdown viewers. The PDF renderer
# independently plots the CSV files in Swift.
def start(w,h,title):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img">',
            f'<title>{title}</title>', '<rect width="100%" height="100%" fill="white"/>']
def label(x,y,t,side="start",style="normal"):
    return f'<text x="{x}" y="{y}" font-size="19" font-family="sans-serif" font-weight="{style}" text-anchor="{side}" fill="#112c3c">{t}</text>'
def save(fn, content):
    (root/(fn+'.svg')).write_text('\n'.join(content+['</svg>', '']), encoding='utf-8')

def graph(cells,colors,s,x0,y0):
    for index,color in enumerate(colors):
        path=''.join(f'M{x0+x*s} {y0-y*s}h{s}v{s}h-{s}Z' for (x,y),n in sorted(cells.items()) if n==index)
        yield f'<path fill="{color}" shape-rendering="crispEdges" d="{path}"/>'

a = start(1000,485,"First 7,000 reads with and without the extra black cell")
for i,walk in enumerate(paths):
    x0,y0 = 160+i*508,282
    a.append(f'<rect x="{i*508}" width="492" height="444" fill="#112c3c"/>')
    for v in range(-40, 61, 10):
        x = x0+3+v*6
        y = y0+3-v*6
        if i*508 < x < i*508+492:
            a.append(f'<path stroke="#30505f" d="M{x} 0v444"/>')
        if 0 < y < 444:
            a.append(f'<path stroke="#30505f" d="M{i*508} {y}h492"/>')
    cells={p:(0 if t<5483 else 1 if t<5657 else 2) for t,p in enumerate(walk)}
    a.extend(graph(cells,["#39b7ac","#ffe190","#ff9157"],6,x0,y0))
    if i:
        a.append(f'<circle cx="{x0+75}" cy="{y0-99}" r="12" fill="none" stroke="white" stroke-width="2"/>')
    x,y=walk[-1]
    a.append(f'<circle cx="{x0+x*6+3}" cy="{y0-y*6+3}" r="4.5" fill="white"/>')
    a.append(label(i*508,474,["A    Original 15 cells","B    With one added cell at (12, 17)"][i],style="bold"))
save("comparison",a)
a = start(914,562,"Outcomes for each added mark in the radius-50 box")
palette=["#224669","#54b8b9","#ab4a2e","#f3bc6c","#590e56","#ffffff"]
keys=["NE","NW","SE","SW","?"]
a.append('<rect x="49" y="14" width="507" height="507" fill="white" stroke="#a0b8b7"/>')
a.extend(graph({p:keys.index(v) for p,v in result.items()},palette,5,300,265))
for v in [-50,0,50]:
    a.append(label(39,274-v*5,str(v),"end"))
    a.append(label(303+v*5,548,str(v),"middle"))
a.extend([label(590,43,"Outcome",style="bold"),label(900,43,"Count","end","bold")])
counts=Counter(result.values())
for i,t in enumerate(["Northeast","Northwest","Southeast","Southwest","Full coverage","Initial black cells"]):
    y=105+i*64
    n=counts[keys[i]] if i<5 else len(board)
    a.extend([f'<rect x="590" y="{y-16}" width="20" height="20" fill="{palette[i]}" stroke="#a0b8b7"/>',
              label(622,y,t),label(900,y,f"{n:,}","end")])
a.extend([label(590,500,"Eligible locations",style="bold"),label(900,500,f"{len(result):,}","end","bold")])
save("survey",a)
