"""Render exact sample visit counts from the verified tables. Run from the package root."""
import re
from pathlib import Path
def counts(tag,z):
    a,b=Path('Data'+tag+'.lean').read_text().split('def keyData')
    def rows(data):
        return ';'.join(re.findall(r'^  "([0-9,:;-]+)"',data,re.M)).split(';')
    tiles=rows(a)
    keys={tuple(row[:-1]):row[-1] for s in rows(b) for row in [list(map(int,s.split(',')))]}
    def get(x,y):
        X,Y=x//4,y//4
        key=tuple(max(-m,min(m,k)) for k,m in zip((X,Y,X+Y,X-Y,X-z,Y-z,-X-z,-Y-z),[6]*4+[13]*4))
        s=tiles[keys[key]].split(':')[x%4*4+y%4]
        assert len(s.split(','))%7==0
        return len(s.split(','))//7
    return get
out=['<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="810" viewBox="0 0 1100 810" font-family="Helvetica,Arial,sans-serif" fill="#162e46">',
     '<title>How to distinguish the first two interlaced walks</title>',
     '<rect width="1100" height="810" fill="#fafaf7"/>']
def label(x,y,txt,size=18,col='#162e46',wt=400,anchor='start'):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" font-weight="{wt}" text-anchor="{anchor}">{txt}</text>')
def line(x,y,u,v,col):
    out.append(f'<path d="M{x} {y} L{u} {v}" stroke="{col}" stroke-width="1.6"/>')
label(54,50,'LANGTON’S ANT    /    16 BLACK SQUARES',15,'#47647d',700)
label(54,100,'Where the ant visits exactly nine times',38,wt=700)
label(54,138,'Each dot marks one such square. Both panels show the same part of the grid, far north of the start.',19)
for tag,z,end,top,color,title in [('Even',14,35,242,'#066b69','Original   /   n = 9'),('Odd',15,37,525,'#a34124','Twin   /   n = 10')]:
    get=counts(tag,z)
    def xpos(x):return 120+(x+7)*18
    def ypos(y):return top+(211-y)*16
    pts=[(x,y) for x in range(-7,42) for y in range(200,212) if get(x,y)==9]
    assert min(x for x,y in pts)==-3 and max(x for x,y in pts)==end
    label(54,top-51,title,22,color,700)
    a,b=xpos(-3),xpos(end)
    line(a,top-24,b,top-24,color)
    for u in [a,b]:
        line(u,top-31,u,top-16,color)
        line(u,top-9,u,top+186,'#aebdc6')
    label((a+b)/2,top-35,str(end+3)+' units',20,color,700,'middle')
    for y in range(200,212):
        if y in (200,211): label(95,ypos(y)+5,str(y),15,'#47647d',400,'end')
        for x in range(-7,42):
            hit=(x,y) in pts
            fill=color if hit else '#d7dfe4'
            out.append(f'<circle cx="{xpos(x)}" cy="{ypos(y)}" r="{6 if hit else 1.9}" fill="{fill}"/>')
    for x in (-3,end):label(xpos(x),top+211,f'x = {x}',17,color,700,'middle')
    print(tag,pts)
label(54,785,'The separation grows by two with each index. Counts come from the verified visit tables for rows 200–211.',17,'#47647d')
out.append('</svg>')
Path('Columns.svg').write_text('\n'.join(out)+'\n')
