"""Use the 104-step sum of x-y to rule out every other interior row."""
import csv
from pathlib import Path
here=Path(__file__).resolve().parent
def rows(stem):
    with (here/(stem+'.csv')).open() as f:
        return [tuple(map(int,row.values())) for row in csv.DictReader(f)]
def target(b,e):
    return (e==27 and b>=34) or (e==21 and b>=58)
def candidate(row):
    b,e=row[:2]
    q,r=divmod(row[-1],416)
    m=b+e+q
    if not r and m>=59 and m%2:return m
    return None
def other():
    for row in rows('Finite667'):
        b,e=row[:2]
        m=candidate(row)
        if m and not target(b,e):yield b,e,m
def stream():
    return ''.join('%d %d %d\n'%item for item in other()).encode()
if __name__=='__main__':print(stream().decode(),end='')
