# Replay the readable files without extracting or downloading archives.
from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
import csv, io, subprocess, sys
if not __debug__: raise SystemExit("Enable assertions")
root=Path(__file__).resolve().parent
for line in (root/"SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    assert sha256((root/name).read_bytes()).hexdigest()==digest,name
def get(name):
    return (root/name).read_bytes()
sweep=root/"Ant-Review"/"Sweep"
tmp=TemporaryDirectory()
out=Path(tmp.name)
def run(*args):
    return subprocess.run(args, cwd=sweep, stdout=subprocess.PIPE,
                          check=True, text=True).stdout
run(sys.executable, "-B", "exceptions.py")
proof = run(sys.executable, "-B", "FirstReads.py")
assert proof.splitlines()==(sweep / "first-reads.txt").read_text().splitlines()
print(run(sys.executable, "-B", "-c", """
import FirstReads as f
assert f.index[11,0,10] == (-1,-24,0,-4,4,0,4,1,0)
assert f.first(11,0,10,1,1,32,1,0) == (True,127,-280,4,-4)
print("PASS first read")
"""))
s = (sweep / "Half.cpp").read_text()
for old_text,new_text in [
    ("n>=289", "n>=271"),
    ("setup(491)", "setup(473)"),
    ("for(int k:{145,147})", "for(int k:{127,129})"),
    ("hi=k;", "hi=k; B=(k==127 ? 55 : 60);")
]:
    assert s.count(old_text) == 1
    s = s.replace(old_text,new_text)
(out / "Half124.cpp").write_text(s)
run("c++","-O3","-std=c++17",str(out / "Half124.cpp"),"-o",str(out / "half124"))
receipt = run(str(out / "half124"))
assert receipt.splitlines() == [
    "lo hi onset addedL addedH x y heading stop tie",
    "144 127 1811577 18488 22344 -1123 123 0 1817424 55",
    "144 129 1822749 18488 22344 -1131 123 0 1828624 60",
    "PASS"
]
(out / "certificate.txt").write_text(receipt)
print(receipt)

def rows(name):
    return list(csv.DictReader(io.StringIO(get(name).decode())))
original = rows("remaining.csv")
before = rows("tails.csv")
ids = {6925+2*j for j in range(9)}
def row(r):
    return int(r["source_row"])
def fields(r):
    return tuple(int(r[k]) for k in ("family","x","y","dx","dy"))
assert len(original)==8721 and len(before)==46614
mult = Counter(map(row,before))
assert len(mult)==8423
for j in range(9):
    i = 6925+2*j
    assert fields(original[i-1])==(124,563,-1096-8*j,4,-4)
    assert mult[i]==1
    r, = [r for r in before if row(r)==i]
    assert fields(r)==(124,591,-1124-8*j,16,-16)
    assert int(r["removed_prefix"])==1
    # H=127+2j. Both the base and the direction agree identically.
    H=127+2*j
    assert (4*148-1,-4*(148+H)-24)==fields(r)[1:3]
    assert (4*4,-4*4)==fields(r)[3:]
after=[r for r in before if row(r) not in ids]
family=[r for r in after if r["family"]=="124"]
assert (len(after),len(set(map(row,after))))==(46605,8414)
assert (len(family),len(set(map(row,family))))==(716,186)
with (out / "tails-after-124.csv").open("w",newline="") as f:
    writer=csv.DictWriter(f,fieldnames=list(before[0]))
    writer.writeheader()
    writer.writerows(after)
print("PASS 9 rows closed, 8414 rows and 46605 tails remain")

for name in ["certificate.txt","Half124.cpp","tails-after-124.csv"]:
    assert (out/name).read_bytes()==get(name),name
run("c++","-O3","-std=c++17",str(root/"direct124.cpp"),"-o",str(out/"direct124"))
assert run(str(out/"direct124")).splitlines()==get("direct124.csv").decode().splitlines()
print("PASS direct replay of 36 placements")
tmp.cleanup()
