"""Fast local mirror of the diagonal classifier. Use Query.lean for the checked definition."""
from pathlib import Path
import csv, io, sys, zipfile

HERE = Path(__file__).resolve().parent
with (HERE / "scan.csv").open() as source:
    odd_table = {int(r["x"]): tuple(int(r[k]) for k in ("onset","dx","dy"))
                 for r in csv.DictReader(source)}
with zipfile.ZipFile(HERE.parent / "Ant-Integer-Diagonal.zip") as archive:
    raw = archive.read("Integer-Diagonal/onsets.csv").decode("utf-8")
even_table = {12-2*int(i): ((int(t),int(dx),int(dy)) if int(t) else None)
              for i,t,dx,dy,_ in csv.reader(io.StringIO(raw))}


def classify(x):
    """Return (first move, dx, dy) or None for coverage."""
    if x % 2:
        r = x % 4
        if x >= 57:
            if r == 3:
                return (16*x*x + 2023*x + 94114, -2, 2)
            return (16*x*x + 1983*x + 86764, -2, 2)
        if x <= -255 and r == 1:
            return (16*x*x - 456*x + 85973, -2, -2)
        if x <= -85 and r == 3:
            return (16*x*x + 34*x + 33575, -2, -2)
        return odd_table[x]
    if x >= 12 or -24 <= x <= -14 or x == 4:
        return None
    n = (x-12)//2
    if n >= -167:
        return even_table[x]
    if n % 2:
        return (16*x*x + 66*x + 33801, -2, -2)
    if n % 4 == 0:
        return (16*x*x - 401*x + 54476, -2, 2)
    return (16*x*x - 626*x + 42688, 2, 2)


def line(x):
    ans = classify(x)
    if ans is None:
        return f"{x},coverage,,,"
    return f"{x},highway,{ans[0]},{ans[1]},{ans[2]}"


if __name__ == "__main__":
    if not sys.argv[1:]:
        sys.exit("Provide integer coordinates, for example python3 tools/classify.py 12 13 -38")
    print("x,outcome,onset,dx,dy")
    for arg in sys.argv[1:]:
        print(line(int(arg)))
