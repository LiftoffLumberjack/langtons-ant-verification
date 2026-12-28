#!/usr/bin/env python3
"""Optional comparison to the published 4.19.0 witness. This is not part of the proof."""
from pathlib import Path
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parent / "Thirteen"
EXPECTED = "dc55cc2e2dc02f20e3b7d1004fd10b9fce2daf509453d092b8107f8e3424809b"

def require(test, message):
    if not test:
        raise ValueError(message)

def unpack(v):
    fields = []
    while v > 1:
        for width in (24,16,16,16,16,3):
            v, x = divmod(v, 2**width)
            fields.append(x if width == 3 else x - 2**(width-1))
    require(v == 1, "missing row sentinel")
    require(6 <= len(fields) <= 72, "row outside the valid length range")
    return fields

def main(path):
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EXPECTED, "unexpected source revision")
    src = raw.decode()
    new = (ROOT / "Original.lean").read_text()
    core = (ROOT / "Core.lean").read_text()
    for pattern in (r'def marks .*', r'def seed .*'):
        require(re.findall(pattern, src) == re.findall(pattern, core) and re.search(pattern, core),
                "seed mismatch")
    print("PASS: published source SHA-256, marks and starting colour rule")
    names = re.findall(r'^theorem (\w+)', new, re.M)
    require(len(names) == 7, "expected seven original results")
    for name in names:
        def signature(s):
            return s.split("theorem "+name+" ",1)[1].split(":=",1)[0].strip()
        require(signature(src)==signature(new), name)
    print("PASS: original theorem statements", ", ".join(names))

    data = (ROOT / "Data.lean").read_text()
    blocks = {}
    for code, tree in re.findall(r'def block(\d+) \(i : Nat\) : Nat :=\n  (.*)', data):
        leaves = [unpack(int(t)) for t in re.findall(r'\b\d{20,}\b',tree)]
        require(len(leaves)==16,code)
        require(int(code) not in blocks, "duplicate key")
        blocks[int(code)] = leaves
    events = 0
    rows = 0
    for record in re.findall(r'"([-0-9,:]+)"', src):
        key, *lists = record.split(':')
        if not key or not lists:
            continue
        a,b,c,d = map(int, key.split(','))
        code = (a+6)*2197+(b+6)*169+(c+6)*13+d+6
        decoded = blocks.pop(code)
        require(len(lists)==16,key)
        for i, line in enumerate(lists):
            require(list(map(int, line.split(',')))==decoded[i], (key,i))
            events += len(decoded[i])//6
        rows += 1
    require(not blocks and rows==337, "unmatched rows")
    print(f"PASS: {rows} keys, {rows*16} lists, {events} event records decoded field by field")

if __name__ == "__main__":
    main(sys.argv[1])
