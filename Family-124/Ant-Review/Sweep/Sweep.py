"""Exact finite checks for the word and row table in Jump.md."""
if not __debug__:
    raise SystemExit("Run without -O")

U = "NWNE"
A = "NWNENWNWSWSESWNENWNESWSESENWSWSESWNENWNES"
D = "WSESENWSWSWNESESWNEN"
F = "WSESENENESWNWNESWSENWNWNESWSWNESENWSWSWSENW"
directions = {"N": 1j, "E": 1, "S": -1j, "W": -1}

def verify(k):
    x = 2*k + 8
    p, heading = x + 1j, -1
    before, after = {}, {}

    def read(word, y0, y1):
        nonlocal p, heading
        for letter in word:
            assert y0 <= p.imag <= y1 and x-4 <= p.real <= x+1
            h = directions[letter]
            black = h == heading * 1j
            assert black or h == -heading * 1j
            before.setdefault(p, black)
            assert after.get(p, black) == black
            after[p] = not black
            p += h
            heading = h

    for j in range(k):
        assert p == x + (2*j+1)*1j
        read(U, 2*j+1, 2*j+3)
    assert p == x + (2*k+1)*1j
    read(A, 2*k, 2*k+5)
    for j in reversed(range(k)):
        assert p == x-2 + (2*j+4)*1j
        read(D, 2*j, 2*j+4)
    assert p == x-2 + 2j
    read(F, 0, 4)
    assert p == x-4+1j and heading == -1

    rows = [
        ("1001..", "0000.."),
        ("000000", "001001"),
        ("000010", "101001"),
        ("00001.", "11001."),
        ("00001.", "10110."),
    ] + [("00001.", "10000.")]*(2*k-4) + [
        (".1001.", ".0000."),
        (".0001.", ".0100."),
        (".1001.", ".1100."),
        (".1001.", ".0110."),
        (".011..", ".110.."),
    ]
    for h, d in enumerate([before, after]):
        assert d == {
            x-4+i+y*1j: c == "1"
            for y, pair in enumerate(rows)
            for i, c in enumerate(pair[h]) if c != "."
        }

for k in (2, 4, 6):
    verify(k)
print("Sweep word and table verified for k = 2, 4, 6")
