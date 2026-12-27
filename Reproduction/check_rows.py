# SPDX-License-Identifier: MIT
"""Compare all 88 Lean witnesses to the survey and the separate detour table."""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def read_rows(path):
    with (ROOT / path).open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    keyed = {(int(r["x"]), int(r["y"])): r for r in rows}
    if len(rows) != len(keyed):
        raise ValueError("Duplicate position in " + path)
    return keyed

witness = read_rows("formal/witnesses.csv")
survey = read_rows("computational/survey.csv")
times = read_rows("computational/detour-times.csv")
if len(survey) != 10186 or len(witness) != 88:
    raise ValueError("Unexpected row count")
unresolved = {p for p, row in survey.items() if row["exit"] == "?"}
if set(witness) != unresolved or set(times) != unresolved:
    raise ValueError("Witness coordinate mismatch")
for point, row in witness.items():
    for field, table in [("first_read", survey), ("old_duration", times), ("new_duration", times)]:
        if row[field] != table[point][field]:
            raise ValueError(f"Mismatch at {point} for {field}")
print("Matched all 88 coordinates, contact times and both detour durations to the Lean witness export.")
