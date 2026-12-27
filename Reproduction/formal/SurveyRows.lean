-- SPDX-License-Identifier: MIT
import EverySquare

/- Optional export of the 88 formal witnesses for comparison with the CSV
   files. The main proof makes no use of this program or the external tables. -/
open Ant

def main : IO Unit := do
  IO.println "x,y,first_read,old_duration,new_duration"
  for z in finiteCases do
    let p := z.1.ray.mark z.2
    IO.println s!"{p.1},{p.2},{z.1.ray.time z.2},{z.1.old},{z.1.len}"
