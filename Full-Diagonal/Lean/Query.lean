import Classify
open Earlier.FullDiagonal

def main (args : List String) : IO Unit := do
 IO.println "x,outcome,onset,dx,dy"
 for arg in args do
   let some x := arg.toInt? | throw (IO.userError "Expected a signed decimal integer.")
   match classify x with
   | none => IO.println s!"{x},coverage,,,"
   | some (t,dx,dy) => IO.println s!"{x},highway,{t},{dx},{dy}"
