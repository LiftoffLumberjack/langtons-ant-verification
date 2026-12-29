import Optimal
/-! Command-line front end. One R/L recording per file. The imported
readClock and identifyTurns functions receive only the raw turn list. -/
open Earlier.Readout
def main (args : List String) : IO Unit := do
 for file in args do
   let turns := (← IO.FS.readFile file).toList.filter (fun c => !c.isWhitespace)
   unless turns.all (fun c => c == 'L' || c == 'R') do
     throw (IO.userError "Use only uppercase R and L with optional whitespace.")
   let tape := turns.map (· == 'L')
   let short := readClock tape
   let long := identifyTurns tape
   match short with
   | some (n,cut) => IO.print s!"{n},{cut},"
   | none => IO.print "?,?," 
   match long with
   | some n => IO.println s!"{n}"
   | none => IO.println "?"
