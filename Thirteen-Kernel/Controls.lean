import Thirteen.Data

/-! Negative controls. These are tests of the checker, never hypotheses in the proof.
Deleting the origin row removes the start. Shifting its second event forward
by one tick leaves the start intact but spoils a local link. -/
namespace Controls
open Ant
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private def editOrigin (edit : List Stamp → List Stamp) : Atlas := fun k i =>
  if k = key 0 0 ∧ i = 0 then edit (atlas k i) else atlas k i

private def broken : Atlas := editOrigin fun l =>
  match l with
  | a :: b :: rest => a :: {b with k := b.k + 1} :: rest
  | _ => l

example : initial (editOrigin fun _ => []) = false := by decide +kernel
example : initial broken = true := by decide +kernel
example : siteTest atlas (L.const 0) (L.const 0) = true := by decide +kernel
example : siteTest broken (L.const 0) (L.const 0) = false := by decide +kernel
end Controls
