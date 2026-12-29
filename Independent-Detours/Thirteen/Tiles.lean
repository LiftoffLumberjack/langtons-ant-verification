import Thirteen.Data
namespace Ant
def tile (a b : Nat) (sx sy swap : Bool) :=
 (List.range 4).all fun i => (List.range 4).all fun j =>
 let g := grid a b sx sy swap i j
 siteTest atlas g.1 g.2

def block (a b : Nat) :=
 [true,false].all fun sx => [true,false].all fun sy => [true,false].all fun swap =>
 tile a b sx sy swap

def strip (a : Nat) := (List.range 9).all (block a)

theorem two {f : Bool → Bool} (x : f true = true) (y : f false = true) :
    [true,false].all f = true := by simp [x,y]

theorem nine {f : Nat → Bool}
    (a : f 0 = true) (b : f 1 = true) (c : f 2 = true) (d : f 3 = true) (e : f 4 = true)
    (g : f 5 = true) (h : f 6 = true) (i : f 7 = true) (j : f 8 = true) :
    (List.range 9).all f = true := by
  rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by rfl]
  simp [a,b,c,d,e,g,h,i,j]

end Ant
