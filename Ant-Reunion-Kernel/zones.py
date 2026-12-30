from pathlib import Path
import re
def zone(root):
 s=(root/'Cert1/Common.lean').read_text()
 part=s[s.index('def zoneLoop'):s.index('/-- Also check Clear')].replace('def zoneLoop','def part (q : Z)').replace('zoneLoop ox oy last rem','part q ox oy last rem').replace('| 0, _, _, _, _, _, _, _, _ => true','| 0, t, x, y, d, g, w, a, b => q.hit t x y d g w a b')
 c=(root/'Checkpoints.lean').read_text()
 comp=c[c.index('private theorem compose'):c.index('def beginFrame')].replace('private theorem compose','theorem composeClear')
 (root/'ZonesFast.lean').write_text('''import Cert1.Common
import Checkpoints
namespace Fast
open AntSurgery AntSurgery.Grid Cert1 Reunion
set_option maxHeartbeats 0
set_option maxRecDepth 30000

structure Z where
  t : Nat
  x : Nat
  y : Nat
  d : Nat
  g : Nat
  w : Nat
  a : Nat
  b : Nat

def Z.hit (q : Z) (t x y d g w a b : Nat) :=
  Nat.beq t q.t && Nat.beq x q.x && Nat.beq y q.y && Nat.beq d q.d &&
  Nat.beq g q.g && Nat.beq w q.w && Nat.beq a q.a && Nat.beq b q.b

'''+part+'''
theorem zpush (ox oy l m n : Nat) (q : Z)
    (t x y d g w a b : Nat)
    (ok : part q ox oy l m t x y d g w a b = true)
    (rest : zoneLoop ox oy l n q.t q.x q.y q.d q.g q.w q.a q.b = true) :
    zoneLoop ox oy l (n+m) t x y d g w a b = true := by
  induction m generalizing t x y d g w a b with
  | zero =>
    simp only [part,Z.hit,Bool.and_eq_true,Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
    exact rest
  | succ m ih =>
    rw [Nat.add_succ,zoneLoop]
    rw [part] at ok
    simp only [Bool.cond_false_right, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,ok.2.1,ih _ _ _ _ _ _ _ _ ok.2.2⟩

def zp (ox oy l m : Nat) (p q : Z) :=
  part q ox oy l m p.t p.x p.y p.d p.g p.w p.a p.b

def zs (ox oy l n : Nat) (q : Z) :=
  zoneLoop ox oy l n q.t q.x q.y q.d q.g q.w q.a q.b = true

theorem zjoin (ox oy l m n : Nat) (p q : Z) (h : zp ox oy l m p q = true)
    (endp : zs ox oy l n q) : zs ox oy l (n+m) p :=
  zpush ox oy l m n q _ _ _ _ _ _ _ _ h endp

'''+comp+'''
def clear (s : Example) (h : Fin 4) (n : Nat) (p : Frame) :=
  far (fun _ _ => true) n (fun x y d g => clearLoop s.recd.x0 s.recd.y0 h 104 x y d g)
    p.x p.y p.d p.g = true

theorem cjoin (s : Example) (h : Fin 4) (m n : Nat) (p q : Frame)
    (ok : segment s m p q = true) (endp : clear s h n q) : clear s h (n+m) p :=
  composeClear (q:=q) (c:=ceiling s) (c':=fun _ _ => true)
    (fun _ _ _ => rfl) n (fun x y d g => clearLoop s.recd.x0 s.recd.y0 h 104 x y d g)
    endp m _ _ _ _ ok
end Fast
''')
if __name__=='__main__':zone(Path('pure'))
