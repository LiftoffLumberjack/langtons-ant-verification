-- SPDX-License-Identifier: MIT
import EverySquare

/- Direct statements of Theorems 1–5, the twelve-read corollary, and 88
   witnesses. This file reuses the original proof. No claim about the
   rest of the survey or the lower bound in Proposition 6 is included. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

namespace Paper
open Ant

/-- Read the unaltered board up to and including arrival, then turn differently. -/
def Contact (m : Pt) (T : Nat) : Prop :=
  seed m = false ∧ (∀ t ≤ T, run (addMark m) t = run seed t) ∧
  (∀ t < T, (run seed t).p ≠ m) ∧ (run seed T).p = m ∧
  readAt (addMark m) T ≠ readAt seed T

/-- Table 1. A full statement of drift, sharp onset, least period and density. -/
def Escape (m v : Pt) (T : Nat) : Prop :=
  Contact m T ∧
  (∀ t ≥ T+174,
    (run (addMark m) (t+104)).p = plus (run (addMark m) t).p v ∧
    (run (addMark m) (t+104)).d = (run (addMark m) t).d ∧
    readAt (addMark m) (t+104) = readAt (addMark m) t) ∧
  (∀ s u : Nat, 0 < u → (∀ t ≥ s, readAt (addMark m) (t+u) = readAt (addMark m) t) →
    T+174 ≤ s ∧ 104 ≤ u) ∧ ZeroDensity (addMark m)

/-- Table 2. The future positions, headings and read colors agree at equal offsets. -/
def DetourClaim (m : Pt) (T a b : Nat) : Prop :=
  Contact m T ∧ (∀ p, ∃ t, (run (addMark m) t).p = p) ∧
  ∀ i : Nat, (run seed (T+a+i)).p = (run (addMark m) (T+b+i)).p ∧
    (run seed (T+a+i)).d = (run (addMark m) (T+b+i)).d ∧
    readAt seed (T+a+i) = readAt (addMark m) (T+b+i)

private theorem escape_of {m v : Pt} {T : Nat} (h : Ant.Control m v T)
    (drift : v.1 = 2 ∨ v.1 = -2) : Escape m v T :=
  ⟨⟨h.white,h.agree,h.missed,h.hit,h.changed⟩,h.highway,h.optimal,h.sparse drift⟩

private theorem detour_of (D : Ant.Detour) (k : Nat) (mem : D ∈ alternatives) :
    DetourClaim (D.ray.mark k) (D.ray.time k) D.old D.len := by
  have r := detour_sound D (List.all_eq_true.mp all_eight D mem) k
  have h := r.route
  have e : (run seed (D.ray.time k)).p = D.ray.mark k := by
    obtain ⟨a,ha,ht,_⟩ := h.first.2.2
    exact ((correctness.fits _).unique _ a ha ht).1.symm
  refine ⟨⟨h.first.1,fun t ht => (h.agree t ht).1,?_,e,?_⟩,r.joined.covers,?_⟩
  · intro t ht eq
    have g := (h.agree (t+1) ht).2
    change (run seed t).hits (D.ray.mark k) + (if (run seed t).p = D.ray.mark k then 1 else 0) = 0 at g
    rw [if_pos eq] at g
    omega
  · obtain ⟨g,z⟩ := h.agree (D.ray.time k) (Nat.le_refl _)
    change run (addMark (D.ray.mark k)) (D.ray.time k) = _ at g
    unfold readAt State.read
    rw [g,e,z,h.first.1]
    simp [ink,addMark]
  · intro i
    have pair := r.joined.tailEq i
    refine ⟨pair.1,pair.2.1,?_⟩
    have color := pair.2.2 _ ⟨i,rfl⟩
    change shade seed _ (run seed _).p = shade (addMark (D.ray.mark k)) _ (run (addMark (D.ray.mark k)) _).p
    rw [color,pair.1]
    rfl

theorem coverage :
    marks.length = 15 ∧ marks.Nodup ∧
    ∀ p : Pt, (∃ t, (run seed t).p = p) ∧
      ∃ k : Nat, 1 ≤ k ∧ (if p = (0,0) then k = 13 else k ≤ 12) ∧
      ∃ T : Nat, ∀ t ≥ T, (run seed t).hits p = k :=
  ⟨fifteen.1,fifteen.2,fun p => ⟨every_square p,exact_visits p⟩⟩

theorem go_northeast (k : Nat) :
    Escape (8+(k:Int)*(4), 13+(k:Int)*(4)) (2,2) (256*k*k+1944*k+3283) :=
  escape_of (Ant.northeast k) (by decide)

theorem go_northwest (k : Nat) :
    Escape (-14+(k:Int)*(-4), 6+(k:Int)*(4)) (-2,2) (256*k*k+2008*k+3480) :=
  escape_of (Ant.northwest k) (by decide)

theorem go_southeast (k : Nat) :
    Escape (13+(k:Int)*(4), -7+(k:Int)*(-4)) (2,-2) (256*k*k+1624*k+2130) :=
  escape_of (Ant.southeast k) (by decide)

theorem go_southwest (k : Nat) :
    Escape (-5+(k:Int)*(-4), -16+(k:Int)*(-4)) (-2,-2) (256*k*k+1816*k+2797) :=
  escape_of (Ant.southwest k) (by decide)

theorem rejoin_1 (k : Nat) :
    DetourClaim (11+(k:Int)*(4), 5+(k:Int)*(4)) (256*k*k+1688*k+2210) 143 159 :=
  detour_of alt0 k (List.mem_cons_self ..)

theorem rejoin_2 (k : Nat) :
    DetourClaim (-6+(k:Int)*(-4), 9+(k:Int)*(4)) (256*k*k+1752*k+2455) 143 159 :=
  detour_of alt1 k (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem rejoin_3 (k : Nat) :
    DetourClaim (-12+(k:Int)*(-4), -12+(k:Int)*(-4)) (256*k*k+2072*k+3636) 143 159 :=
  detour_of alt2 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem rejoin_4 (k : Nat) :
    DetourClaim (9+(k:Int)*(4), -14+(k:Int)*(-4)) (256*k*k+1880*k+2921) 143 159 :=
  detour_of alt3 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem rejoin_5 (k : Nat) :
    DetourClaim (-12+(k:Int)*(-4), -2+(k:Int)*(0)) (256*k*k+2040*k+3528) 31 43 :=
  detour_of alt4 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

theorem rejoin_6 (k : Nat) :
    DetourClaim (-11+(k:Int)*(-4), -2+(k:Int)*(0)) (256*k*k+2040*k+3533) 49 21 :=
  detour_of alt5 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

theorem rejoin_7 (k : Nat) :
    DetourClaim (-1+(k:Int)*(0), -14+(k:Int)*(-4)) (256*k*k+1848*k+2813) 31 43 :=
  detour_of alt6 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))

theorem rejoin_8 (k : Nat) :
    DetourClaim (-1+(k:Int)*(0), -13+(k:Int)*(-4)) (256*k*k+1848*k+2818) 49 21 :=
  detour_of alt7 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))

theorem omissions (k : Nat) :
    ∃ black holes : List Pt, black.Nodup ∧ holes.Nodup ∧ holes.length = k ∧
      ∀ p, p ∈ holes ↔ ¬∃ t, (run (board black) t).p = p :=
  exactly_missed k

theorem atMostTwelve :
    ∃ black : List Pt, black.Nodup ∧ ∀ p : Pt,
      (∃ t, (run (board black) t).p = p) ∧ ∀ t, (run (board black) t).hits p ≤ 12 :=
  twelve

theorem initialCount (m : Nat) (_hm : 15 ≤ m) :
    ∃ black : List Pt, black.Nodup ∧ black.length = m ∧
      ∀ p, ∃ t, (run (board black) t).p = p :=
  exactly_black m _hm

theorem boxWitnesses :
    ∃ xs : List Pt, xs.Nodup ∧ xs.length = 88 ∧
      ∀ p ∈ xs, InBox 50 p ∧ seed p = false ∧ ∀ q, ∃ t, (run (addMark p) t).p = q :=
  ⟨points88,table88.1,table88.2.1,covered88⟩

end Paper

#print axioms Paper.coverage
#print axioms Paper.go_northeast
#print axioms Paper.go_northwest
#print axioms Paper.go_southeast
#print axioms Paper.go_southwest
#print axioms Paper.rejoin_1
#print axioms Paper.rejoin_2
#print axioms Paper.rejoin_3
#print axioms Paper.rejoin_4
#print axioms Paper.rejoin_5
#print axioms Paper.rejoin_6
#print axioms Paper.rejoin_7
#print axioms Paper.rejoin_8
#print axioms Paper.omissions
#print axioms Paper.atMostTwelve
#print axioms Paper.initialCount
#print axioms Paper.boxWitnesses
