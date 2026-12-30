import GraphData
/-!
A finite proof for the projected graph. Vertex numbers use labels.csv.
Each edge is oriented from the lower to the higher rank. A candidate
clique is listed in strictly increasing rank order.
-/
namespace Multiple
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def row (a : Nat) : Row := ((blocks[a / 32]?).getD [])[a % 32]?.getD []
def up (a : Nat) := (row a).map Prod.fst
def phases (a b : Nat) : List Nat := ((row a).lookup b).getD []

def Triple (a b c : Nat) : Prop :=
  a < b ∧ b < c ∧ c < 849 ∧ b ∈ up a ∧ c ∈ up a ∧ c ∈ up b

def Four (a b c d : Nat) : Prop :=
  Triple a b c ∧ c < d ∧ d < 849 ∧ d ∈ up a ∧ d ∈ up b ∧ d ∈ up c

def triples : List (Nat × Nat × Nat) :=
  (List.range 849).flatMap fun a =>
    (up a).flatMap fun b =>
      ((up a).filter fun c =>
        decide (a < b ∧ b < c ∧ c < 849) && (up b).contains c).map fun c => (a,b,c)

theorem triples_spec (a b c : Nat) : (a,b,c) ∈ triples ↔ Triple a b c := by
  simp only [triples,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,Prod.mk.injEq]
  constructor
  · rintro ⟨x,_,y,hy,z,⟨hxz,h,hyz⟩,rfl,rfl,rfl⟩
    exact ⟨h.1,h.2.1,h.2.2,hy,hxz,hyz⟩
  · rintro ⟨hab,hbc,hc,h1,h2,h3⟩
    exact ⟨a,by omega,b,h1,c,⟨h2,⟨hab,hbc,hc⟩,h3⟩,rfl,rfl,rfl⟩

def fours : List (Nat × Nat × Nat × Nat) :=
  triples.flatMap fun (a,b,c) =>
    ((up a).filter fun d => decide (c < d ∧ d < 849) &&
        (up b).contains d && (up c).contains d).map fun d => (a,b,c,d)

theorem fours_spec (a b c d : Nat) : (a,b,c,d) ∈ fours ↔ Four a b c d := by
  unfold fours
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y,z⟩,ht,hm⟩
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,
      decide_eq_true_eq,List.contains_iff_mem,Prod.mk.injEq] at hm
    rcases hm with ⟨w,⟨hw,⟨⟨⟨hl,hu⟩,hy⟩,hz⟩⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨(triples_spec ..).mp ht,hl,hu,hw,hy,hz⟩
  · rintro ⟨ht,hl,hu,h1,h2,h3⟩
    refine ⟨(a,b,c),(triples_spec ..).mpr ht,?_⟩
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,
      decide_eq_true_eq,List.contains_iff_mem,Prod.mk.injEq]
    exact ⟨d,⟨h1,⟨⟨⟨hl,hu⟩,h2⟩,h3⟩⟩,True.intro,True.intro,True.intro,rfl⟩

/-- Pair phases are absolute residues. Simultaneous equality with a
common pivot is equivalent to equality of all three poses. -/
def together (a b c : Nat) := (phases a b).filter fun t => (phases a c).contains t

theorem together_spec (a b c t : Nat) :
    t ∈ together a b c ↔ t ∈ phases a b ∧ t ∈ phases a c := by
  simp [together]

def joint := triples.filter fun (a,b,c) => !(together a b c).isEmpty

def certificate : Bool :=
  triples.length == 55 &&
  triples.all (fun (a,b,c) => !(collapsed.contains a || collapsed.contains b || collapsed.contains c)) &&
  fours == [(802,803,804,805)] &&
  joint.map (fun (a,b,c) => (a,b,c,together a b c)) ==
    [(633,634,635,[55]), (661,662,663,[2]), (673,674,676,[60]),
     (735,738,739,[16]), (737,738,739,[26,27]), (801,810,812,[27]),
     (802,804,805,[60]), (803,804,805,[93]), (808,810,812,[43,44])] &&
  (((phases 802 803).filter fun i => (phases 802 804).contains i).filter fun i =>
     (phases 802 805).contains i).isEmpty

theorem checked : certificate = true := by decide +kernel

theorem only_four (a b c d : Nat) :
    Four a b c d ↔ a=802 ∧ b=803 ∧ c=804 ∧ d=805 := by
  have h := checked
  simp only [certificate,Bool.and_eq_true,beq_iff_eq] at h
  rw [← fours_spec, h.1.1.2]
  simp

theorem no_five (a b c d e : Nat)
    (h : Four a b c d) (j : Four a b c e) (hlt : d < e) : False := by
  have h1 := (only_four ..).mp h
  have h2 := (only_four ..).mp j
  omega

theorem distinct_triples : triples.eraseDups = triples := by decide +kernel

theorem finite_only (a b c : Nat) (ht : Triple a b c) :
    a ∉ collapsed ∧ b ∉ collapsed ∧ c ∉ collapsed := by
  have h := checked
  simp only [certificate,Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.1.1.1.2 (a,b,c) ((triples_spec ..).mpr ht)
  simpa [and_assoc] using he

theorem joint_spec (a b c : Nat) :
    (a,b,c) ∈ joint ↔ Triple a b c ∧ together a b c ≠ [] := by
  simp [joint,triples_spec]

theorem recurrent_count :
    (triples.map (fun (a,b,c) => (together a b c).length)).count 0 = 46 ∧
    (triples.map (fun (a,b,c) => (together a b c).length)).count 1 = 7 ∧
    (triples.map (fun (a,b,c) => (together a b c).length)).count 2 = 2 := by
  decide +kernel

theorem no_simultaneous_four (a b c d t : Nat)
    (h : Four a b c d) (x : t ∈ phases a b) (y : t ∈ phases a c)
    (z : t ∈ phases a d) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (only_four ..).mp h
  have e := checked
  simp only [certificate,Bool.and_eq_true] at e
  have hm : t ∈ (((phases 802 803).filter fun i => (phases 802 804).contains i).filter fun i =>
     (phases 802 805).contains i) := by simp only [List.mem_filter,List.contains_iff_mem]; exact ⟨⟨x,y⟩,z⟩
  rw [List.isEmpty_iff.mp e.2] at hm
  exact List.not_mem_nil hm

end Multiple
#print axioms Multiple.triples_spec
#print axioms Multiple.checked
#print axioms Multiple.distinct_triples
#print axioms Multiple.finite_only
#print axioms Multiple.recurrent_count
#print axioms Multiple.joint_spec
#print axioms Multiple.only_four
#print axioms Multiple.no_five
#print axioms Multiple.no_simultaneous_four
