import Ant13

/-! First contact with the translated triple on the negative half-line.
Here `odd` names the parity of the negative index n. The translation
parameter u is unbounded. Agreement up to the contact time includes the
entire prior-read function and hence evaluates colors anywhere. -/
namespace Earlier.Thirteen
def index (odd : Bool) (u : Nat) : Int :=
 (if odd then -73 else -74) - 2*(u:Int)

def arg (u : Nat) : Args := ⟨u,0,by omega,by decide⟩

def clock (odd : Bool) : Q :=
 if odd then ⟨261174,16392,0,256,0,0⟩ else ⟨269386,16648,0,256,0,0⟩

def time (odd : Bool) (u : Nat) := ((clock odd).atP (arg u)).toNat

def coord (odd : Bool) (k : Int) : L := ⟨k+2*(index odd 0),-4,0⟩
@[simp] theorem coord_ev (odd : Bool) (u : Nat) (k : Int) :
    (coord odd k).atP (arg u) = k+2*(index odd u) := by
 simp [coord,L.atP,arg,index]
 omega

def late (odd : Bool) (j k : Int) :=
 let x := coord odd j
 let y := coord odd k
 stable x y && (forms atlas x y).all (fun a => (clock odd).le a.t)

def contactCheck (odd : Bool) :=
 (late odd 12 66 && late odd 13 68 && late odd 17 71) &&
 (forms atlas (coord odd 17) (coord odd 71)).any (fun a =>
    decide (a.t = clock odd ∧ a.d = Dir.s))

theorem checked : contactCheck true = true ∧ contactCheck false = true := by native_decide

theorem cert (odd : Bool) : contactCheck odd = true := by
 cases odd
 · exact checked.2
 · exact checked.1

theorem late_ok (odd : Bool) (u : Nat) (j k : Int) (h : late odd j k)
   (t : Nat) (ht : t < time odd u) :
   (run seed t).p ≠ (j+2*index odd u,k+2*index odd u) := by
 intro eq
 have hs := Bool.and_eq_true_iff.mp h
 obtain ⟨a,ha,et⟩ := (correctness.fits t).existsHere
 rw [eq,← coord_ev odd u j,← coord_ev odd u k,forms_ok atlas hs.1 (arg u)] at ha
 obtain ⟨s,hm,rfl⟩ := List.mem_map.mp ha
 have lb := Q.le_ev _ _ (arg u) (List.all_eq_true.mp hs.2 _ hm)
 change s.t.atP (arg u) = t at et
 unfold time at ht
 omega

theorem prefix_eq (odd : Bool) (u t : Nat) (ht : t ≤ time odd u) :
   run (Earlier.seed (index odd u)) t = run seed t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   have ch := cert odd
   simp only [contactCheck,Bool.and_eq_true] at ch
   have h1 := late_ok odd u _ _ ch.1.1.1 t ht
   have h2 := late_ok odd u _ _ ch.1.1.2 t ht
   have h3 := late_ok odd u _ _ ch.1.2 t ht
   have h : Earlier.seed (index odd u) (run seed t).p = seed (run seed t).p := by
     simp only [Earlier.seed,Earlier.marks,List.cons_append,List.nil_append,List.mem_cons,h1,h2,h3,
         false_or,seed]
     rfl
   rw [run,run,ih (by omega)]
   unfold step State.read
   rw [h]

theorem witness (odd : Bool) (u : Nat) :
   ∃ a ∈ chart atlas (17+2*index odd u,71+2*index odd u),
      a.t = (clock odd).atP (arg u) ∧ a.d = Dir.s := by
 have ch := cert odd
 simp only [contactCheck,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ch
 have st := (Bool.and_eq_true_iff.mp ch.1.2).1
 obtain ⟨a,ha,ht,hd⟩ := ch.2
 rw [← coord_ev odd u 17,← coord_ev odd u 71,forms_ok atlas st (arg u)]
 refine ⟨project (arg u) a,List.mem_map_of_mem ha,?_,hd⟩
 simp [project,ht]

theorem time_ev (odd : Bool) (u : Nat) : (time odd u:Int) = (clock odd).atP (arg u) := by
 obtain ⟨a,ha,eq,_⟩ := witness odd u
 have h := (correctness.chain _).low ha
 rw [eq] at h
 exact Int.toNat_of_nonneg h

theorem start (odd : Bool) (u : Nat) :
   let n := index odd u
   let s := run (Earlier.seed n) (time odd u)
   s.p = (17+2*n,71+2*n) ∧ s.d = Dir.s ∧
      ∀ p, s.hits p = prior (chart atlas p) ((clock odd).atP (arg u)) := by
 dsimp only
 rw [prefix_eq odd u _ (Nat.le_refl _)]
 obtain ⟨a,ha,eq,d⟩ := witness odd u
 have fit := correctness.fits (time odd u)
 have m := fit.unique _ a ha (eq.trans (time_ev odd u).symm)
 exact ⟨m.1.symm,m.2.symm.trans d,fun p => by rw [fit.hits,time_ev]⟩

end Earlier.Thirteen
