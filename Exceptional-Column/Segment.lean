import Seven
namespace Earlier.Segment
set_option maxHeartbeats 3000000
def color (B : Board) (o : Nat) (p : Pt) := ink (B p) ((run B o).hits p)
theorem ink_add (b : Bool) (i j : Nat) : ink b (i+j) = ink (ink b i) j := by
 induction j with
 | zero => rfl
 | succ j ih => simp [ink,ih]

structure Trace (B : Board) (o : Nat) (F : Chart) : Prop where
 chain : ∀ p, Chain (F p) 0 (color B o p)
 prev : ∀ p, ∀ a ∈ F p, (a.t = 0 ∧ p = (run B o).p ∧ a.d = (run B o).d) ∨
     (∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d)

variable {B : Board} {o : Nat} {F : Chart}
structure Fits (B : Board) (o : Nat) (F : Chart) (t : Nat) : Prop where
 unique : ∀ z, ∀ a ∈ F z, a.t = t → z = (run B (o+t)).p ∧ a.d = (run B (o+t)).d
 hits : ∀ z, (run B (o+t)).hits z = (run B o).hits z + prior (F z) t

theorem Fits.matching {t : Nat} (f : Fits B o F t) (h : Trace B o F)
    {p : Pt} {a : E} (ha : a ∈ F p) (ht : a.t = t) :
    p = (run B (o+t)).p ∧ a.d = (run B (o+t)).d ∧ a.b = (run B (o+t)).read B := by
 obtain ⟨eq,hd⟩ := f.unique p a ha ht
 refine ⟨eq,hd,?_⟩
 rw [((h.chain p).atVisit ha).1,ht,eq,State.read,f.hits,ink_add]
 rfl

theorem advance {t : Nat} (h : Trace B o F) (ih : Fits B o F t)
    {p : Pt} {a : E} (ha : a ∈ F p) (ht : a.t = t) : Fits B o F (t+1) := by
 have m := ih.matching h ha ht
 rw [m.1] at ha
 constructor
 · intro z e he et
   rcases h.prev z e he with ⟨hx,_⟩|⟨v,hv,vt,vd⟩
   · omega
   have g := ih.matching h hv (by omega)
   have hd : e.d = (run B (o+(t+1))).d := by
     rw [← vd,Event.out,g.2.1,g.2.2]
     rfl
   refine ⟨?_,hd⟩
   change z = go (run B (o+t)).p (run B (o+(t+1))).d
   rw [← hd,← g.1]
   simp [go,back]
 · intro z
   change (run B (o+t)).hits z + (if (run B (o+t)).p = z then 1 else 0) = _
   rw [ih.hits, Int.natCast_add,Int.natCast_one,Nat.add_assoc]
   split
   · next eq =>
       subst z
       have e := ((h.chain _).atVisit ha).2
       rw [ht] at e
       rw [e]
   · next ne =>
       rw [Nat.add_zero,prior_skip (F z) t]
       intro v hv ev
       exact ne (ih.unique z v hv ev).1.symm

theorem Trace.fits (h : Trace B o F) (t : Nat) {p : Pt} {a : E}
    (ha : a ∈ F p) (ht : a.t = t) : Fits B o F t := by
 induction t generalizing p a with
 | zero =>
   refine ⟨?_,?_⟩
   · intro z e he et
     rcases h.prev z e he with ⟨_,eq,hd⟩|⟨v,hv,u,_⟩
     · exact ⟨eq,hd⟩
     · have := (h.chain _).low hv
       omega
   · intro z
     simp [prior_zero (h.chain z) 0 (by omega)]
 | succ t ih =>
   rcases h.prev p a ha with ⟨hx,_⟩|⟨v,hv,vt,_⟩
   · omega
   exact advance h (ih hv (by omega)) hv (by omega)

theorem finish (h : Trace B o F) {T : Int} {p : Pt} {d : Dir}
    (last : ∃ a ∈ F (back p d), a.t+1=T ∧ a.out=d)
    (low : ∀ q, ∀ e ∈ F q, e.t < T) :
    let s := run B (o+T.toNat)
    s.p = p ∧ s.d = d ∧ ∀ q, ink (B q) (s.hits q) = ink (color B o q) (F q).length := by
 obtain ⟨a,ha,ht,hd⟩ := last
 have hn := (h.chain _).low ha
 have ht' : a.t = (a.t.toNat:Int) := by omega
 have hh := h.fits _ ha ht'
 have m := hh.matching h ha ht'
 have adv := advance h hh ha ht'
 have eq : T.toNat = a.t.toNat+1 := by omega
 have dd : (run B (o+(a.t.toNat+1))).d = d := by
   rw [←hd,Event.out,m.2.1,m.2.2]
   rfl
 dsimp only
 rw [eq]
 refine ⟨?_,dd,?_⟩
 · change go (run B (o+a.t.toNat)).p (run B (o+(a.t.toNat+1))).d = p
   rw [dd,← m.1]
   simp [go,back]
 · intro q
   have aux (l : List E) (h : ∀ e ∈ l, e.t < T) : prior l T = l.length := by
     induction l with
     | nil => rfl
     | cons e l ih =>
       have h1 := h e (by simp)
       have h2 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
       unfold prior at h2 ⊢
       rw [List.countP_cons,if_pos (by simpa using h1),List.length_cons]
       omega
   rw [adv.hits,show ((a.t.toNat+1:Nat):Int)=T by omega,aux _ (low q),ink_add]
   rfl
end Earlier.Segment
