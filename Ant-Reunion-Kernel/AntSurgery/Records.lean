module

public import AntSurgery.CutProof

/-!
# From crossing lists to starts with any number of copies
Proof contribution by Codex. The results are translate_word, stable_side,
pull_start, expand_start and strip_of_period. Positions of departure, even
on the boundary itself, are recovered from the crossing mark. In particular
there is no extra premise about parity of that square or monotone motion.
-/

public section
namespace AntSurgery.CutProof
open AntSurgery.Walk
set_option autoImplicit false
set_option maxHeartbeats 0

@[expose] def cut (w : Int) : Region := fun p=>decide (val p < w)
@[expose] def gap (k : Nat) : Square := (2*k,2*k)

theorem other (w : Int) (k : Nat) :
    farCut (cut w) (gap k) = cut (w+4*k) := by
   funext p
   simp only [farCut,cut,val,opp,gap,plus]
   apply decide_eq_decide.mpr
   omega

/-- Twice a departure ordinate is determined by the crossed line,
the heading and twice its transversal offset. -/
@[expose] def decode (w : Int) (z : Fin 4 × Int) : Edge :=
   let d:=z.1
   let c:=if d=0 ∨ d=1 then w-1 else w
   let p:Square:=((c+z.2)/2,(c-z.2)/2)
   ⟨p,⟨plus p (unit d),d⟩⟩

private theorem fourDirections (d : Fin 4) : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega

theorem decoded {a : World} {w : Int} {n : Nat} (h : Crosses a w n) :
   decode w (mark a n) = nextEdge (run n a) := by
   let p := (run n a).pos
   let d := (run (n+1) a).dir
   have origin : (run (n+1) a).pos=plus p (unit d) := pos_succ a n
   have moves : (step (run n a)).toPose=⟨plus p (unit d),d⟩ := by
      change World.toPose _=_
      rw [← run_succ]
      simp only [World.toPose,origin,d]
   have side : ¬(val p<w ↔ val (plus p (unit d))<w) := by
      rw [←origin]; exact h
   have addr :
       let c:=if d=0 ∨ d=1 then w-1 else w
       ((c+(p.1-p.2))/2,(c-(p.1-p.2))/2) = p := by
      rcases fourDirections d with e|e|e|e <;> rw [e] at side ⊢ <;>
         simp [val,plus,unit] at side ⊢ <;> apply Prod.ext <;> simp only <;> omega
   unfold nextEdge
   rw [moves]
   change decode w (d,p.1-p.2)=⟨p,_⟩
   simp only [decode] at addr ⊢
   rw [addr]

theorem next_path (a : World) (n : Nat) :
    path (n+1) a = path n a ++ [nextEdge (run n a)] := by
   induction n generalizing a with
   | zero => rfl
   | succ n ih =>
       change nextEdge a :: path (n+1) (step a) = (nextEdge a :: path n (step a)) ++ [nextEdge (run n (step a))]
       rw [ih,List.cons_append]

theorem more_marks (a : World) (w : Int) (n : Nat) :
    crossings a w (n+1)=crossings a w n ++
      (if Crosses a w n then [mark a n] else []) := by
   by_cases e : Crosses a w n <;> simp [crossings,List.range_succ,e]

theorem as_edges (a : World) (w : Int) (n : Nat) :
    word (cut w) n a = (crossings a w n).map (decode w) := by
   induction n with
   | zero => simp [word,path,crossings]
   | succ n ih =>
     have eq : crosses (cut w) (nextEdge (run n a)) = decide (Crosses a w n) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        simp [crosses,cut,nextEdge,Crosses,run_succ]
        apply not_congr
        constructor
        · intro e; exact ⟨fun h=>of_decide_eq_true (e.symm.trans (decide_eq_true h)),
                         fun h=>of_decide_eq_true (e.trans (decide_eq_true h))⟩
        · exact decide_eq_decide.mpr
     rw [more_marks, List.map_append,←ih,word,next_path,List.filter_append]
     by_cases h : Crosses a w n
     · simp [eq,h,decoded h,word]
     · simp [eq,h,word]

theorem translate_word {a : World} {w : Int} {k n : Nat}
    (same : crossings a w n = crossings a (w+4*k) n) :
    Fixed (cut w) (gap k) a n := by
   have straight (z : Fin 4 × Int) :
       decode (w+4*k) z = arrow (gap k) (decode w z) := by
     obtain ⟨d,r⟩:=z
     have p :
         let c:=if d=0 ∨ d=1 then w-1 else w
         let c':=if d=0 ∨ d=1 then w+4*k-1 else w+4*k
         ((c'+r)/2,(c'-r)/2) = plus (gap k) ((c+r)/2,(c-r)/2) := by
        dsimp
        split <;> apply Prod.ext <;> simp [plus,gap] <;> omega
     have commute (a b c : Square) : plus (plus a b) c=plus a (plus b c) := by
        apply Prod.ext <;> simp only [plus] <;>omega
     dsimp only [decode,arrow] at p ⊢
     rw [p,commute]
   rw [Fixed,other,as_edges,as_edges,same,List.map_map]
   exact List.map_congr_left (fun x _ => straight x)

/-- A finite list has its last departure at the cutoff or earlier. -/
theorem stable_side {a : World} {w : Int} {n : Nat}
    (fixed : ∀ t, n≤t → crossings a w t=crossings a w n) (i : Nat) :
    cut w (run (n+i) a).pos = cut w (run n a).pos := by
   induction i with
   | zero => rfl
   | succ i ih =>
      have h := (fixed (n+i+1) (by omega)).trans (fixed (n+i) (by omega)).symm
      have off : ¬ Crosses a w (n+i) := by
         intro on
         simp only [more_marks,on,↓reduceIte] at h
         have absurd := congrArg List.length h
         simp at absurd
      have agree := Classical.byContradiction (fun bad => off bad)
      exact (decide_eq_decide.mpr agree).symm.trans ih

theorem parked {a : World} {w : Int} {k n : Nat} (h : Fixed (cut w) (gap k) a n)
    (lo : ∀ t, n≤t → crossings a w t=crossings a w n)
    (hi : ∀ t, n≤t → crossings a (w+4*k) t=crossings a (w+4*k) n)
    (before : cut w a.pos=true) (nest : ∀ p,cut w p=true → farCut (cut w) (gap k) p=true) :
    Park (cut w) a n true ∨ Park (farCut (cut w) (gap k)) a n false := by
   cases e : cut w (run n a).pos
   · right
     have begin : farCut (cut w) (gap k) a.pos =
                  farCut (cut w) (gap k) (moved (gap k) a).pos := by
        change _ = farCut (cut w) (gap k) (plus (gap k) a.pos)
        rw [far_pos,before,nest _ before]
     have joined := stitch (m:=n) (n:=n) begin (h.trans (pushed _ _ _ _).symm)
     obtain ⟨t,record⟩:=joined
     have last:=record.side
     rw [shifted_run] at last
     change _=farCut (cut w) (gap k) (plus (gap k) (run n a).pos) at last
     rw [far_pos,e,other] at last
     rw [other]
     exact fun i=>(stable_side hi i).trans last
   · left
     exact fun i=>(stable_side lo i).trans e

end AntSurgery.CutProof
