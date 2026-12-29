import Segment
namespace Earlier.Patch

/-- Coordinates and read times vary affinely in the extension h and strip index z. -/
abbrev Visit := Event L
structure Block where
 x : L
 y : L
 moving : Bool
 visits : List Visit
 deriving Inhabited

abbrev Rows := Std.HashMap (Int × Int × Bool) Block

def dirOf (d : Int) : Dir := match d with | 0 => .n | 1 => .e | 2 => .s | _ => .w
def events : List Int → List Visit
 | a::b::c::d::v::l => ⟨⟨a,b,c⟩,dirOf d,decide (v=1)⟩ :: events l
 | _ => []

def parse (s : String) : Rows :=
 (s.splitOn ";").foldl (fun (m : Rows) row =>
  match nums row with
  | x::y::a::b::c::d::e::l =>
    let w := decide (e = 1)
    m.insert (x,y,w) ⟨⟨x,a,b⟩,⟨y,c,d⟩,w,events l⟩
  | _ => m) {}

def substL (h z t : L) := ((L.times t.i h).plus (L.times t.j z)).shift t.c
def lin (h z : Int) (t : L) := t.c + t.i*h + t.j*z

@[simp] theorem subst_ev (r : Args) (h z t : L) :
    (substL h z t).atP r = lin (h.atP r) (z.atP r) t := by
 simp only [substL,L.shift_ev,L.plus_ev,L.times_ev,lin]; omega

def ev (r : Args) (e : Visit) : E := ⟨e.t.atP r,e.d,e.b⟩
def atHZ (h z : Int) (e : Visit) : E := ⟨lin h z e.t,e.d,e.b⟩
def sub (h z : L) (e : Visit) : Visit := ⟨substL h z e.t,e.d,e.b⟩

@[simp] theorem map_ev (r : Args) (h z : L) (es : List Visit) :
 ((es.map (sub h z)).map (ev r)) = es.map (atHZ (h.atP r) (z.atP r)) := by
 simp [List.map_map,Function.comp_def,ev,sub,atHZ]

def validZ (m : Bool) (h z : Int) := if m then decide (0 ≤ z ∧ z < h) else decide (z = 0)
def okZ (m : Bool) (h z : L) :=
 if m then z.above 0 && (h.minus z).above 1 else decide (z = L.const 0)
theorem okZ_eval (r : Args) {m : Bool} {h z : L} (a : okZ m h z) :
    validZ m (h.atP r) (z.atP r) := by
 cases m
 · simp [okZ] at a; simp [validZ,a]
 · simp [okZ] at a
   have u := z.above_ev r _ a.1
   have v := (h.minus z).above_ev r _ a.2
   rw [L.minus_ev] at v
   simp [validZ]; omega

def axis (a : Int) : L := ⟨a,1,0⟩

/-- Static points, first strip, last strip and interior strips. -/
def domains (m : Bool) (f : L → L → Bool) :=
 if m then f (axis 3) (.const 0) && f (axis 3) (axis 2) &&
     f ⟨3,1,1⟩ (axis 1)
 else f (axis 3) (.const 0)

theorem domains_ok {m : Bool} {f : L → L → Bool} (good : domains m f)
    {h z : Int} (hn : 3 ≤ h) (hz : validZ m h z) :
    ∃ (a b : L) (r : Args), f a b ∧ a.atP r = h ∧ b.atP r = z := by
 let r : Args := ⟨h-3,0,by omega,by decide⟩
 have eq : (axis 3).atP r = h := by simp [axis,L.atP,r]; omega
 cases m
 · simp [validZ] at hz
   exact ⟨_,_,r,by simpa [domains] using good,eq,by simp [hz]⟩
 · simp [validZ] at hz
   simp [domains] at good
   by_cases v : z = 0
   · exact ⟨_,_,r,good.1.1,eq,by simp [v]⟩
   by_cases u : z = h-1
   · exact ⟨_,_,r,good.1.2,eq,by simp [axis,L.atP,r]; omega⟩
   let s : Args := ⟨z-1,h-z-2,by omega,by omega⟩
   exact ⟨_,_,s,good.2,by simp [L.atP,s]; omega,by simp [L.atP,axis,s]; omega⟩

def order (T : L) : List Visit → L → Bool → Bool
 | [],_,_ => true
 | e::l,k,b => (e.t.minus k).above 0 && (T.minus e.t).above 1 &&
   decide (e.b=b) && order T l (e.t.shift 1) (!b)

theorem order_ok (r : Args) {T k : L} {es : List Visit} {b : Bool} (v : order T es k b) :
   Chain (es.map (ev r)) (k.atP r) b ∧ ∀ e ∈ es.map (ev r), e.t < T.atP r := by
 induction es generalizing k b with
 | nil => simp [Chain]
 | cons a l ih =>
   simp only [order,Bool.and_eq_true,decide_eq_true_eq] at v
   have e := (a.t.minus k).above_ev r _ v.1.1.1
   have g := (T.minus a.t).above_ev r _ v.1.1.2
   rw [L.minus_ev] at e g
   have w := ih v.2
   rw [L.shift_ev] at w
   refine ⟨⟨show k.atP r ≤ a.t.atP r by omega,v.1.2,w.1⟩,?_⟩
   intro b hb
   rcases List.mem_cons.mp hb with rfl|hb
   · change a.t.atP r < _; omega
   exact w.2 _ hb
end Earlier.Patch
