module
public import KK.Point
@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- Corollary lem:point. A single ternary operation works on every
pair containing its sort's tag. -/
def majorityAt {P : Pointed B} (J : JoinAt P) (s : Bin B) : Tri B :=
  fun i x y z => J.join i (J.join i (s i x y) (s i y z)) (s i z x)

theorem majority_through {P : Pointed B} (J : JoinAt P) {s} (h : Meet P s) :
    TP (majorityAt J s) ∧ TriId (majorityAt J s) ∧
    ∀ i x, let a := P.z i; let f := majorityAt J s i
           f a a x = a ∧ f a x a = a ∧ f x a a = a ∧
           f x x a = x ∧ f x a x = x ∧ f a x x = x := by
  obtain ⟨hp,hd,l,r⟩ := h
  refine ⟨fun t x y z hx hy hz => J.poly t _ _
    (J.poly t _ _ (hp t x y hx hy) (hp t y z hy hz)) (hp t z x hz hx),?_,?_⟩
  · intro i x; simp only [majorityAt,hd i,J.idem i]
  · intro i x; simp only [majorityAt,hd i,l,r,J.left,J.right,and_self]

theorem paired {P : Pointed B} (J : JoinAt P) (h : HasMeet P) :
    ∃ f : Operation B, ∀ i x, NU f.op i (P.z i) x := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨p,d,m⟩ := majority_through J hs
  let f : Op B (Option Bool) := fun i v => majorityAt J s i (v none) (v (some false)) (v (some true))
  refine ⟨⟨_,⟨[none,some false,some true],by rintro (_|(_|_)) <;> simp⟩,
    ⟨none,some false,some true,by decide,by decide,by decide⟩,f,
    fun r _ hx => p r _ _ _ (hx none) (hx (some false)) (hx (some true)),d⟩,?_⟩
  intro i x j
  obtain ⟨a,b,c,u,v,w⟩ := m i x
  rcases j with (_|(_|_)) <;> simp [f,spike,a,b,c,u,v,w]

variable {q : Bin B}
def tagVal (d : Diag q) : Carrier (liftTarget q) :=
  fun p => ⟨p.2,p.2,d _ _⟩

theorem row_fixed (h : Retr q) {i a b} (r : Row q i a b) : q i a b = b := by
  obtain ⟨x,rfl⟩ := r; exact h i a x
theorem row_rev (h : PartialSL q) {i a b} (r : Row q i a b) : q i b a = b := by
  obtain ⟨x,rfl⟩ := r; exact h.2.2 i a x

def retractTri (q : Bin B) (t : Tri B) : Tri (liftTarget q) :=
  fun p x y z => ⟨q p.1 p.2 (t p.1 x.val y.val z.val),_,rfl⟩

def liftChain (c : Chain B) (hp : BP q) (hr : Retr q) : Chain (liftTarget q) where
  n := c.n
  len := c.len
  d := fun j => retractTri q (c.d j)
  poly := by
    intro j r x y z hx hy hz
    cases r with
    | tag r a ha => exact hp r a _ ha (c.poly j r _ _ _ hx hy hz)
    | unary i a b =>
      let o := (0 : Fin 1)
      change (x o).val = b at hx
      change (y o).val = b at hy
      change (z o).val = b at hz
      change q i a (c.d j i (x o).val (y o).val (z o).val) = b
      rw [← hx] at hy hz ⊢
      rw [hy,hz,c.idem j i]
      exact row_fixed hr (x o).property
  idem := by
    intro j p x; apply Subtype.ext
    simp only [retractTri,c.idem j p.1]; exact row_fixed hr x.property
  first := by
    intro p x y z; apply Subtype.ext
    simp only [retractTri,c.first]; exact row_fixed hr x.property
  last := by
    intro p x y z; apply Subtype.ext
    simp only [retractTri,c.last]; exact row_fixed hr z.property
  even := fun j hj e p x y =>
    ⟨Subtype.ext (congrArg (q p.1 p.2) (c.even j hj e p.1 x.val y.val).1),
     Subtype.ext (congrArg (q p.1 p.2) (c.even j hj e p.1 x.val y.val).2)⟩
  odd := fun j hj e p x y => Subtype.ext (congrArg (q p.1 p.2) (c.odd j hj e p.1 x.val y.val))

/-- Drop the pins temporarily. All tagged relations remain. -/
def bare (q : Bin B) : Model (liftSig B) where
  D := (liftTarget q).D
  rel | .tag r _ _, x => B.rel r (fun j => (x j).val)
      | .unary .., _ => False

def bareChain (c : Chain (liftTarget q)) : Chain (bare q) where
  n := c.n
  len := c.len
  d := c.d
  poly := by
    intro j r x y z hx hy hz
    cases r with
    | tag r a ha => exact c.poly j (.tag r a ha) _ _ _ hx hy hz
    | unary => exact hx
  idem := c.idem
  first := c.first
  last := c.last
  even := c.even
  odd := c.odd

def mark (d : Diag q) : Pointed (bare q) where
  z := tagVal d
  constant := by
    intro r x hx; cases r with
    | tag r a ha => exact ha
    | unary => exact hx

def markedJoin (hp : BP q) (sl : PartialSL q) : JoinAt (mark sl.1) where
  join := fun p x y => ⟨q p.1 p.2 (q p.1 x.val y.val),_,rfl⟩
  poly := by
    intro r x y hx hy; cases r with
    | tag r a ha => exact hp r a _ ha (hp r _ _ hx hy)
    | unary => exact hx
  idem := by
    intro p x; apply Subtype.ext
    change q p.1 p.2 (q p.1 x.val x.val) = x.val
    rw [sl.1 p.1]; exact row_fixed sl.2.1 x.property
  left := by
    intro p x; apply Subtype.ext
    change q p.1 p.2 (q p.1 p.2 x.val) = x.val
    rw [sl.2.1 p.1]; exact row_fixed sl.2.1 x.property
  right := by
    intro p x; apply Subtype.ext
    change q p.1 p.2 (q p.1 x.val p.2) = x.val
    rw [row_rev sl x.property]; exact row_fixed sl.2.1 x.property

theorem two_idempotents_general (hp : BP q) (hd : Diag q) (hr : Retr q)
    (least : ∀ r : Bin B, BP r → Diag r → Retr r → (PartialSL q → PartialSL r) →
      Moves r → Contained r q → Contained q r) :
    MinimalPoint (mark hd) := by
  classical
  intro v hv idem
  let r : Bin B := fun i a x => (v ⟨i,a⟩ ⟨q i a x,x,rfl⟩).val
  have rp : BP r := by
    intro s x y hx hy
    exact hv.1 (.tag s x hx) (fun j => ⟨q _ (x j) (y j),y j,rfl⟩) (hp s x y hx hy)
  have incl (i a x) : Row q i a (r i a x) := (v ⟨i,a⟩ ⟨q i a x,x,rfl⟩).property
  have fixed (i a x) (eq : q i a x = a) : r i a x = a := by
    have e : (⟨q i a x,x,rfl⟩ : (bare q).D ⟨i,a⟩) = (mark hd).z ⟨i,a⟩ := Subtype.ext eq
    exact congrArg Subtype.val ((congrArg (v ⟨i,a⟩) e).trans (hv.2 _))
  have rr : Retr r := by
    intro i a x
    let y : (bare q).D ⟨i,a⟩ := ⟨q i a x,x,rfl⟩
    have e : (⟨q i a (r i a x),r i a x,rfl⟩ : (bare q).D ⟨i,a⟩) = v ⟨i,a⟩ y :=
      Subtype.ext (row_fixed hr (incl i a x))
    exact congrArg Subtype.val ((congrArg (v ⟨i,a⟩) e).trans (idem _ y))
  have rd : Diag r := fun i a => fixed i a a (hd _ _)
  have rs : PartialSL q → PartialSL r := fun sl => ⟨rd,rr,
    fun i a x => fixed _ _ _ (row_rev sl (incl i a x))⟩
  have inside : Contained r q := by
    rintro i a b ⟨ne,e⟩
    exact ⟨ne,row_fixed hr (e ▸ incl i a b)⟩
  have val (i a) (x : (bare q).D ⟨i,a⟩) : (v ⟨i,a⟩ x).val = r i a x.val := by
    apply congrArg (fun y => (v ⟨i,a⟩ y).val)
    exact Subtype.ext (row_fixed hr x.property).symm
  by_cases mv : Moves r
  · right
    rintro ⟨i,a⟩ x
    apply Subtype.ext; rw [val]
    by_cases ne : a = x.val
    · exact (congrArg (r i a) ne.symm).trans ((rd _ _).trans ne)
    · exact (least r rp rd rr rs mv inside i a _ ⟨ne,row_fixed hr x.property⟩).2
  · left
    rintro ⟨i,a⟩ x
    apply Subtype.ext; rw [val]
    exact Eq.symm (Classical.byContradiction fun ne => mv ⟨i,a,_,ne,rr i a x.val⟩)

theorem two_idempotents (hp : BP q) (sl : PartialSL q) (least : Least q) :
    MinimalPoint (mark sl.1) :=
  two_idempotents_general hp sl.1 sl.2.1 (fun r rp _ _ rs => least r rp (rs sl))

theorem rePin (v : Operation (bare q)) : Pres (B:=liftTarget q) v.op := by
  intro r ts ht
  cases r with
  | tag r a ha => exact v.poly (.tag r a ha) ts ht
  | unary i a b =>
    obtain ⟨k,_⟩ := v.three
    let o : Fin 1 := 0
    have e : (fun j => ts j o) = fun _ => ts k o := by
      funext j
      exact Subtype.ext (Eq.trans (show (ts j o).val = b from ht j)
        (Eq.symm (show (ts k o).val = b from ht k)))
    change (v.op ⟨i,a⟩ (fun j => ts j o)).val = b
    rw [e,v.idem]; exact ht k

namespace Template
theorem lift_symbols (T : Template) : Enumerated (LiftSym T.B) := by
  let tags := enum_sigma T.rels (fun r => enum_sub (enum_pi _ _ (fun j => T.ds (T.σ.ty r j))) (T.B.rel r))
  let units := enum_sigma T.ss (fun i => enum_prod (T.ds i) (T.ds i))
  refine ⟨(listing tags).map (fun p => LiftSym.tag p.1 p.2.val p.2.property) ++
    (listing units).map (fun p => LiftSym.unary p.1 p.2.1 p.2.2),?_⟩
  intro r; cases r with
  | tag r c h => exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r,c,h⟩,covers tags _,rfl⟩)
  | unary i c L => exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,c,L⟩,covers units _,rfl⟩)

noncomputable def lift (T : Template) (q : Bin T.B) (d : Diag q) : Template where
  σ := liftSig T.B
  B := liftTarget q
  sorts := listing (enum_sigma T.ss T.ds)
  cover := covers _
  rels := T.lift_symbols
  ds := fun p => enum_sub (T.ds p.1) (Row q p.1 p.2)
  live := fun p => ⟨tagVal d p⟩

theorem lift_size (T : Template) (q : Bin T.B) (d : Diag q) (p) :
    (T.lift q d).size p ≤ T.size p.1 := card_sub _ _

/-- Corollary lem:point, including preservation of the pins by the resulting operation. -/
theorem lift_ready (T : Template) (k) (c : Chain T.B) {q : Bin T.B}
    (hp : BP q) (sl : PartialSL q) (mv : Moves q) (least : Least q) :
    Ready (T.lift q sl.1) k := by
  have two : Two (mark sl.1) := by
    refine ⟨(T.lift q sl.1).ss,(T.lift q sl.1).ds,?_,two_idempotents hp sl least⟩
    obtain ⟨i,a,b,ne,h⟩ := mv
    exact ⟨⟨i,a⟩,⟨b,b,h⟩,fun e => ne (congrArg Subtype.val e.symm)⟩
  obtain ⟨v,p⟩ := paired (markedJoin hp sl) (meet_exists (markedJoin hp sl) two (bareChain (liftChain c hp sl.2.1)))
  exact ⟨⟨v.K,v.finite,v.three,v.op,rePin v,v.idem⟩,fun i _ => ⟨_,p i⟩⟩
end Template
end KK
