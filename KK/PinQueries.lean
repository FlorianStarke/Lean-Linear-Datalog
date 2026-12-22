module
public import KK.Ordered
public import KK.Consequence
public import KK.Complement
/-! All feasibility tests of the recursion use the same singleton
expansion of the current template. -/
@[expose] public section
namespace KK.Select
variable {σ : Sig} {B I : Model σ}

def pinSig (B : Model σ) : Sig where
  S := σ.S
  R := σ.R ⊕ Var B
  ar | .inl r => σ.ar r | .inr _ => 1
  ty | .inl r => σ.ty r | .inr a => fun _ => a.1

def named (B : Model σ) : Model (pinSig B) where
  D := B.D
  rel | .inl r, x => B.rel r x
      | .inr a, x => x (0 : Fin 1) = a.2

abbrev Demand (I B : Model σ) := ∀ i, I.D i → B.D i → Prop

def request (r : Demand I B) : Model (pinSig B) where
  D := I.D
  rel | .inl a, x => I.rel a x
      | .inr b, x => r b.1 (x (0 : Fin 1)) b.2

def feasible (r : Demand I B) := Nonempty (Hom (request r) (named B))
def respects (r : Demand I B) (w : Hom I B) := ∀ i x b, r i x b → w.map i x = b

theorem feasible_iff (r : Demand I B) : feasible r ↔ ∃ w : Hom I B, respects r w := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.map,fun a x hx => h.pres (.inl a) x hx⟩,
      fun i x b hb => h.pres (.inr ⟨i,b⟩) (fun _ => x) hb⟩
  · rintro ⟨h,hh⟩
    refine ⟨⟨h.map,?_⟩⟩
    intro a x hx
    cases a with
    | inl a => exact h.pres a x hx
    | inr b => exact hh b.1 _ b.2 hx

inductive Ask (x : I.D i) (a : B.D i) : Demand I B where
  | here : Ask x a i x a

theorem single_iff (i) (x : I.D i) (a : B.D i) (w : Hom I B) :
    respects (Ask x a) w ↔ w.map i x = a := by
  constructor
  · exact fun h => h _ _ _ .here
  · intro h j y b test; cases test; exact h

theorem possible_iff (i) (x : I.D i) (a : B.D i) :
    Possible I B i x a ↔ feasible (Ask x a) := by
  rw [feasible_iff]; exact exists_congr fun w => (single_iff i x a w).symm

theorem solvable_iff (I B : Model σ) :
    Nonempty (Hom I B) ↔ feasible (I:=I) (B:=B) (fun _ _ _ => False) := by
  rw [feasible_iff]
  exact ⟨fun ⟨w⟩ => ⟨w,fun _ _ _ h => h.elim⟩,fun ⟨w,_⟩ => ⟨w⟩⟩

/-- Two nested singleton tests suffice for an entry in the list of
attainable values after fixing the tags. -/
theorem allowed_iff (z : Carrier B) (i) (x : I.D i) (a : B.D i) :
    Allowed I z i x a ↔ feasible (I:=I) (B:=B) (fun j y b =>
      (b = z j ∧ feasible (I:=I) (B:=B) (Ask y (z j))) ∨ Ask x a j y b) := by
  rw [feasible_iff]
  constructor
  · rintro ⟨w,tag,eq⟩
    refine ⟨w,?_⟩
    rintro j y b (⟨rfl,h⟩|h)
    · exact tag j y ((possible_iff j y (z j)).mpr h)
    · exact (single_iff i x a w).mpr eq j y b h
  · rintro ⟨w,h⟩
    exact ⟨w,fun j y ok => h j y (z j) (.inl ⟨rfl,(possible_iff _ _ _).mp ok⟩),
      h i x a (.inr .here)⟩

def expandChain (c : Chain B) : Chain (named B) where
  n := c.n
  len := c.len
  d := c.d
  poly := by
    intro j r x y z hx hy hz
    cases r with
    | inl r => exact c.poly j r x y z hx hy hz
    | inr a =>
      let o : Fin 1 := 0
      change x o = a.2 at hx
      change y o = a.2 at hy
      change z o = a.2 at hz
      change c.d j a.1 (x o) (y o) (z o) = a.2
      rw [hx,hy,hz,c.idem j a.1]
  idem := c.idem
  first := c.first
  last := c.last
  even := c.even
  odd := c.odd

def expanded (T : Template) : Template where
  σ := pinSig T.B
  B := named T.B
  sorts := T.sorts
  cover := T.cover
  rels := by
    let e := enum_sigma T.ss T.ds
    refine ⟨(listing T.rels).map Sum.inl ++ (listing e).map Sum.inr,?_⟩
    rintro (a|a)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a,covers _ _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨a,covers _ _,rfl⟩)
  ds := T.ds
  live := T.live

def Decisions (B : Model σ) := Search.Clocked (named B) ∧ Search.Positive (named B)

theorem decisions (bkw : OneSortedNU) (block : BlockerInput) (T : Template)
    (c : Chain T.B) : Decisions T.B := by
  let U := expanded T
  have eb := enum_sigma U.ss U.ds
  have d := Search.of_pathwidth U.live (chain_pathwidth bkw block U (expandChain c))
  exact ⟨Search.clocked eb d,Search.positive eb d⟩
end KK.Select
