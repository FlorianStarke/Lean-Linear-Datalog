module
public import KK.Tag
public import KK.Rank
/-! Lists of attainable values after imposing all feasible tags. -/
@[expose] public section
namespace KK.Select
variable {σ : Sig} {B I : Model σ}

/-- A selector takes the ordered variable list. The hypothesis of
satisfiability is proof-irrelevant and supplies no chosen solution. -/
abbrev Selector (B : Model σ) := ∀ (I : Model σ) (vs : List (Var I)), Covers vs →
  Nonempty (Hom I B) → Hom I B

def Possible (I B : Model σ) (i) (x : I.D i) (a : B.D i) :=
  ∃ h : Hom I B, h.map i x = a

def Tagged (z : Carrier B) (h : Hom I B) := ∀ i x, Possible I B i x (z i) → h.map i x = z i
def Allowed (I : Model σ) (z : Carrier B) (i) (x : I.D i) (a : B.D i) :=
  ∃ h : Hom I B, Tagged z h ∧ h.map i x = a

theorem simultaneous_tags {z : Carrier B} (absorb : Absorbs B z)
    (vs : List (Var I)) (cover : Covers vs) (yes : Nonempty (Hom I B)) :
    ∃ h : Hom I B, Tagged z h := by
  obtain ⟨s,hp,_,l,r⟩ := absorb
  have aux (xs : List (Var I)) : ∃ h : Hom I B, ∀ v ∈ xs,
      Possible I B v.1 v.2 (z v.1) → h.map _ v.2 = z v.1 := by
    induction xs with
    | nil => exact ⟨Classical.choice yes,by simp⟩
    | cons v xs ih =>
      obtain ⟨g,good⟩ := ih
      by_cases ok : Possible I B v.1 v.2 (z v.1)
      · obtain ⟨f,eq⟩ := ok
        let w : Hom I B := ⟨fun i x => s i (f.map i x) (g.map i x),
          fun t x h => hp t _ _ (f.pres t x h) (g.pres t x h)⟩
        refine ⟨w,?_⟩
        intro u mem feasible
        change s _ (f.map _ u.2) (g.map _ u.2) = _
        rcases List.mem_cons.mp mem with e|m
        · subst u; rw [eq,l]
        · rw [good u m feasible,r]
      · refine ⟨g,?_⟩
        intro u mem feasible
        rcases List.mem_cons.mp mem with e|m
        · subst u; exact (ok feasible).elim
        · exact good u m feasible
  obtain ⟨w,h⟩ := aux vs
  exact ⟨w,fun i x => h ⟨i,x⟩ (cover _)⟩

def Stable (B : Model σ) (i) (A : B.D i → Prop) :=
  ∀ {K : Type} (f : Op B K), Pres f → (∀ j a, f j (fun _ => a) = a) →
    ∀ v, (∀ k, A (v k)) → A (f i v)

theorem allowed_stable (z : Carrier B) (i) (x : I.D i) : Stable B i (Allowed I z i x) := by
  intro K f hp hd v hv
  let w := fun k => Classical.choose (hv k)
  have spec (k) : Tagged z (w k) ∧ (w k).map i x = v k := Classical.choose_spec (hv k)
  let g : Hom I B := ⟨fun j y => f j (fun k => (w k).map j y),
    fun r y h => hp r _ (fun k => (w k).pres r y h)⟩
  refine ⟨g,?_,congrArg (f i) (funext fun k => (spec k).2)⟩
  intro j y h
  exact (congrArg (f j) (funext fun k => (spec k).1 j y h)).trans (hd j (z j))

theorem Stable.tri {i} {A : B.D i → Prop} (h : Stable B i A) (t : Tri B)
    (hp : TP t) (hd : TriId t) {a b c} (ha : A a) (hb : A b) (hc : A c) : A (t i a b c) := by
  let f : Op B (Option Bool) := fun j x => t j (x none) (x (some false)) (x (some true))
  let v : Option Bool → B.D i := fun | none => a | some false => b | some true => c
  apply h f (fun r _ e => hp r _ _ _ (e none) (e (some false)) (e (some true))) hd v
  rintro (_|(_|_))
  · exact ha
  · exact hb
  · exact hc

/-- At maximum size a list is proper. At smaller sizes it can be full. -/
def Valid (T : Template) (k : Nat) (i) (A : T.B.D i → Prop) :=
  (∃ x, A x) ∧ Stable T.B i A ∧ (T.size i = k → ∃ x, ¬ A x)
abbrev Index (T : Template) (k : Nat) (i) := {A // Valid T k i A}
def domains (T : Template) (k : Nat) : Lists T.B (Index T k) := fun _ p => p.val
abbrev target (T : Template) (k : Nat) := listTarget (domains T k) (fun _ => True)

noncomputable def child (T : Template) (k : Nat) : Template where
  σ := listSig T.σ (Index T k)
  B := target T k
  sorts := listing (enum_sigma T.ss (fun i => enum_sub (enum_preds (T.ds i)) (Valid T k i)))
  cover := covers _
  rels := enum_sigma T.rels (fun r => enum_pi _ _ (fun j =>
    enum_sub (enum_preds (T.ds (T.σ.ty r j))) (Valid T k _)))
  ds := fun p => enum_sub (T.ds p.1) p.2.val
  live := by
    intro p; obtain ⟨x,hx⟩ := p.2.property.1; exact ⟨x,hx⟩

theorem smaller (T : Template) {k} (ub : ∀ i, T.size i ≤ k) (p) : (child T k).size p < k := by
  by_cases e : T.size p.1 = k
  · exact Nat.lt_of_lt_of_eq (card_proper (T.ds p.1) p.2.val (p.2.property.2.2 e)) e
  · exact Nat.lt_of_le_of_lt (card_sub (T.ds p.1) p.2.val) (Nat.lt_of_le_of_ne (ub p.1) e)

def inherited (T : Template) (k) (c : Chain T.B) : Chain (target T k) where
  n := c.n
  len := c.len
  d := fun j p a b d => ⟨c.d j p.1 a.val b.val d.val,
    Stable.tri p.2.property.2.1 _ (c.poly j) (c.idem j) a.property b.property d.property⟩
  poly := fun j p _ _ _ ha hb hd => ⟨trivial,c.poly j p.1 _ _ _ ha.2 hb.2 hd.2⟩
  idem := fun j p a => Subtype.ext (c.idem j p.1 a.val)
  first := fun p x y z => Subtype.ext (c.first p.1 x.val y.val z.val)
  last := fun p x y z => Subtype.ext (c.last p.1 x.val y.val z.val)
  even := fun j lt e p a b => ⟨Subtype.ext (c.even j lt e p.1 a.val b.val).1,
    Subtype.ext (c.even j lt e p.1 a.val b.val).2⟩
  odd := fun j lt o p a b => Subtype.ext (c.odd j lt o p.1 a.val b.val)

def splitVar {K : σ.S → Type} (sel : ∀ i, I.D i → K i) (v : Var I) :
    Var (listInput I sel) := ⟨⟨v.1,sel _ v.2⟩,⟨v.2,rfl⟩⟩
theorem split_cover {K : σ.S → Type} (sel : ∀ i, I.D i → K i) {vs : List (Var I)}
    (cover : Covers vs) : Covers (vs.map (splitVar sel)) := by
  have hh (i) (x : I.D i) (k) (e : sel i x = k) :
      splitVar sel ⟨i,x⟩ = (⟨⟨i,k⟩,⟨x,e⟩⟩ : Var (listInput I sel)) := by cases e; rfl
  rintro ⟨⟨i,b⟩,⟨x,h⟩⟩
  exact List.mem_map.mpr ⟨⟨i,x⟩,cover _,hh i x b h⟩

theorem tagValid (T : Template) {k} (big : 2 ≤ k) {z : Carrier T.B}
    {L : Model T.σ} (ex : ∃ h : Hom L T.B, Tagged z h) (i) (x : L.D i) :
    Valid T k i (Allowed L z i x) := by
  obtain ⟨h,hz⟩ := ex
  refine ⟨⟨_,h,hz,rfl⟩,allowed_stable z i x,?_⟩
  intro e
  by_cases tag : Possible L T.B i x (z i)
  · obtain ⟨a,ne⟩ := another (T.ds i) (z i) (show 2 ≤ T.size i by omega)
    exact ⟨a,fun ⟨f,hf,eq⟩ => ne (eq.symm.trans (hf i x tag))⟩
  · exact ⟨z i,fun ⟨f,_,eq⟩ => tag ⟨f,eq⟩⟩

/-- Only the truth values of the tag tests enter the smaller instance. -/
def byTags (T : Template) {k} (big : 2 ≤ k) {z : Carrier T.B}
    (absorb : Absorbs T.B z) (sub : Selector (target T k)) : Selector T.B := by
  intro L vs cv yes
  have ex := simultaneous_tags absorb vs cv yes
  let sel : ∀ i, L.D i → Index T k i := fun i x => ⟨_,tagValid T big ex i x⟩
  have ok : Nonempty (Hom (listInput L sel) (target T k)) := by
    obtain ⟨h,hz⟩ := ex
    have mem (p) (x : (listInput L sel).D p) : p.2.val (h.map p.1 x.val) := by
      have e : sel p.1 x.val = p.2 := x.property
      exact Eq.mp (congrArg (fun b : Index T k p.1 => b.val (h.map p.1 x.val)) e)
        (show Allowed L z _ x.val (h.map p.1 x.val) from ⟨h,hz,rfl⟩)
    exact ⟨⟨fun p x => ⟨_,mem p x⟩,fun p a ha => ⟨trivial,h.pres p.1 _ ha⟩⟩⟩
  exact eraseListHom (sub _ _ (split_cover sel cv) ok)
end KK.Select
