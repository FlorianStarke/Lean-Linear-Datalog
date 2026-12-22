module
public import KK.Guard
public import KK.Selection
/-! Domains of variables are fixed points of retractions inside
polymorphism-closed sets. Incompatible relation symbols have empty tables. -/
@[expose] public section
namespace KK
variable {σ : Sig} {B I : Model σ}

def ClosedAt (B : Model σ) (i) (A : B.D i → Prop) :=
  ∀ {K : Type} (f : Op B K), Pres f → ∀ xs : K → B.D i, (∀ k, A (xs k)) → A (f i xs)
def whole {X : Type} : (X → Prop) × (X → X) := (fun _ => True,id)

namespace Template
def Valid (T : Template) (s i) (a : (T.B.D i → Prop) × (T.B.D i → T.B.D i)) :=
  ClosedAt T.B i a.1 ∧ (∃ x, a.1 x) ∧ (∀ x, a.1 x → a.1 (a.2 x)) ∧
  (∀ x, a.2 (a.2 x) = a.2 x) ∧
  (i = s → ∃ x, ¬ (a.1 x ∧ a.2 x = x)) ∧
  (i ≠ s → ∀ x, a.1 x) ∧ (T.size s < T.size i → a = whole)
abbrev Idx (T : Template) (s i) := {a // T.Valid s i a}
def domainAt (T : Template) (s) : Lists T.B (T.Idx s) :=
  fun _ a x => a.val.1 x ∧ a.val.2 x = x

def compatible (T : Template) (s) (p : (listSig T.σ (T.Idx s)).R) :=
  ∀ a, T.B.rel p.1 a → T.B.rel p.1 (fun j => (p.2 j).val.2 (a j))
abbrev reduced (T : Template) (s) := listTarget (T.domainAt s) (T.compatible s)
theorem enum_idx (T : Template) (s i) : Enumerated (T.Idx s i) :=
  enum_sub (enum_prod (enum_preds (T.ds i)) (enum_fn (T.ds i) (T.ds i))) _
theorem live_idx (T : Template) (s i) (p : T.Idx s i) : ∃ x, T.domainAt s i p x := by
  obtain ⟨_,⟨x,hx⟩,stable,r,_⟩ := p.property
  exact ⟨_,stable x hx,r x⟩

noncomputable def children (T : Template) (s i) := listing (T.enum_idx s i)
noncomputable def subtemplate (T : Template) (s : T.σ.S) : Template where
  σ := listSig T.σ (T.Idx s)
  B := T.reduced s
  sorts := T.sorts.flatMap (fun i => (T.children s i).map (Sigma.mk i))
  cover := by rintro ⟨i,p⟩; exact List.mem_flatMap.mpr ⟨i,T.cover _,List.mem_map.mpr ⟨p,covers _ p,rfl⟩⟩
  rels := enum_sigma T.rels (fun r => enum_pi _ _ (fun j => T.enum_idx s (T.σ.ty r j)))
  ds := fun p => enum_sub (T.ds p.1) (T.domainAt s p.1 p.2)
  live := by
    rintro ⟨i,p⟩; obtain ⟨x,h⟩ := T.live_idx s i p; exact ⟨x,h⟩

theorem sub_size (T : Template) (s) (p) : (T.subtemplate s).size p ≤ T.size p.1 :=
  card_sub _ _

theorem unchanged (T : Template) (s i) (p : T.Idx s i)
    (h : T.size i ≤ (T.subtemplate s).size ⟨i,p⟩) :
    p.val = whole ∧ i ≠ s := by
  classical
  have full (x) : T.domainAt s i p x := by
    apply Classical.byContradiction; intro no
    exact Nat.not_lt_of_ge h (card_proper (T.ds i) (T.domainAt s i p) ⟨x,no⟩)
  constructor
  · exact Prod.ext (funext fun x => propext ⟨fun _ => trivial,fun _ => (full x).1⟩)
      (funext fun x => (full x).2)
  · intro e; obtain ⟨x,hx⟩ := p.property.2.2.2.2.1 e
    exact hx (full x)

def transform (T : Template) (s) {K} (f : Op T.B K) (pf : Pres f) :
    Op (T.reduced s) K :=
  fun p x =>
    let y := f p.1 (fun j => (x j).val)
    have h : p.2.val.1 y := p.2.property.1 f pf _ (fun j => (x j).property.1)
    ⟨p.2.val.2 y,p.2.property.2.2.1 y h,p.2.property.2.2.2.1 y⟩

theorem transform_pres (T : Template) (s) {K} (f : Op T.B K) (pf : Pres f) (ne : Nonempty K) :
    Pres (T.transform s f pf) := by
  intro p ts ht
  classical
  obtain ⟨k⟩ := ne
  exact ⟨(ht k).1,(ht k).1 _ (pf p.1 (fun k j => (ts k j).val) fun k => (ht k).2)⟩

def transformTri (T : Template) (s) (f : Tri T.B) (pf : TP f) :
    Tri (T.reduced s) := fun p x y z =>
  let t : Op T.B (Option Bool) := fun i v => f i (v none) (v (some false)) (v (some true))
  have pt : Pres t := fun r _ h => pf r _ _ _ (h none) (h (some false)) (h (some true))
  T.transform s t pt p (fun j => match j with
    | none => x
    | some false => y
    | some true => z)

def subChain (T : Template) (s) (c : Chain T.B) : Chain (T.reduced s) where
  n := c.n
  len := c.len
  d := fun j => T.transformTri s _ (c.poly j)
  poly := by
    intro j p x y z hx hy hz
    exact ⟨hx.1,hx.1 _ (c.poly j p.1 _ _ _ hx.2 hy.2 hz.2)⟩
  idem := fun j p x => Subtype.ext ((congrArg p.2.val.2 (c.idem j p.1 x.val)).trans x.property.2)
  first := fun p x y z => Subtype.ext
    ((congrArg p.2.val.2 (c.first p.1 x.val y.val z.val)).trans x.property.2)
  last := fun p x y z => Subtype.ext
    ((congrArg p.2.val.2 (c.last p.1 x.val y.val z.val)).trans z.property.2)
  even := fun j hj e p x y =>
    ⟨Subtype.ext (congrArg p.2.val.2 (c.even j hj e p.1 x.val y.val).1),
     Subtype.ext (congrArg p.2.val.2 (c.even j hj e p.1 x.val y.val).2)⟩
  odd := fun j hj e p x y => Subtype.ext (congrArg p.2.val.2 (c.odd j hj e p.1 x.val y.val))

theorem sub_ready (T : Template) (s) {k} (ub : ∀ i, T.size i ≤ k) (p : Ready T k) :
    Ready (T.subtemplate s) k := by
  classical
  obtain ⟨f,nf⟩ := p
  obtain ⟨j,_⟩ := f.three
  let g : Operation (T.reduced s) := ⟨f.K,f.finite,f.three,T.transform s f.op f.poly,
    T.transform_pres s f.op f.poly ⟨j⟩,fun p x => Subtype.ext
      ((congrArg p.2.val.2 (f.idem p.1 x.val)).trans x.property.2)⟩
  refine ⟨g,?_⟩
  rintro ⟨i,a⟩ e
  have le : (T.subtemplate s).size ⟨i,a⟩ ≤ T.size i := T.sub_size s _
  have ge : T.size i ≤ (T.subtemplate s).size ⟨i,a⟩ := by rw [e]; exact ub _
  have full := (T.unchanged s i a ge).1
  obtain ⟨x,hx⟩ := nf i ((Nat.le_antisymm ge le).trans e)
  let v : (T.reduced s).D ⟨i,a⟩ := ⟨x,by change a.val.1 x ∧ a.val.2 x = x; rw [full]; exact ⟨trivial,rfl⟩⟩
  refine ⟨v,fun y l => ?_⟩
  have value (w u : (T.reduced s).D ⟨i,a⟩) :
      (g.op ⟨i,a⟩ (spike l w u)).val = a.val.2 (f.op i (spike l w.val u.val)) := by
    apply congrArg a.val.2; apply congrArg (f.op i); funext t
    by_cases h : t=l <;> simp [spike,h]
  exact ⟨Subtype.ext ((value v y).trans ((congrArg a.val.2 (hx y.val l).1).trans v.property.2)),
    Subtype.ext ((value y v).trans ((congrArg a.val.2 (hx y.val l).2).trans y.property.2))⟩
end Template
end KK
