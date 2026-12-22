import ConservativeCSP.Finite
namespace ConservativeCSP
variable {σ : Sig} {B I : Model σ}

def listSig (σ : Sig) (K : σ.S → Type) : Sig where
  S := Sigma K
  R := (r : σ.R) × ((j : Fin (σ.ar r)) → K (σ.ty r j))
  ar := fun p => σ.ar p.1
  ty := fun p j => ⟨σ.ty p.1 j,p.2 j⟩

abbrev Lists (B : Model σ) (K : σ.S → Type) := ∀ i, K i → B.D i → Prop
def listTarget {K} (L : Lists B K) : Model (listSig σ K) where
  D := fun p => { d : B.D p.1 // L p.1 p.2 d }
  rel := fun p a => B.rel p.1 (fun j => (a j).val)
def listInput {K : σ.S → Type} (I : Model σ) (sel : ∀ i, I.D i → K i) : Model (listSig σ K) where
  D := fun p => { x : I.D p.1 // sel p.1 x = p.2 }
  rel := fun p xs => I.rel p.1 (fun j => (xs j).val)

def eraseListHom {K} {L : Lists B K} {sel} (h : Hom (listInput I sel) (listTarget L)) : Hom I B where
  map := fun i x => (h.map ⟨i,sel i x⟩ ⟨x,rfl⟩).val
  pres := fun r x hx => h.pres ⟨r,fun j => sel _ (x j)⟩ (fun j => ⟨x j,rfl⟩) hx

theorem enum_listVars {K : σ.S → Type} (sel : ∀ i, I.D i → K i) (ei : Enumerated (Var I)) :
    Enumerated (Var (listInput I sel)) := by
  apply enum_image ei (fun v => (⟨⟨v.1,sel _ v.2⟩,⟨v.2,rfl⟩⟩ : Var (listInput I sel)))
  have hh (i) (x : I.D i) (k) (e : sel i x = k) :
      (⟨⟨i,sel i x⟩,⟨x,rfl⟩⟩ : Var (listInput I sel)) = ⟨⟨i,k⟩,⟨x,e⟩⟩ := by cases e; rfl
  rintro ⟨⟨i,k⟩,⟨x,h⟩⟩; exact ⟨⟨i,x⟩,hh i x k h⟩

theorem guarded_transfer {K} (L : Lists B K) (sel : ∀ i, I.D i → K i)
    (inh : ∀ i x, B.D i → ∃ d, L i (sel i x) d) (G : Replacement I B) {k w}
    (cert : ∀ v : Var I, Guard I B w v (fun f => L _ (sel v.1 v.2) (G.applyMap f _ v.2)))
    (d : Dual (listTarget L) k) (ei : Enumerated (Var I)) (pass : Passes I B (k+w)) :
    Nonempty (Hom I B) := by
  classical
  let src := listInput I sel
  let dst := listTarget L
  let forget (v : Var src) : Var I := ⟨v.1.1,v.2.val⟩
  let prop (v : Var I) (b : B.D v.1) := L _ (sel _ v.2) (G.map _ v.2 b)
  let choose (i) (x : I.D i) (y : B.D i) : {a // L i (sel i x) a} :=
    if h : L i (sel i x) y then ⟨y,h⟩ else ⟨_,Classical.choose_spec (inh i x y)⟩
  let proj (a : Assignment I B) : Assignment src dst := fun p z =>
    ⟨(choose p.1 z.val (G.applyMap a p.1 z.val)).val, by
      exact Eq.mp (congrArg (fun k => L p.1 k (choose p.1 z.val (G.applyMap a p.1 z.val)).val) z.property) (choose ..).property⟩
  have proj_val (a : Assignment I B) (v : Var src) (h : prop (forget v) (a _ v.2.val)) :
      (proj a v.1 v.2).val = G.applyMap a _ v.2.val := by
    change (choose _ _ _).val = _; simp [choose,prop,forget,Replacement.applyMap] at *
    rw [dif_pos h]
  have step (l : List (Var src)) (hl : l.length ≤ k) :
      ∃ u : Tape (Var I), u.bound (k+w) ∧ ∀ f g, Runs I B u f g →
          BagRel src dst l (proj f) (proj g) := by
    obtain ⟨u,hu,gu⟩ := guardBag w k prop cert (l.map forget) (by simpa using hl)
    refine ⟨u,hu,?_⟩
    intro f g run
    obtain ⟨⟨loc,eq⟩,keep⟩ := gu f g run
    have mem {v : Var src} (h : v ∈ l) : forget v ∈ l.map forget := List.mem_map.mpr ⟨v,h,rfl⟩
    constructor
    · intro r ts ht inside
      have valid := G.local loc r.1 (fun j => (ts j).val) ht (fun j => mem (inside j))
      have e : (fun j => (proj f _ (ts j)).val) = (fun j => G.applyMap f _ (ts j).val) :=
        funext (fun j => proj_val f _ (keep _ (mem (inside j))))
      exact Eq.mp (congrArg (B.rel r.1) e.symm) valid
    · intro p z hz
      have a := eq _ _ (mem hz)
      apply Subtype.ext
      change (choose _ _ (G.map _ z.val (f _ z.val))).val = (choose _ _ (G.map _ z.val (g _ z.val))).val
      rw [a]
  let F (l : List (Var src)) := if h : l.length ≤ k then Classical.choose (step l h) else .bag []
  have spec (l : List (Var src)) (h : l.length ≤ k) :
      (F l).bound (k+w) ∧ ∀ f g, Runs I B (F l) f g → BagRel src dst l (proj f) (proj g) := by
    simpa [F,h] using Classical.choose_spec (step l h)
  apply fun (v : Nonempty (Hom src dst)) => v.elim (fun h => ⟨eraseListHom h⟩)
  apply d src (enum_listVars sel ei)
  intro t ht
  obtain ⟨f,g,run⟩ := pass (t.subst F) (Tape.bound_subst ht (fun l h => (spec l h).1))
  refine ⟨proj f,proj g,?_⟩
  induction t generalizing f g with
  | bag l => exact (spec l ht).2 f g run
  | seq u v a b =>
    obtain ⟨z,p,q⟩ := run
    exact ⟨proj z,a ht.1 _ _ p,b ht.2 _ _ q⟩

def ProperIndex (B : Model σ) (s i : σ.S) :=
  {L : B.D i → Prop // (i = s → (∃ x, L x) ∧ (∃ x, ¬ L x)) ∧ (i ≠ s → ∀ x, L x)}
def properLists (B : Model σ) (s : σ.S) : Lists B (ProperIndex B s) := fun _ p => p.val
abbrev minus (B : Model σ) (s : σ.S) := listTarget (properLists B s)

theorem simultaneous {s} {c d : B.D s} {q : Bin B} (ar : Arrow q s c d)
    (ei : Enumerated (Var I)) (es : Enumerated (B.D s)) :
    ∃ G : Replacement I B, ∀ x : I.D s, Nonempty (PinSol q s c d x) → ShortImage es (G.map s x) := by
  classical
  have aux (l : List (I.D s)) : ∃ G : Replacement I B, ∀ x ∈ l, Nonempty (PinSol q s c d x) →
      ShortImage es (G.map s x) := by
    induction l with
    | nil => exact ⟨.id,by simp⟩
    | cons x l ih =>
      obtain ⟨g,good⟩ := ih
      by_cases yes : Nonempty (PinSol q s c d x)
      · let f := unpin (Classical.choice yes)
        refine ⟨f.toReplacement.comp g,?_⟩
        intro y hy ok
        rcases List.mem_cons.mp hy with rfl | hy
        · have e := collision (Classical.choice yes)
          exact short_pre (g.map s y) (f := f.map s y) (short_collision es ar.1 (e.1.trans e.2.symm))
        · exact short_post (f.map s y) (f := g.map s y) (good y hy ok)
      · exact ⟨g,fun y hy ok => good y (by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (yes ok).elim
          · exact hy) ok⟩
  let e := enum_fibre ei s
  obtain ⟨g,good⟩ := aux (listing e)
  exact ⟨g,fun x => good x (covers e x)⟩

/-- Proposition prop:transfer in bag-size units. The outer bag already holds the root. -/
theorem transfer {q : Bin B} (qp : BP q) (qc : BC q) {s} {c d : B.D s}
    (ar : Arrow q s c d) (eb : ∀ i, Enumerated (B.D i)) {j k}
    (liftDual : Dual (liftTarget q) j) (listDual : Dual (minus B s) k) :
    Dual B (k+j) := by
  classical
  intro I ei pass
  obtain ⟨G,short⟩ := simultaneous ar ei (eb s)
  let Ls (x : I.D s) (z : B.D s) := if Nonempty (PinSol q s c d x) then ∃ a, G.map s x a = z else z ≠ d
  have live (x : I.D s) : ∃ z, Ls x z := by
    dsimp [Ls]; split
    · exact ⟨_,c,rfl⟩
    · exact ⟨c,ar.1⟩
  have misses (x : I.D s) : ∃ z, ¬ Ls x z := by
    dsimp [Ls]; split
    next h => exact short_omits (short x h)
    next => exact ⟨d,fun h => h rfl⟩
  let sel (i) (x : I.D i) : ProperIndex B s i :=
    if h : i = s then Eq.mp (congrArg (ProperIndex B s) h.symm) (show ProperIndex B s s from
      ⟨Ls (h ▸ x),fun _ => ⟨live _,misses _⟩,fun n => (n rfl).elim⟩)
    else ⟨fun _ => True,fun e => (h e).elim,fun _ _ => True.intro⟩
  apply guarded_transfer (properLists B s) sel _ G (w := j) _ listDual ei pass
  · intro i x a; by_cases h : i = s
    · subst i; simpa [sel,properLists] using live x
    · exact ⟨a,by simp [sel,properLists,h]⟩
  · rintro ⟨i,x⟩; by_cases h : i = s
    · subst i
      by_cases ok : Nonempty (PinSol q s c d x)
      · refine ⟨.bag [],Nat.zero_le _,?_⟩
        intro a b run; simp [properLists,sel,Ls,ok,Replacement.applyMap]
      · let guard := rootedTest qp qc ar x liftDual ei eb ok
        refine ⟨guard.test,guard.small,?_⟩
        intro a b run
        have preservation (u : Tape (Var I)) {a b} (r : Runs I B u a b) :
            Runs I B u (G.applyMap a) (G.applyMap b) := by
          induction u generalizing a b with
          | bag l => exact ⟨G.local r.1, fun i x hx => congrArg (G.map i x) (r.2 i x hx)⟩
          | seq v w ih jh => obtain ⟨z,r,t⟩ := r; exact ⟨G.applyMap z,ih r,jh t⟩
        simpa [sel,properLists,Ls,ok] using guard.forces _ _ (preservation _ run)
    · exact ⟨.bag [],Nat.zero_le _,by intros; simp [properLists,sel,h]⟩
end ConservativeCSP
