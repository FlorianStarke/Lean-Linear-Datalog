import ConservativeCSP.Paths
namespace ConservativeCSP
namespace Intervals

def bagAt (l : List (List X)) (t : Nat) := l[t]?.getD []

/-- A new occurrence of a variable begins after each bag in which it was absent. -/
noncomputable def epoch (b : Nat → List X) (x : X) : Nat → Nat
  | 0 => 0
  | t+1 => by classical exact if x∈b t then epoch b x t else t+1

theorem epoch_le (b : Nat → List X) (x : X) (t) : epoch b x t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => unfold epoch; split <;> omega

theorem epoch_mono (b : Nat → List X) (x : X) {a c} (ac : a≤c) : epoch b x a ≤ epoch b x c := by
  induction c with
  | zero => have := Nat.eq_zero_of_le_zero ac; subst a; exact Nat.le_refl _
  | succ c ih =>
    by_cases h : a=c+1
    · rw [h]; exact Nat.le_refl _
    · have h' := ih (by omega); have := epoch_le b x c
      rw [epoch]; split <;> omega

theorem epoch_between (b : Nat → List X) (x : X) {a j c} (aj : a≤j) (jc : j<c)
    (eq : epoch b x a = epoch b x c) : x∈b j := by
  classical
  apply Classical.byContradiction; intro no
  have h := epoch_mono b x (show j+1≤c by omega)
  rw [epoch,if_neg no] at h
  have := epoch_le b x a; omega

variable {σ : Sig} (I : Model σ)
abbrev Trace := List (List (Var I))
def live (l : Trace I) (i) (x : I.D i) (g : Nat) := ∃ t, t<l.length ∧
  (⟨i,x⟩ : Var I) ∈ bagAt l t ∧ epoch (bagAt l) ⟨i,x⟩ t = g
abbrev Copy (l : Trace I) (i) := {p : I.D i × Nat // live I l i p.1 p.2}

def canonical (l : Trace I) : Model σ where
  D := Copy I l
  rel := fun r xs => I.rel r (fun j => (xs j).val.1) ∧ ∃ t, t<l.length ∧ ∀ j,
    let v : Var I := ⟨σ.ty r j,(xs j).val.1⟩
    v∈bagAt l t ∧ epoch (bagAt l) v t = (xs j).val.2

def forget (l : Trace I) : Hom (canonical I l) I := ⟨fun _ x => x.val.1,fun _ _ h => h.1⟩
def orig {l : Trace I} (v : Var (canonical I l)) : Var I := ⟨v.1,v.2.val.1⟩
def number {l : Trace I} (v : Var (canonical I l)) := v.2.val.2

noncomputable def tag (l : Trace I) (t : Nat) (ht : t<l.length) (v : {v // v∈bagAt l t}) :
    Var (canonical I l) :=
  ⟨v.val.1,⟨(v.val.2,epoch (bagAt l) v.val t),t,ht,v.property,rfl⟩⟩

noncomputable def canonicalBag (l : Trace I) (t : Nat) : List (Var (canonical I l)) :=
  if ht : t<l.length then (bagAt l t).attach.map (tag I l t ht) else []

theorem in_bag (l : Trace I) (t) (ht : t<l.length) (u : Var (canonical I l)) :
    u ∈ canonicalBag I l t ↔ orig I u∈bagAt l t ∧ epoch (bagAt l) (orig I u) t = number I u := by
  classical
  rw [canonicalBag,dif_pos ht]
  constructor
  · intro h; obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; exact ⟨v.property,rfl⟩
  · rintro ⟨mem,e⟩
    refine List.mem_map.mpr ⟨⟨orig I u,mem⟩,by simp,?_⟩
    rcases u with ⟨i,⟨⟨x,g⟩,h⟩⟩
    change epoch (bagAt l) ⟨i,x⟩ t = g at e
    subst g; rfl

theorem decomposition (l : Trace I) (k) (pos : 0 < l.length) (bound : ∀ b∈l, b.length ≤ k) :
    Nonempty (PathDecomp (canonical I l) k) := by
  refine ⟨⟨l.length,pos,canonicalBag I l,?_,?_,?_,?_⟩⟩
  · intro t ht
    simpa [canonicalBag,ht,bagAt,List.getElem?_eq_getElem ht] using bound l[t] (List.getElem_mem ht)
  · intro v; obtain ⟨t,ht,mem,e⟩ := v.2.property
    exact ⟨t,ht,(in_bag I l t ht v).2 ⟨mem,e⟩⟩
  · intro v a j c aj jc lt ha hc
    obtain ⟨_,ea⟩ := (in_bag I l a (by omega) v).1 ha
    obtain ⟨mc,ec⟩ := (in_bag I l c lt v).1 hc
    apply (in_bag I l j (by omega) v).2
    have low := epoch_mono (bagAt l) (orig I v) aj
    have high := epoch_mono (bagAt l) (orig I v) jc
    refine ⟨?_,by omega⟩
    rcases Nat.lt_or_eq_of_le jc with small | rfl
    · exact epoch_between _ _ aj small (ea.trans ec.symm)
    · exact mc
  · intro r xs hx; obtain ⟨t,ht,h⟩ := hx.2
    exact ⟨t,ht,fun j => (in_bag I l t ht ⟨_,xs j⟩).2 (h j)⟩

theorem finite_vars (l : Trace I) : Enumerated (Var (canonical I l)) := by
  refine ⟨(List.range l.length).flatMap (canonicalBag I l),?_⟩
  intro v
  obtain ⟨t,lt,mem,e⟩ := v.2.property
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr lt,(in_bag I l t lt v).2 ⟨mem,e⟩⟩

theorem replay {B : Model σ} (nonempty : ∀ i, Nonempty (B.D i)) (t : Tape (Var I))
    (h : Hom (canonical I t.flatten) B) : ∃ f g, Runs I B t f g := by
  classical
  let l := t.flatten
  let read (i) (x : I.D i) (n) := if ok : live I l i x n then h.map i ⟨(x,n),ok⟩ else Classical.choice (nonempty i)
  let s (j : Nat) : Assignment I B := fun i x => read i x (epoch (bagAt l) ⟨i,x⟩ j)
  refine ⟨s 0,s (0+l.length),Tape.rebuild (BagRel I B) t s 0 ?_⟩
  intro j hj
  change j < l.length at hj
  have atj : bagAt l j = l[j] := by simp [bagAt,List.getElem?_eq_getElem hj]
  change BagRel I B (l[j]) (s (0+j)) (s (0+j+1))
  simp only [Nat.zero_add]; rw [← atj]
  constructor
  · intro r xs fact inside
    let ys : Tuple (Copy I l) r := fun m => ⟨(xs m,epoch (bagAt l) ⟨_,xs m⟩ j),j,hj,inside m,rfl⟩
    have pres := h.pres r ys ⟨fact,j,hj,fun m => ⟨inside m,rfl⟩⟩
    apply Eq.mp _ pres; apply congrArg (B.rel r); funext m
    have ok : live I l _ (xs m) (epoch (bagAt l) ⟨_,xs m⟩ j) := (ys m).property
    simp [s,read,ok,ys]
  · intro i x mem
    change read i x _ = read i x _
    rw [epoch,if_pos mem]

end Intervals

theorem tapes_to_obstruction {σ : Sig} {B : Model σ} (live : ∀ i, Nonempty (B.D i)) {k} (d : Dual B k) :
    ObstructionDual B k := by
  classical
  intro I ei no
  obtain ⟨t,small,fail⟩ : ∃ t : Tape (Var I), t.bound k ∧ ¬∃ f g, Runs I B t f g := by
    apply Classical.byContradiction; intro h; apply no; apply d I ei
    intro t ht; exact Classical.byContradiction (fun bad => h ⟨t,ht,bad⟩)
  exact ⟨_,Intervals.finite_vars I t.flatten,Intervals.decomposition I t.flatten k t.flatten_pos (Tape.flat_bound small),
    ⟨Intervals.forget I t.flatten⟩,fun ⟨w⟩ => fail (Intervals.replay I live t w)⟩

theorem dual_iff_obstruction {σ : Sig} {B : Model σ} (live : ∀ i, Nonempty (B.D i)) (k : Nat) :
    Dual B k ↔ ObstructionDual B k := ⟨tapes_to_obstruction live,obstruction_to_tapes⟩

theorem pair_to_pathwidth (base : NUBase) (T : Template) (pairs : PairCondition T.B) : PathwidthDuality T.B := by
  obtain ⟨k,d⟩ := pair_to_bounded base T pairs
  exact ⟨k,tapes_to_obstruction T.live d⟩
/-- Proposition prop:transfer in the manuscript's width convention. Bag capacity is
width plus one, hence the conclusion has capacity (t+j+1)+1. -/
theorem obstruction_transfer {σ : Sig} {B : Model σ} {q : Bin B}
    (qp : BP q) (qc : BC q) {i} {c d : B.D i} (arrow : Arrow q i c d)
    (finite : ∀ i, Enumerated (B.D i)) (live : ∀ i, Nonempty (B.D i)) {j t : Nat}
    (lift : ObstructionDual (liftTarget q) (j+1)) (lists : ObstructionDual (minus B i) (t+1)) :
    ObstructionDual B ((t+j+1)+1) := by
  have result := tapes_to_obstruction live (transfer qp qc arrow finite (obstruction_to_tapes lift) (obstruction_to_tapes lists))
  have width : (t+1)+(j+1)=(t+j+1)+1 := by omega
  rwa [width] at result
end ConservativeCSP
