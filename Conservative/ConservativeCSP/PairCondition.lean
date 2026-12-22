import ConservativeCSP.EmptySorts
import ConservativeCSP.SmallUnary
namespace ConservativeCSP
variable {σ : Sig} {B : Model σ}

/-- The pair condition as stated in the paper. Each witness preserves the
entire structure. The identity it satisfies is required only on the chosen pair. -/
def PairProperty (B : Model σ) := ∀ i (a b : B.D i), a≠b →
  ∃ t : Tri B, TP t ∧ (Table a b t maj ∨ Table a b t blocker ∨ Table a b t dual)

theorem pair_property_iff (cons : ∀ t : Tri B, TP t → TC t) : PairProperty B ↔ PairCondition B := by
  constructor
  · intro h i a b ne; obtain ⟨t,tp,tab⟩ := h i a b ne; exact ⟨t,tp,cons t tp,tab⟩
  · intro h i a b ne; obtain ⟨t,tp,_,tab⟩ := h i a b ne; exact ⟨t,tp,tab⟩

def NamesUnary (B : Model σ) (i : σ.S) (p : B.D i → Prop) := ∃ r : σ.R, σ.ar r=1 ∧
  ∃ sorts : ∀ j, σ.ty r j=i, ∀ xs, B.rel r xs ↔ ∀ j, p (sorts j ▸ xs j)
def NamesAllUnaries (B : Model σ) := ∀ i p, NamesUnary B i p

private theorem tri_cast (t : Tri B) {i j} (e : j=i) (a b c : B.D i) :
    (e ▸ t j (e.symm ▸ a) (e.symm ▸ b) (e.symm ▸ c) : B.D i)=t i a b c := by cases e; rfl

theorem ternary_conservative (named : NamesAllUnaries B) (t : Tri B) (tp : TP t) : TC t := by
  intro i a b c
  let p (v : B.D i) := v=a ∨ v=b ∨ v=c
  obtain ⟨r,ar,sorts,rel⟩ := named i p
  let const (x : B.D i) : Tuple B.D r := fun j => (sorts j).symm ▸ x
  have inverse {j} (e : j=i) (x : B.D i) : (e ▸ (e.symm ▸ x : B.D j) : B.D i)=x := by cases e; rfl
  have represents (x) (hx : p x) : B.rel r (const x) := (rel _).2 (by
    intro j; change p (sorts j ▸ ((sorts j).symm ▸ x : B.D (σ.ty r j)))
    rw [inverse]; exact hx)
  have pres := tp r _ _ _ (represents a (.inl rfl)) (represents b (.inr (.inl rfl))) (represents c (.inr (.inr rfl)))
  let j : Fin (σ.ar r) := ⟨0,by omega⟩
  have result := (rel _).1 pres j
  change p (sorts j ▸ t (σ.ty r j) ((sorts j).symm ▸ a) ((sorts j).symm ▸ b) ((sorts j).symm ▸ c)) at result
  rw [tri_cast] at result; exact result

/-- Theorem th:typedpair phrased with the manuscript's signature and pair hypotheses. -/
theorem typed_pair_theorem (bkw : OneSortedNU) (B : Model σ) (ss : Enumerated σ.S)
    (rs : Enumerated σ.R) (ds : ∀ i, Enumerated (B.D i)) (cons : NamesAllUnaries B)
    (pairs : PairProperty B) : PathwidthDuality B :=
  many_sorted_pathwidth bkw B ss rs ds ((pair_property_iff (ternary_conservative cons)).1 pairs)

namespace Ordinary
theorem small_ternary_conservative {L} {B : Structure L} (named : SmallUnary B) (t : Tri B.model) (tp : TP t) : TC t := by
  intro i a b c; cases i
  obtain ⟨r,ar,rel⟩ := named [a,b,c] (by change 3 ≤ 3; decide)
  have pr := tp r (fun _ => a) (fun _ => b) (fun _ => c)
    ((rel _).2 (fun _ => by simp)) ((rel _).2 (fun _ => by simp)) ((rel _).2 (fun _ => by simp))
  simpa using (rel _).1 pr ⟨0,by omega⟩
end Ordinary
end ConservativeCSP
