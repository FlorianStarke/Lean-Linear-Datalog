import ConservativeCSP.Main
namespace ConservativeCSP
variable {σ : Sig} {P I B : Model σ}

/-- A path decomposition in the usual running-intersection formulation.
Only indices strictly below the number of bags are used. -/
structure PathDecomp (P : Model σ) (k : Nat) where
  n : Nat
  positive : 0 < n
  bag : Nat → List (Var P)
  small : ∀ t, t<n → (bag t).length ≤ k
  cover : ∀ v, ∃ t, t<n ∧ v ∈ bag t
  convex : ∀ v a b c, a≤b → b≤c → c<n → v∈bag a → v∈bag c → v∈bag b
  facts : ∀ r x, P.rel r x → ∃ t, t<n ∧ ∀ j, (⟨σ.ty r j,x j⟩ : Var P) ∈ bag t

def ObstructionDual (B : Model σ) (k : Nat) := ∀ I : Model σ, Enumerated (Var I) →
  ¬ Nonempty (Hom I B) → ∃ P : Model σ, Enumerated (Var P) ∧ Nonempty (PathDecomp P k) ∧
    Nonempty (Hom P I) ∧ ¬ Nonempty (Hom P B)
def PathwidthDuality (B : Model σ) := ∃ k, ObstructionDual B k

namespace Tape
def encode (b : Nat → List X) (o : Nat) : Nat → Tape X
  | 0 => .bag []
  | n+1 => .seq (.bag (b o)) (encode b (o+1) n)

theorem encode_bound (b : Nat → List X) (k o n) (h : ∀ j, j<n → (b (o+j)).length ≤ k) :
    (encode b o n).bound k := by
  induction n generalizing o with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n),ih (o+1) ?_⟩
    intro j hj; simpa [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) (by omega)

theorem snapshots {Q : Type} (R : List X → Q → Q → Prop) (b : Nat → List X) (o n) {f g}
    (h : (encode b o n).Run R f g) : ∃ s : Nat → Q, s 0 = f ∧
    ∀ j, j<n → R (b (o+j)) (s j) (s (j+1)) := by
  induction n generalizing f o with
  | zero => exact ⟨fun _ => f,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨z,hz,rest⟩ := h
    obtain ⟨s,first,ss⟩ := ih (o+1) rest
    refine ⟨fun j => Nat.casesOn j f s,rfl,?_⟩
    intro j hj
    cases j with
    | zero => simpa [first] using hz
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1 j] using ss j (by omega)

def flatten : Tape X → List (List X)
  | .bag l => [l]
  | .seq u v => u.flatten ++ v.flatten

theorem flatten_pos (t : Tape X) : 0 < t.flatten.length := by
  induction t with
  | bag l => simp [flatten]
  | seq u v hu hv => simp only [flatten,List.length_append]; omega

theorem flat_bound {t : Tape X} {k} (h : t.bound k) : ∀ l ∈ t.flatten, l.length ≤ k := by
  induction t with
  | bag l => simpa [flatten] using h
  | seq u v a b => intro l mem; exact (List.mem_append.mp mem).elim (a h.1 l) (b h.2 l)

theorem rebuild {Q : Type} (R : List X → Q → Q → Prop) (t : Tape X) (s : Nat → Q) (o)
    (h : ∀ (j : Nat) (hj : j<t.flatten.length), R (t.flatten[j]) (s (o+j)) (s (o+j+1))) :
    t.Run R (s o) (s (o+t.flatten.length)) := by
  induction t generalizing o with
  | bag l => simpa [flatten] using h 0 (by simp [flatten])
  | seq u v a b =>
    refine ⟨s (o+u.flatten.length),a o ?_,?_⟩
    · intro j hj
      have hh := h j (by simp [flatten]; omega)
      simpa only [flatten,List.getElem_append_left hj] using hh
    · have h' := b (o+u.flatten.length) (by
        intro j hj
        have hh := h (u.flatten.length+j) (by simp [flatten]; omega)
        simpa [flatten,List.getElem_append_right,Nat.add_assoc] using hh)
      simpa [flatten,Nat.add_assoc] using h'
end Tape

theorem solve_path (pass : Passes I B k) (p : PathDecomp P k) (e : Hom P I) : Nonempty (Hom P B) := by
  classical
  let image (v : Var P) : Var I := ⟨v.1,e.map v.1 v.2⟩
  let b t := (p.bag t).map image
  obtain ⟨f,g,run⟩ := pass (Tape.encode b 0 p.n) (Tape.encode_bound b k 0 p.n (by
    intro j hj; simpa [b] using p.small j hj))
  obtain ⟨s,_,steps⟩ := Tape.snapshots (BagRel I B) b 0 p.n run
  have step (t) (lt : t<p.n) : BagRel I B (b t) (s t) (s (t+1)) := by simpa using steps t lt
  have stable (v : Var P) (a c) (ac : a≤c) (lt : c<p.n) (ha : v∈p.bag a) (hc : v∈p.bag c) :
      s a v.1 (e.map v.1 v.2) = s c v.1 (e.map v.1 v.2) := by
    have go (b') (ab : a≤b') (bc : b'≤c) : s a v.1 (e.map v.1 v.2) = s b' v.1 (e.map v.1 v.2) := by
      induction b' with
      | zero => have := Nat.eq_zero_of_le_zero ab; subst a; rfl
      | succ j ih =>
        by_cases eq : a=j+1
        · rw [eq]
        · exact (ih (by omega) (by omega)).trans ((step j (by omega)).2 _ _
            (List.mem_map.mpr ⟨v,p.convex v a j c (by omega) (by omega) lt ha hc,rfl⟩))
    exact go c ac (Nat.le_refl _)
  let time (v : Var P) := Classical.choose (p.cover v)
  have pick (v : Var P) : time v < p.n ∧ v∈p.bag (time v) := Classical.choose_spec (p.cover v)
  let val (i) (x : P.D i) := s (time ⟨i,x⟩) i (e.map i x)
  have readAt (v : Var P) (t) (lt : t<p.n) (hv : v∈p.bag t) : val v.1 v.2 = s t v.1 (e.map v.1 v.2) := by
    rcases Nat.le_total (time v) t with le | le
    · exact stable v _ _ le lt (pick v).2 hv
    · exact (stable v _ _ le (pick v).1 hv (pick v).2).symm
  refine ⟨⟨val,?_⟩⟩
  intro r xs hx
  obtain ⟨t,lt,inside⟩ := p.facts r xs hx
  have loc := (step t lt).1 r _ (e.pres r xs hx) (fun j => List.mem_map.mpr ⟨_,inside j,rfl⟩)
  exact Eq.mp (congrArg (B.rel r) (funext (fun j => (readAt ⟨_,xs j⟩ t lt (inside j)).symm))) loc

theorem obstruction_to_tapes {k} (d : ObstructionDual B k) : Dual B k := by
  classical
  intro I ei pass; apply Classical.byContradiction; intro no
  obtain ⟨P,_,⟨path⟩,⟨map⟩,fail⟩ := d I ei no
  exact fail (solve_path pass path map)
end ConservativeCSP
