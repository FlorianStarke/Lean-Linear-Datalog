import ConservativeCSP.NearUnanimity
namespace ConservativeCSP
variable {σ : Sig} {B : Model σ}

def rowBase (q : Bin B) (qc : BC q) (i) (c : B.D i) : (liftTarget q).D ⟨i,c⟩ :=
  ⟨c,c,diag qc i c⟩
theorem row_arrow {q : Bin B} (qc : BC q) {i} {c : B.D i} (v : (liftTarget q).D ⟨i,c⟩)
    (h : v.val ≠ c) : Arrow q i c v.val := by
  obtain ⟨a,ha⟩ := v.property
  rcases qc i c a with e | e
  · exact (h (ha.symm.trans e)).elim
  · exact ⟨h.symm,(ha.symm.trans e) ▸ ha⟩

theorem row_join {q : Bin B} (qc : BC q) (asym : Asym q) {i} {c : B.D i}
    (a b : (liftTarget q).D ⟨i,c⟩) (e : q i a.val b.val = c) : a.val = c ∧ b.val = c := by
  rcases qc i a.val b.val with left | right
  · have ac := left.symm.trans e
    by_cases bc : b.val = c
    · exact ⟨ac,bc⟩
    · have h := (row_arrow qc b bc).2
      rw [ac,h] at e; exact (bc e).elim
  · have bc := right.symm.trans e
    by_cases ac : a.val = c
    · exact ⟨ac,bc⟩
    · rw [bc] at e
      exact (asym i c a.val (row_arrow qc a ac) ⟨ac,e⟩).elim

theorem fold_in {α β} (p : α → Prop) (s : α → β → α) (l : List β) (a : α)
    (ha : p a) (step : ∀ a b, b ∈ l → p a → p (s a b)) : p (l.foldl s a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    exact ih _ (step _ b (.head _) ha) (fun u v hv => step u v (.tail _ hv))

theorem fold_last {α β} (p : α → Prop) (s : α → β → α) (l : List β) (a : α) (z : β)
    (hz : z ∈ l) (sticky : ∀ a b, p a → p (s a b)) (hit : ∀ a, p (s a z)) :
    p (l.foldl s a) := by
  induction l generalizing a with
  | nil => simp at hz
  | cons b l ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fold_in p s l _ (hit a) (fun x y _ => sticky x y)
    · exact ih _ hz

noncomputable def distinctPairs (n : Nat) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x,y)))).filter (fun p => p.1 != p.2)
@[simp] theorem mem_distinctPairs {n} (x y : Fin n) : (x,y) ∈ distinctPairs n ↔ x ≠ y := by
  simp [distinctPairs,List.mem_flatMap,List.finRange,List.mem_ofFn]

theorem two_away {n : Nat} (a : Fin (n+3)) :
    ∃ u v : Fin (n+3), u ≠ v ∧ u ≠ a ∧ v ≠ a := by
  let i : Fin (n+3) := ⟨0,by omega⟩
  let j : Fin (n+3) := ⟨1,by omega⟩
  let k : Fin (n+3) := ⟨2,by omega⟩
  have ab : i ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  have ac : i ≠ k := by intro e; have : 0 = 2 := congrArg Fin.val e; omega
  have bc : j ≠ k := by intro e; have : 1 = 2 := congrArg Fin.val e; omega
  by_cases ai : a = i
  · subst a; exact ⟨j,k,bc,ab.symm,ac.symm⟩
  by_cases aj : a = j
  · subst a; exact ⟨i,k,ac,ab,bc.symm⟩
  exact ⟨i,j,ab,Ne.symm ai,Ne.symm aj⟩

/-- Lemmas 5.3 and 5.4. The accumulator starts at the distinguished tuple,
which belongs to every tagged relation. Its eventual conservativity is proved separately. -/
theorem pointed_operation {q : Bin B} (qc : BC q) (qp : BP q) (asym : Asym q)
    {t : Tri B} (tp : TP t) (tc : TC t) (point : ∀ i c d, Arrow q i c d → PointEq t i c d)
    (eb : ∀ i, Enumerated (B.D i)) (n : Nat) (bound : ∀ i, (listing (eb i)).length ≤ n) :
    ∃ f : Operation (liftTarget q), ∀ p d, NU f.op p (rowBase q qc p.1 p.2) d := by
  classical
  let N := n+3
  let C (p : (liftSig B).S) := rowBase q qc p.1 p.2
  let join (p : (liftSig B).S) (a b : (liftTarget q).D p) : (liftTarget q).D p :=
    ⟨q p.1 a.val b.val,by rcases qc p.1 a.val b.val with h | h <;> rw [h]; exact a.property; exact b.property⟩
  let meet (p : (liftSig B).S) (a b : (liftTarget q).D p) : (liftTarget q).D p :=
    ⟨t p.1 p.2 a.val b.val,by
      rcases tc p.1 p.2 a.val b.val with h | h | h <;> rw [h]
      · exact (C p).property
      · exact a.property
      · exact b.property⟩
  have meet_eq (p : (liftSig B).S) (d : (liftTarget q).D p) :
      meet p (C p) d = C p ∧ meet p d (C p) = C p ∧ meet p d d = d := by
    have H : PointEq t p.1 p.2 d.val := by
      by_cases e : d.val = p.2
      · rw [e]; have := tc p.1 p.2 p.2 p.2; unfold PointEq; grind
      · exact point _ _ _ (row_arrow qc d e)
    exact ⟨Subtype.ext H.1,Subtype.ext H.2.1,Subtype.ext H.2.2⟩
  let step (p : (liftSig B).S) (x : Fin N → (liftTarget q).D p) (a : (liftTarget q).D p)
      (z : Fin N × Fin N) := join p a (meet p (x z.1) (x z.2))
  let f : Op (liftTarget q) (Fin N) := fun p x => (distinctPairs N).foldl (step p x) (C p)
  have conservative : Cons f := by
    intro p xs
    let acceptable (a : (liftTarget q).D p) := a = C p ∨ ∃ k, a = xs k
    have range : acceptable (f p xs) := by
      apply fold_in acceptable (step p xs) _ _ (.inl rfl)
      intro a z _ ha
      rcases qc p.1 a.val (meet p (xs z.1) (xs z.2)).val with h | h
      · rw [show step p xs a z = a from Subtype.ext h]; exact ha
      · have ht := tc p.1 p.2 (xs z.1).val (xs z.2).val
        rcases ht with e | e | e
        · exact .inl (Subtype.ext (h.trans e))
        · exact .inr ⟨z.1,Subtype.ext (h.trans e)⟩
        · exact .inr ⟨z.2,Subtype.ext (h.trans e)⟩
    rcases range with eq | hit
    · by_cases occurs : ∃ k, C p = xs k
      · exact eq ▸ occurs
      · obtain ⟨u,v,ne,e⟩ := repeat_entry (eb p.1) (N := N) (by have := bound p.1; dsimp [N]; omega)
            (fun k => (xs k).val)
        have ev : xs u = xs v := Subtype.ext e
        have nz : xs v ≠ C p := fun h => occurs ⟨v,h.symm⟩
        have no : f p xs ≠ C p := by
          apply fold_last (fun a => a ≠ C p) (step p xs) _ _ (u,v) ((mem_distinctPairs u v).2 ne)
          · intro a z ha he; exact ha (Subtype.ext (row_join qc asym _ _ (congrArg Subtype.val he)).1)
          · intro a he
            have he' : (meet p (xs u) (xs v)).val = p.2 :=
              (row_join qc asym a (meet p (xs u) (xs v)) (congrArg Subtype.val he)).2
            rw [ev,(meet_eq p (xs v)).2.2] at he'; exact nz (Subtype.ext he')
        exact (no eq).elim
    · exact hit
  have poly : Pres f := by
    intro r ts ht
    cases r with
    | unary i c L =>
      obtain ⟨k,e⟩ := conservative ⟨i,c⟩ (fun k => ts k (0 : Fin 1))
      change L (f ⟨i,c⟩ (fun k => ts k (0 : Fin 1))).val; rw [e]; exact ht k
    | tag r c h =>
      let S (l : List (Fin N × Fin N)) (a : Tuple (liftTarget q).D (.tag r c h)) :=
        fun j => l.foldl (step ⟨σ.ty r j,c j⟩ (fun k => ts k j)) (a j)
      have fold (l : List (Fin N × Fin N)) (a : Tuple (liftTarget q).D (.tag r c h))
          (ha : B.rel r (fun j => (a j).val)) : B.rel r (fun j => (S l a j).val) := by
        induction l generalizing a with
        | nil => exact ha
        | cons z l ih => exact ih _ (qp r _ _ ha (tp r _ _ _ h (ht z.1) (ht z.2)))
      exact fold (distinctPairs N) (fun j => C ⟨σ.ty r j,c j⟩) h
  have three : ∃ a b c : Fin N, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨⟨0,by dsimp [N]; omega⟩,⟨1,by dsimp [N]; omega⟩,⟨2,by dsimp [N]; omega⟩,?_,?_,?_⟩ <;>
      intro e <;> have he := congrArg Fin.val e <;> simp at he
  refine ⟨⟨Fin N,enumFin N,three,f,poly,conservative⟩,?_⟩
  intro p d pos
  constructor
  · change f p (spike pos (C p) d) = C p
    apply fold_in (fun a => a = C p) _ _ _ rfl
    intro a z hz ha
    obtain ⟨u,v⟩ := z
    have ne := (mem_distinctPairs u v).1 hz
    have mm : meet p (spike pos (C p) d u) (spike pos (C p) d v) = C p := by
      by_cases hu : u = pos <;> by_cases hv : v = pos <;> simp_all [spike]
    change join p a _ = _
    rw [ha,mm]; exact Subtype.ext (diag qc ..)
  · change f p (spike pos d (C p)) = d
    by_cases same : C p = d
    · rw [← same]; apply (nu_same conservative p (C p) pos).1
    obtain ⟨u,v,ne,hu,hv⟩ := two_away pos
    have no : f p (spike pos d (C p)) ≠ C p := by
      apply fold_last (fun a => a ≠ C p) _ _ _ (u,v) ((mem_distinctPairs u v).2 ne)
      · intro a z ha he
        exact ha (Subtype.ext (row_join qc asym a _ (congrArg Subtype.val he)).1)
      · intro a he
        have hit := (row_join qc asym a _ (congrArg Subtype.val he)).2
        change (meet p (spike pos d (C p) u) (spike pos d (C p) v)).val = p.2 at hit
        rw [spike_other hu,spike_other hv,(meet_eq p d).2.2] at hit
        exact same (Subtype.ext hit.symm)
    obtain ⟨k,e⟩ := conservative p (spike pos d (C p))
    by_cases h : k = pos
    · exact (no (by simpa [h] using e)).elim
    · simpa [spike_other h] using e
end ConservativeCSP
