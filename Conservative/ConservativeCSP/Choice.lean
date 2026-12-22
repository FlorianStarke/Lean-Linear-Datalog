import ConservativeCSP.Pointed
namespace ConservativeCSP
variable {σ : Sig} {B : Model σ}

def asOperation (g : Tri B) (gp : TP g) (gc : TC g) : Operation B where
  K := Fin 3
  finite := enumFin 3
  three := ⟨0,1,2,by decide,by decide,by decide⟩
  op := fun i f => g i (f 0) (f 1) (f 2)
  poly := fun r xs h => gp r _ _ _ (h 0) (h 1) (h 2)
  cons := by
    intro i f; rcases gc i (f 0) (f 1) (f 2) with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩

theorem majority_nu {g : Tri B} (gp : TP g) (gc : TC g) {i} {a b : B.D i} (tab : Table a b g maj) :
    NU (asOperation g gp gc).op i a b := by
  classical
  change ∀ p : Fin 3, g i (spike p a b 0) (spike p a b 1) (spike p a b 2) = a ∧
    g i (spike p b a 0) (spike p b a 1) (spike p b a 2) = b
  intro p
  have cases' : p = (0 : Fin 3) ∨ p = 1 ∨ p = 2 := by omega
  rcases cases' with rfl | rfl | rfl
  all_goals simp only [spike, if_neg (by decide : (0 : Fin 3) ≠ 1),
    if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
    if_neg (by decide : (2 : Fin 3) ≠ 1)]
  all_goals constructor <;> first
    | exact tab true false false | exact tab false true false | exact tab false false true
    | exact tab false true true | exact tab true false true | exact tab true true false

theorem asymmetric_candidate (pairs : PairCondition B) {i} {a b : B.D i} (ne : a ≠ b)
    (bad : ¬∃ f : Operation B, NU f.op i a b) :
    ∃ r : Bin B, BP r ∧ BC r ∧ Moves r ∧ Asym r := by
  obtain ⟨g,gp,gc,h⟩ := pairs i a b ne
  let f := minor g false true true
  have fp := minor_pres gp false true true
  have fc := minor_cons gc false true true
  have rp : BP (rev f) := fun r x y hx hy => fp r y x hy hx
  have rc : BC (rev f) := fun j u v => (fc j v u).symm
  refine ⟨cap f (rev f),cap_pres fp rp,cap_cons fc rc,?_,asymmetricPart fc⟩
  rcases h with m | m | m
  · exact (bad ⟨_,majority_nu gp gc m⟩).elim
  · exact ⟨i,a,b,(cap_arrow fc rc i a b).2 ⟨⟨ne,m false true true⟩,⟨ne,m true false false⟩⟩⟩
  · exact ⟨i,b,a,(cap_arrow fc rc i b a).2 ⟨⟨ne.symm,m true false false⟩,⟨ne.symm,m false true true⟩⟩⟩

theorem minimal_below (ss : Enumerated σ.S) (ds : ∀ i, Enumerated (B.D i))
    {r : Bin B} (rp : BP r) (rc : BC r) (rm : Moves r) :
    ∃ q : Bin B, BP q ∧ BC q ∧ Moves q ∧ Contained q r ∧ Minimal q := by
  classical
  let e := enum_pairs ss ds
  let pred (q : Bin B) (x : Pair B) := decide (Arrow q x.1 x.2.1 x.2.2)
  let marked (q : Bin B) := (listing e).filter (pred q)
  let cand (q : Bin B) := BP q ∧ BC q ∧ Moves q ∧ Contained q r
  have hr : cand r := ⟨rp,rc,rm,fun _ _ _ h => h⟩
  obtain ⟨q,⟨qp,qc,qm,sub⟩,least⟩ := minimum (fun q => (marked q).length) cand hr
  refine ⟨q,qp,qc,qm,sub,?_⟩
  intro h hp hc hm hq i a b ar
  apply Classical.byContradiction; intro no
  have he : cand h := ⟨hp,hc,hm,fun j x y ha => sub j x y (hq j x y ha)⟩
  have low := least h he
  have eq : (marked q).filter (pred h) = marked h := by
    dsimp [marked]; rw [List.filter_filter]
    congr 1; funext p
    have := hq p.1 p.2.1 p.2.2
    simp [pred]; grind
  have strict : ((marked q).filter (pred h)).length < (marked q).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨⟨i,a,b⟩,List.mem_filter.mpr ⟨covers e _,by simpa [pred] using ar⟩,?_⟩
    simpa [pred] using no
  rw [eq] at strict; omega

noncomputable def binaryMinor (f : Operation B) (p : f.K) : Bin B := fun i x y => f.op i (spike p x y)
theorem binaryMinor_pres (f : Operation B) (p : f.K) : BP (binaryMinor f p) := by
  classical
  intro r xs ys hx hy
  have h := f.poly r (spike p xs ys) (by intro k; by_cases e : k=p <;> simp [spike,e,hx,hy])
  apply Eq.mp _ h; apply congrArg (B.rel r); funext j
  apply congrArg (f.op _); funext k; by_cases e : k=p <;> simp [spike,e]
theorem binaryMinor_cons (f : Operation B) (p : f.K) : BC (binaryMinor f p) := by
  classical
  intro i x y; obtain ⟨k,e⟩ := f.cons i (spike p x y)
  by_cases h : k=p
  · exact .inr (by simpa [binaryMinor,spike_at,h] using e)
  · exact .inl (by simpa [binaryMinor,spike_other h] using e)
theorem failing_minor (f : Operation B) {i} {a b : B.D i} (ne : a ≠ b) (bad : ¬ NU f.op i a b) :
    ∃ p : f.K, Arrow (binaryMinor f p) i a b ∨ Arrow (binaryMinor f p) i b a := by
  classical
  apply Classical.byContradiction
  intro no; apply bad; intro p
  have cons := binaryMinor_cons f p
  have h := cons i a b; have h' := cons i b a
  change binaryMinor f p i a b = a ∧ binaryMinor f p i b a = b
  constructor
  · exact h.resolve_right (fun v => no ⟨p,.inl ⟨ne,v⟩⟩)
  · exact h'.resolve_right (fun v => no ⟨p,.inr ⟨ne.symm,v⟩⟩)
end ConservativeCSP
