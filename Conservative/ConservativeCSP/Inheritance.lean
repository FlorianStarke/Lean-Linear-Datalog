import ConservativeCSP.Choice
namespace ConservativeCSP
variable {σ τ : Sig} {B : Model σ} {C : Model τ}

theorem restrictList {K L} {f : Op B K} (hp : Pres f) (hc : Cons f) (L₀ : Lists B L) :
    ∃ g : Op (listTarget L₀) K, Pres g ∧ Cons g ∧
      ∀ p xs, (g p xs).val = f p.1 (fun k => (xs k).val) := by
  let g : Op (listTarget L₀) K := fun p xs =>
    ⟨f p.1 (fun k => (xs k).val), by
      obtain ⟨k,h⟩ := hc p.1 (fun k => (xs k).val)
      rw [h]; exact (xs k).property⟩
  refine ⟨g,fun p a ha => hp p.1 (fun k j => (a k j).val) ha,?_,fun _ _ => rfl⟩
  intro p xs
  obtain ⟨k,h⟩ := hc p.1 (fun k => (xs k).val)
  exact ⟨k, Subtype.ext h⟩

def triple (a b c : X) (j : Fin 3) : X := if j = 0 then a else if j = 1 then b else c

theorem inherit_pairs (parent : τ.S → σ.S) (emb : ∀ i, C.D i → B.D (parent i))
    (inj : ∀ i x y, emb i x = emb i y → x=y)
    (restrict : ∀ (f : Op B (Fin 3)), Pres f → Cons f →
      ∃ g : Op C (Fin 3), Pres g ∧ Cons g ∧ ∀ i xs, emb i (g i xs) = f (parent i) (fun k => emb i (xs k)))
    (pairs : PairCondition B) : PairCondition C := by
  intro i a b ne
  obtain ⟨t,tp,tc,tab⟩ := pairs (parent i) (emb i a) (emb i b) (fun e => ne (inj _ _ _ e))
  let f := asOperation t tp tc
  obtain ⟨g,gp,gc,eq⟩ := restrict f.op f.poly f.cons
  let h : Tri C := fun j x y z => g j (triple x y z)
  have compat (j) (x y z : C.D j) : emb j (h j x y z) = t (parent j) (emb j x) (emb j y) (emb j z) := by
    exact (eq j (triple x y z)).trans (by rfl)
  have hpoly : TP h := by
    intro r x y z hx hy hz
    have pr := gp r (triple x y z) (by intro k; unfold triple; split <;> first | assumption | split <;> assumption)
    exact Eq.mp (congrArg (C.rel r) (by funext j; apply congrArg (g _); funext k; unfold triple; split <;> first | rfl | split <;> rfl)) pr
  have hc : TC h := by
    intro j x y z
    rcases tc (parent j) (emb j x) (emb j y) (emb j z) with e | e | e
    · exact .inl (inj j _ _ ((compat j x y z).trans e))
    · exact .inr (.inl (inj j _ _ ((compat j x y z).trans e)))
    · exact .inr (.inr (inj j _ _ ((compat j x y z).trans e)))
  have transport (m) (ht : Table (emb i a) (emb i b) t m) : Table a b h m := by
    have bit (b' : Bool) : emb i (chooseBit b' a b) = chooseBit b' (emb i a) (emb i b) := by cases b' <;> rfl
    intro u v w; apply inj; rw [compat,bit,bit,bit,bit,ht]
  exact ⟨h,hpoly,hc,tab.imp (transport _) (fun d => d.imp (transport _) (transport _))⟩

theorem lift_pairs (q : Bin B) (pairs : PairCondition B) : PairCondition (liftTarget q) :=
  inherit_pairs Sigma.fst (fun _ x => x.val) (fun _ _ _ => Subtype.ext)
    (fun _ hp hc => restrictLift hp hc q) pairs

theorem minus_pairs (s) (pairs : PairCondition B) : PairCondition (minus B s) :=
  inherit_pairs Sigma.fst (fun _ x => x.val) (fun _ _ _ => Subtype.ext)
    (fun _ hp hc => restrictList hp hc (properLists B s)) pairs

theorem enum_index (ds : ∀ i, Enumerated (B.D i)) (s i) : Enumerated (ProperIndex B s i) :=
  enum_sub (enum_preds (ds i)) _

abbrev minusD (ds : ∀ i, Enumerated (B.D i)) (s) (p : (listSig σ (ProperIndex B s)).S) :
    Enumerated ((minus B s).D p) := enum_sub (ds p.1) p.2.val
abbrev liftD (ds : ∀ i, Enumerated (B.D i)) (q : Bin B) (p : (liftSig B).S) :
    Enumerated ((liftTarget q).D p) := enum_sub (ds p.1) (Row q p.1 p.2)

def Ready (B : Model σ) (ds : ∀ i, Enumerated (B.D i)) (k : Nat) :=
  ∃ f : Operation B, ∀ i, (listing (ds i)).length = k → ∃ c : B.D i, ∀ d, NU f.op i c d

theorem minus_ready (ds : ∀ i, Enumerated (B.D i)) {k} (ub : ∀ i, (listing (ds i)).length ≤ k)
    (s) (ready : Ready B ds k) : Ready (minus B s) (minusD ds s) k := by
  classical
  obtain ⟨f,h⟩ := ready
  obtain ⟨g,gp,gc,eq⟩ := restrictList f.poly f.cons (properLists B s)
  refine ⟨⟨f.K,f.finite,f.three,g,gp,gc⟩,?_⟩
  intro p size
  have same : (listing (ds p.1)).length = k := by
    have := card_sub (ds p.1) p.2.val; have := ub p.1; omega
  have diff : p.1 ≠ s := by
    intro he; have := card_proper (ds p.1) p.2.val (p.2.property.1 he).2
    omega
  obtain ⟨c,nu⟩ := h p.1 same
  let base : (minus B s).D p := ⟨c,p.2.property.2 diff c⟩
  have valSpike (a b : (minus B s).D p) (j : f.K) :
      (fun z => (spike j a b z).val) = spike j a.val b.val := by
    funext z; by_cases e : z=j <;> simp [spike,e]
  refine ⟨base,?_⟩
  intro d j; constructor <;> apply Subtype.ext <;> rw [eq,valSpike]
  · exact (nu d.val j).1
  · exact (nu d.val j).2
end ConservativeCSP
