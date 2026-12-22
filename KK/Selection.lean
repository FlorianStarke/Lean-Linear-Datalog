module
public import KK.Powers

@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- A uniform near-unanimity operation through one point of each full sort. -/
def Ready (T : Template) (k : Nat) := ∃ f : Operation T.B, ∀ i, T.size i = k →
  ∃ a : T.B.D i, ∀ b, NU f.op i a b

def evalB (q : Bin B) (x y : Carrier B) : Carrier B := fun i => q i (x i) (y i)
def evalT (d : Tri B) (x y z : Carrier B) : Carrier B := fun i => d i (x i) (y i) (z i)
def AbsR (A : Blocker B) (q : Bin B) :=
  ∀ x y, A.D x → A.C y → A.C (evalB q x y)
def AbsBoth (A : Blocker B) (q : Bin B) := AbsR A q ∧ AbsR A (rev q)

theorem triple (A : Blocker B) {t : Tri B} (p : TP t) (h : TriId t) :
    (∀ x y z, A.C x → A.D y → A.D z → A.C (evalT t x y z)) ∨
    (∀ x y z, A.D x → A.C y → A.D z → A.C (evalT t x y z)) ∨
    (∀ x y z, A.D x → A.D y → A.C z → A.C (evalT t x y z)) := by
  let f : Op B (Option Bool) := fun i xs => t i (xs none) (xs (some false)) (xs (some true))
  have e : Enumerated (Option Bool) :=
    ⟨[none,some false,some true],by rintro (_|(_|_)) <;> simp⟩
  have pf : Pres f := fun r a ha => p r _ _ _ (ha none) (ha (some false)) (ha (some true))
  obtain ⟨k,ak⟩ := A.absorb e ⟨none⟩ f pf h
  let ts (x y z : Carrier B) : Option Bool → Carrier B
    | none => x
    | some false => y
    | some true => z
  have dom (x y z) (hx : A.D x) (hy : A.D y) (hz : A.D z) : ∀ j, A.D (ts x y z j) := by
    rintro (_|(_|_)); exact hx; exact hy; exact hz
  rcases k with _ | (_|_)
  · exact .inl (fun x y z hx hy hz => ak (ts x y z) (dom _ _ _ (A.sub _ hx) hy hz) hx)
  · exact .inr (.inl (fun x y z hx hy hz => ak (ts x y z) (dom _ _ _ hx (A.sub _ hy) hz) hy))
  · exact .inr (.inr (fun x y z hx hy hz => ak (ts x y z) (dom _ _ _ hx hy (A.sub _ hz)) hz))

theorem both_exists (A : Blocker B) (c : Chain B) :
    ∃ q : Bin B, BP q ∧ Diag q ∧ AbsBoth A q := by
  classical
  let third (j : Nat) := ∀ x y z, A.D x → A.D y → A.C z → A.C (evalT (c.d j) x y z)
  have last : third c.n := by
    intro x y z _ _ hz
    rwa [show evalT (c.d c.n) x y z = z from funext (fun i => c.last i _ _ _)]
  have first : ¬third 0 := by
    intro h
    obtain ⟨x,dx,nx⟩ := A.outside
    obtain ⟨z,cz⟩ := A.inside
    have hc := h x x z dx dx cz
    rw [show evalT (c.d 0) x x z = x from funext (fun i => c.first i _ _ _)] at hc
    exact nx hc
  suffices ex : ∃ j, j < c.n ∧ ¬third j ∧ third (j+1) by
    obtain ⟨j,lt,nj,hj⟩ := ex
    rcases triple A (c.poly j) (c.idem j) with l | m | r
    · let q : Bin B := fun i x y => c.d j i x (if j%2 = 0 then y else x) y
      refine ⟨q,?_,?_,?_,?_⟩
      · intro r x y hx hy
        by_cases e : j%2=0
        · simpa only [q,if_pos e] using c.poly j r x y y hx hy hy
        · simpa only [q,if_neg e] using c.poly j r x x y hx hx hy
      · intro i x; simp [q]; exact c.idem j i x
      · intro x y hx hy
        by_cases e : j%2=0
        · have eq : evalB q x y = evalT (c.d (j+1)) x y y := by
            funext i; simp only [evalB,q,if_pos e,evalT]; exact (c.even j lt e i _ _).1
          rw [eq]; exact hj _ _ _ hx (A.sub _ hy) hy
        · have eq : evalB q x y = evalT (c.d (j+1)) x x y := by
            funext i; simp only [evalB,q,if_neg e,evalT]; exact c.odd j lt (by omega) i _ _
          rw [eq]; exact hj _ _ _ hx hx hy
      · intro x y hx hy
        by_cases e : j%2=0
        · simpa only [evalB,rev,q,if_pos e,evalT] using l y x x hy hx hx
        · simpa only [evalB,rev,q,if_neg e,evalT] using l y y x hy (A.sub _ hy) hx
    · by_cases e : j%2=0
      · refine ⟨fun i x y => c.d j i y x y,fun r x y hx hy => c.poly j r y x y hy hx hy,
          c.idem j,?_,fun x y hx hy => m x y x hx hy hx⟩
        intro x y hx hy
        have eq : evalT (c.d j) y x y = evalT (c.d (j+1)) y x y :=
          funext (fun i => (c.even j lt e i _ _).2)
        exact Eq.mpr (congrArg A.C eq) (hj y x y (A.sub _ hy) hx hy)
      · refine ⟨fun i x y => c.d j i x x y,fun r x y hx hy => c.poly j r x x y hx hx hy,
          c.idem j,?_,fun x y hx hy => m y y x (A.sub _ hy) hy hx⟩
        intro x y hx hy
        have eq : evalT (c.d j) x x y = evalT (c.d (j+1)) x x y :=
          funext (fun i => c.odd j lt (by omega) i _ _)
        exact Eq.mpr (congrArg A.C eq) (hj x x y hx hx hy)
    · exact (nj r).elim
  obtain ⟨j,hj,minj⟩ := minimum id third last
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => first (e ▸ hj))
  have le : j ≤ c.n := minj _ last
  refine ⟨j-1,by omega,fun h => ?_,by rwa [Nat.sub_add_cancel pos]⟩
  have : j ≤ j-1 := minj _ h
  omega

theorem pow_abs {A : Blocker B} {q : Bin B} (h : AbsR A q) (n) :
    AbsR A (powB q n) := by
  induction n with
  | zero => exact fun _ _ _ hy => hy
  | succ n ih => exact fun x y hx hy => h x _ hx (ih x y hx hy)

theorem pow_both {A : Blocker B} {q : Bin B} (h : AbsBoth A q) {n : Nat} (hn : 0 < n) :
    AbsBoth A (powB q n) := by
  refine ⟨pow_abs h.1 n,?_⟩
  cases n with
  | zero => omega
  | succ n =>
    intro x y hx hy
    have dom (m) : A.D (evalB (powB q m) y x) := by
      induction m with
      | zero => exact hx
      | succ m ih => exact A.sub _ (h.2 _ _ ih hy)
    exact h.2 _ _ (dom n) hy

theorem abs_moves {A : Blocker B} {q : Bin B} (h : AbsR A q) (r : Retr q) : Moves q := by
  classical
  obtain ⟨x,dx,nx⟩ := A.outside
  obtain ⟨y,cy⟩ := A.inside
  apply Classical.byContradiction
  intro no
  have eq : evalB q x y = x := by
    funext i
    exact Eq.symm (Classical.byContradiction (fun ne => no ⟨i,x i,_,ne,r i _ (y i)⟩))
  exact nx (eq ▸ h x y dx cy)

theorem partial_exists (T : Template) (A : Blocker T.B) (c : Chain T.B) :
    ∃ q : Bin T.B, BP q ∧ PartialSL q ∧ Moves q := by
  obtain ⟨f,fp,fd,fa⟩ := both_exists A c
  obtain ⟨n,hn,hr⟩ := row_power T f
  let h := powB f n
  obtain ⟨hp,hd⟩ := powB_prop fp fd n
  have ha : AbsBoth A h := pow_both fa hn
  let u := cap h (rev h)
  have up : BP u := cap_pres (f:=h) (g:=rev h) hp (fun r x y hx hy => hp r y x hy hx)
  have ud : Diag u := by intro i x; unfold u cap rev h; rw [hd,hd]
  have ua : AbsR A u := fun x y hx hy => ha.1 x _ hx (ha.2 _ _ hx hy)
  have ua' : ∀ i x y, u i (u i x y) x = u i x y := by
    intro i x y
    have eq : h i x (u i x y) = u i x y := hr i x (h i y x)
    change h i (u i x y) (h i x (u i x y)) = _
    rw [eq]; exact hd _ _
  obtain ⟨m,hm,r⟩ := row_power T u
  obtain ⟨p,d⟩ := powB_prop up ud m
  refine ⟨powB u m,p,⟨d,r,?_⟩,abs_moves (pow_abs ua m) r⟩
  intro i x y
  cases m with
  | zero => omega
  | succ m =>
    let z := powB u (m+1) i x y
    have zx : u i z x = z := ua' _ _ _
    have e (k) : powB u (k+1) i z x = z := by
      induction k with
      | zero => exact zx
      | succ k ih => rw [powB_succ,ih]; exact ud _ _
    exact e m



theorem ready_rows (T : Template) (A : Blocker T.B) {k : Nat}
    (ub : ∀ i, T.size i ≤ k) (p : Ready T k) :
    ∃ q : Bin T.B, BP q ∧ Diag q ∧ Retr q ∧ Moves q ∧
      ∀ i, T.size i = k → ∀ a, ∃ y, ¬ Row q i a y := by
  classical
  obtain ⟨f,nu⟩ := p
  obtain ⟨u,_⟩ := f.three
  obtain ⟨l,hl⟩ := A.absorb f.finite ⟨u⟩ f.op f.poly f.idem
  let h := binaryMinor f l
  have ha : AbsR A h := by
    intro x y dx cy
    have hc := hl (spike l x y) (by
      intro j; by_cases e : j = l
      · simpa [e] using A.sub _ cy
      · simpa [spike_other e] using dx) (by simpa)
    have eq : evalB h x y = productOp f.op (spike l x y) := by
      funext i; apply congrArg (f.op i); funext j
      by_cases e : j = l <;> simp [spike,e]
    exact Eq.mpr (congrArg A.C eq) hc
  have hd : Diag h := by
    intro i x; unfold h binaryMinor
    rw [show spike l x x = fun _ => x by funext j; simp [spike]]
    exact f.idem _ _
  obtain ⟨n,hn,r⟩ := row_power T h
  obtain ⟨hp,idp⟩ := powB_prop (binaryMinor_pres f l) hd n
  have mv := abs_moves (pow_abs ha n) r
  refine ⟨powB h n,hp,idp,r,mv,?_⟩
  intro i hi a
  obtain ⟨s,x,y,xy,_⟩ := mv
  have big : 2 ≤ T.size i := hi.symm ▸ Nat.le_trans (at_least_two (T.ds s) xy) (ub s)
  obtain ⟨c,e⟩ := nu i hi
  suffices omitY : ∃ y, ¬ Row h i a y by
    obtain ⟨y,no⟩ := omitY
    cases n with
    | zero => omega
    | succ n => exact ⟨y,fun ⟨z,hz⟩ => no ⟨powB h n i a z,hz⟩⟩
  by_cases ac : a = c
  · subst a
    obtain ⟨y,ne⟩ := another (T.ds i) c big
    exact ⟨y,fun ⟨z,hz⟩ => ne (hz.symm.trans (e z l).1)⟩
  · exact short_omits (short_collision (T.ds i) (f:=h i a) ac
      ((hd i a).trans (e a l).2.symm))

def Least (q : Bin B) := ∀ r : Bin B, BP r → PartialSL r → Moves r →
  Contained r q → Contained q r

theorem minimal_in (T : Template) (F : Bin T.B → Prop) (r : Bin T.B)
    (rp : BP r) (rs : F r) (rm : Moves r) :
    ∃ q : Bin T.B, BP q ∧ F q ∧ Moves q ∧
      ∀ h : Bin T.B, BP h → F h → Moves h → Contained h q → Contained q h := by
  classical
  let P := (i : T.σ.S) × T.B.D i × T.B.D i
  let e : Enumerated P := enum_sigma T.ss (fun i => enum_prod (T.ds i) (T.ds i))
  let pred (q : Bin T.B) (x : P) := decide (Arrow q x.1 x.2.1 x.2.2)
  let marked (q : Bin T.B) := (listing e).filter (pred q)
  let cand (q : Bin T.B) := BP q ∧ F q ∧ Moves q
  obtain ⟨q,⟨qp,qs,qm⟩,least⟩ := minimum (fun q => (marked q).length) cand
    (show cand r from ⟨rp,rs,rm⟩)
  refine ⟨q,qp,qs,qm,?_⟩
  intro h hp hs hm hq i a b ar
  apply Classical.byContradiction; intro no
  have low := least h ⟨hp,hs,hm⟩
  have eq : (marked q).filter (pred h) = marked h := by
    dsimp [marked]; rw [List.filter_filter]
    congr 1; funext p
    by_cases ph : Arrow h p.1 p.2.1 p.2.2
    · simp [pred,ph,hq _ _ _ ph]
    · simp [pred,ph]
  have strict : ((marked q).filter (pred h)).length < (marked q).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨⟨i,a,b⟩,List.mem_filter.mpr ⟨covers e _,by simpa [pred] using ar⟩,?_⟩
    simpa [pred] using no
  rw [eq] at strict; omega
theorem minimal_sl (T : Template) (A : Blocker T.B) (c : Chain T.B) :
    ∃ q : Bin T.B, BP q ∧ PartialSL q ∧ Moves q ∧ Least q := by
  obtain ⟨r,rp,rs,rm⟩ := partial_exists T A c
  exact minimal_in T PartialSL r rp rs rm
end KK
