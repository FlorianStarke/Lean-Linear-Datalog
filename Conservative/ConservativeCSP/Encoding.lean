import ConservativeCSP.Obstructions
namespace ConservativeCSP
namespace Encoding
variable {σ : Sig} {B I : Model σ}

def sig (σ : Sig) : Sig where
  S := Unit
  R := Sum σ.R σ.S
  ar | .inl r => σ.ar r | .inr _ => 1
  ty := fun _ _ => ()

def code (B : Model σ) : Model (sig σ) where
  D := fun _ => Var B
  rel | .inl r, xs => ∃ a : Tuple B.D r, B.rel r a ∧ ∀ j, xs j = ⟨_,a j⟩
      | .inr i, xs => (xs (0 : Fin 1)).1 = i

theorem moved_heq {S : Type} {D : S → Type} {i j : S} (e : i=j) (x : D i) : HEq (e ▸ x : D j) x := by cases e; rfl

def forgetHom (w : Hom (code I) (code B)) : Hom I B := by
  have sort (i) (x : I.D i) : (w.map () ⟨i,x⟩).1 = i :=
    w.pres (.inr i) (fun _ => ⟨i,x⟩) rfl
  let f (i) (x : I.D i) := (sort i x) ▸ (w.map () ⟨i,x⟩).2
  have wr (i) (x : I.D i) : w.map () ⟨i,x⟩ = ⟨i,f i x⟩ := by
    exact Sigma.ext (sort i x) (moved_heq (sort i x) _).symm
  refine ⟨f,?_⟩; intro r x hx
  obtain ⟨b,hb,eq⟩ := w.pres (.inl r) (fun j => ⟨_,x j⟩) ⟨x,hx,fun _ => rfl⟩
  apply Eq.mp _ hb; apply congrArg (B.rel r); funext j
  exact eq_of_heq (Sigma.mk.inj ((eq j).symm.trans (wr _ _))).2

theorem passes {k} (pass : Passes I B k) : Passes (code I) (code B) k := by
  intro t ht
  let b (l : List (Var (code I))) := l.map (fun v => v.2)
  let F (l : List (Var (code I))) : Tape (Var I) := .bag (b l)
  have bd := Tape.bound_subst (F:=F) ht (fun l h => by simpa [F,b,Tape.bound] using h)
  obtain ⟨f,g,run⟩ := pass (t.subst F) bd
  let tag (a : Assignment I B) : Assignment (code I) (code B) := fun _ x => ⟨x.1,a _ x.2⟩
  refine ⟨tag f,tag g,Tape.transport F tag ?_ t run⟩
  intro l f g h; obtain ⟨loc,eq⟩ := h
  constructor
  · intro r ts hp inside
    cases r with
    | inr i => exact hp
    | inl r =>
      obtain ⟨a,ha,ea⟩ := hp
      refine ⟨fun j => f _ (a j),loc r a ha ?_,?_⟩
      · intro j; exact List.mem_map.mpr ⟨_,inside j,ea j⟩
      · intro j; change (fun x : Var I => (⟨x.1,f _ x.2⟩ : Var B)) (ts j) = _
        rw [ea j]
  · intro i x mem
    exact congrArg (Sigma.mk x.1) (eq x.1 x.2 (List.mem_map.mpr ⟨⟨i,x⟩,mem,rfl⟩))

theorem enum_code_vars (e : Enumerated (Var I)) : Enumerated (Var (code I)) :=
  enum_sigma ⟨[()],by intro u; cases u; simp⟩ (fun _ => e)
theorem enum_sum {X Y : Type} (x : Enumerated X) (y : Enumerated Y) : Enumerated (Sum X Y) := by
  refine ⟨(listing x).map Sum.inl ++ (listing y).map Sum.inr,?_⟩
  rintro (a|b)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨a,covers x a,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨b,covers y b,rfl⟩)

def template (T : Template) (hs : Nonempty T.σ.S) : Template where
  σ := sig T.σ
  B := code T.B
  sorts := [()]
  cover := by intro u; cases u; simp
  rels := enum_sum T.rels T.ss
  ds := fun _ => enum_sigma T.ss T.ds
  live := fun _ => hs.elim (fun i => (T.live i).elim (fun x => ⟨⟨i,x⟩⟩))

def Winner {K X : Type} (v : K → X) (d : X) := ∃ p, ∀ j, j≠p → v j=d

theorem outside {K : Type} (three : ∃ a b c : K, a≠b ∧ a≠c ∧ b≠c) (p q : K) :
    ∃ j, j≠p ∧ j≠q := by
  classical
  obtain ⟨a,b,c,ab,ac,bc⟩ := three
  by_cases h : a=p ∨ a=q
  · by_cases k : b=p ∨ b=q
    · rcases h with h | h <;> rcases k with k | k <;> exact ⟨c,by grind only⟩
    · exact ⟨b,fun e => k (.inl e),fun e => k (.inr e)⟩
  · exact ⟨a,fun e => h (.inl e),fun e => h (.inr e)⟩

theorem unique_winner {K X : Type} {v : K → X} {d e : X}
    (three : ∃ a b c : K, a≠b ∧ a≠c ∧ b≠c) (wd : Winner v d) (we : Winner v e) : d=e := by
  obtain ⟨p,hp⟩ := wd; obtain ⟨q,hq⟩ := we
  obtain ⟨j,jp,jq⟩ := outside three p q
  exact (hp j jp).symm.trans (hq j jq)

theorem code_nu (hn : allNU B) : allNU (code B) := by
  classical
  obtain ⟨f,nu⟩ := hn
  obtain ⟨u,_⟩ := f.three
  let mono (v : f.K → Var B) := ∀ j, (v j).1=(v u).1
  let convert (v : f.K → Var B) (h : mono v) (j : f.K) : B.D (v u).1 := (h j) ▸ (v j).2
  let op (v : f.K → Var B) : Var B :=
    if h : mono v then ⟨(v u).1,f.op _ (convert v h)⟩
    else if w : ∃ d, Winner v d then Classical.choose w else v u
  have uniform (i) (a : f.K → B.D i) : op (fun j => ⟨i,a j⟩) = ⟨i,f.op i a⟩ := by
    have m : mono (fun j => ⟨i,a j⟩) := fun _ => rfl
    simp [op,m,convert]
  have cons (v : f.K → Var B) : ∃ j, op v = v j := by
    by_cases h : mono v
    · obtain ⟨j,e⟩ := f.cons _ (convert v h)
      refine ⟨j,?_⟩; rw [show op v = ⟨_,f.op _ (convert v h)⟩ from dif_pos h,e]
      exact Sigma.ext (h j).symm (moved_heq (h j) _)
    · by_cases w : ∃ d, Winner v d
      · obtain ⟨p,hp⟩ := Classical.choose_spec w; obtain ⟨j,jp,_⟩ := outside f.three p p
        exact ⟨j,by simpa [op,h,w] using (hp j jp).symm⟩
      · exact ⟨u,by simp [op,h,w]⟩
  have one (p : f.K) (a b : Var B) : op (spike p a b) = a := by
    rcases a with ⟨i,a⟩; rcases b with ⟨j,b⟩
    by_cases sorts : i=j
    · subst j
      have tag : spike p (⟨i,a⟩ : Var B) ⟨i,b⟩ = fun k => ⟨i,spike p a b k⟩ := by
        funext k; by_cases eq : k=p <;> simp [spike,eq]
      rw [tag,uniform,(nu i a b p).1]
    · let v := spike p (⟨i,a⟩ : Var B) ⟨j,b⟩
      have w : Winner v ⟨i,a⟩ := ⟨p,fun k h => spike_other h _ _⟩
      have no : ¬mono v := by
        intro h; obtain ⟨k,kp,_⟩ := outside f.three p p
        have eq := (h k).trans (h p).symm
        exact sorts (by simpa [v,spike_other kp] using eq)
      have ex : ∃ d, Winner v d := ⟨_,w⟩
      exact (show op v = Classical.choose ex by simp [op,no,ex]).trans
        (unique_winner f.three (Classical.choose_spec ex) w)
  let F : Op (code B) f.K := fun _ => op
  have pres : Pres F := by
    intro r ts ht; cases r with
    | inr i =>
      obtain ⟨j,eq⟩ := cons (fun k => ts k (0 : Fin 1))
      exact (congrArg Sigma.fst eq).trans (ht j)
    | inl r =>
      let a (k : f.K) := Classical.choose (ht k)
      have facts (k) : B.rel r (a k) ∧ ∀ j, ts k j = ⟨_,a k j⟩ := Classical.choose_spec (ht k)
      refine ⟨_,f.poly r a (fun k => (facts k).1),?_⟩
      intro j
      change op (fun k => ts k j) = _
      rw [show (fun k => ts k j) = (fun k => (⟨_,a k j⟩ : Var B)) from funext (fun k => (facts k).2 j)]
      exact uniform _ _
  exact ⟨⟨f.K,f.finite,f.three,F,pres,fun _ => cons⟩,fun _ a b p => ⟨one p a b,one p b a⟩⟩
end Encoding

/-- Barto--Kozik--Willard, Theorem 7, for a single sort. The finite nonempty
domain, finite signature, and arity at least three are explicit in the types. -/
def OneSortedNU := ∀ T : Template, (∃ i, ∀ j : T.σ.S, j=i) → allNU T.B → PathwidthDuality T.B

theorem typed_base (bkw : OneSortedNU) : NUBase := by
  classical
  intro T nu
  by_cases hs : Nonempty T.σ.S
  · obtain ⟨k,p⟩ := bkw (Encoding.template T hs) ⟨(),by intro j; cases j; rfl⟩ (Encoding.code_nu nu)
    refine ⟨k,?_⟩; intro I ei pass
    obtain ⟨w⟩ := obstruction_to_tapes p (Encoding.code I) (Encoding.enum_code_vars ei) (Encoding.passes pass)
    exact ⟨Encoding.forgetHom w⟩
  · refine ⟨0,?_⟩
    intro I _ pass
    obtain ⟨f,_,loc,_⟩ := pass (.bag []) (Nat.le_refl _)
    exact ⟨⟨f,fun r x hx => loc r x hx (fun j => (hs ⟨T.σ.ty r j⟩).elim)⟩⟩

/-- Main implication of the manuscript, with the original one-sorted published
theorem as its only external mathematical input. -/
theorem conservative_pathwidth (bkw : OneSortedNU) (T : Template) (pairs : PairCondition T.B) :
    PathwidthDuality T.B := pair_to_pathwidth (typed_base bkw) T pairs
end ConservativeCSP
