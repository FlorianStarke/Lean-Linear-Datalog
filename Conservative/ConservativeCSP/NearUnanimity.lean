import ConservativeCSP.Transfer
namespace ConservativeCSP
variable {σ : Sig} {B : Model σ}

noncomputable def spike {K : Type} (p : K) (a b : X) (k : K) : X := by
  classical exact if k = p then b else a
@[simp] theorem spike_at (p : K) (a b : X) : spike p a b p = b := by classical simp [spike]
theorem spike_other {p k : K} (h : k ≠ p) (a b : X) : spike p a b k = a := by classical simp [spike,h]
def NU {K} (f : Op B K) (i) (a b : B.D i) :=
  ∀ p : K, f i (spike p a b) = a ∧ f i (spike p b a) = b
structure Operation (B : Model σ) where
  K : Type
  finite : Enumerated K
  three : ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c
  op : Op B K
  poly : Pres op
  cons : Cons op

def allNU (B : Model σ) := ∃ f : Operation B, ∀ i (a b : B.D i), NU f.op i a b
def localNU (B : Model σ) := ∀ i (a b : B.D i), a ≠ b → ∃ f : Operation B, NU f.op i a b

theorem cons_const {K} {f : Op B K} (h : Cons f) (i) (a : B.D i) :
    f i (fun _ => a) = a := by obtain ⟨_,e⟩ := h i (fun _ => a); exact e

theorem nu_same {K} {f : Op B K} (h : Cons f) (i) (a : B.D i) : NU f i a a := by
  classical
  intro p
  have he : spike p a a = fun _ => a := by funext k; simp [spike]
  simp [he,cons_const h]

theorem enum_prod {K L : Type} (e : Enumerated K) (d : Enumerated L) : Enumerated (K × L) := by
  refine ⟨(listing e).flatMap (fun x => (listing d).map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩; exact List.mem_flatMap.mpr ⟨x,covers e _,List.mem_map.mpr ⟨y,covers d _,rfl⟩⟩

def star (f g : Operation B) : Operation B where
  K := f.K × g.K
  finite := enum_prod f.finite g.finite
  three := by
    obtain ⟨a,b,c,p,q,r⟩ := f.three
    obtain ⟨d,_⟩ := g.three
    exact ⟨(a,d),(b,d),(c,d),by grind,by grind,by grind⟩
  op := fun i xs => f.op i (fun k => g.op i (fun j => xs (k,j)))
  poly := fun r xs h => f.poly r _ (fun k => g.poly r _ (fun j => h (k,j)))
  cons := by
    intro i xs
    obtain ⟨k,e⟩ := f.cons i (fun k => g.op i (fun j => xs (k,j)))
    obtain ⟨j,h⟩ := g.cons i (fun j => xs (k,j))
    exact ⟨(k,j),e.trans h⟩

theorem star_nu (f g : Operation B) {i} {a b : B.D i} (h : NU f.op i a b ∨ NU g.op i a b) :
    NU (star f g).op i a b := by
  classical
  have one {a b : B.D i} (h : (∀ k, f.op i (spike k a b) = a) ∨ (∀ k, g.op i (spike k a b) = a))
      (p : f.K × g.K) : (star f g).op i (spike p a b) = a := by
    obtain ⟨u,v⟩ := p
    have row (k : f.K) (l : g.K) : spike (u,v) a b (k,l) = (if k=u then spike v a b l else a) := by
      by_cases e : k=u <;> simp [spike,e,Prod.mk.injEq]
    let t := g.op i (spike v a b)
    have rows : (fun k => g.op i (fun l => spike (u,v) a b (k,l))) = spike u a t := by
      funext k; by_cases e : k=u <;> simp [spike,e,t,cons_const g.cons] <;> rfl
    change f.op i _ = a; rw [rows]
    have triv (e : t=a) : f.op i (spike u a t) = a := by
      have z : spike u a t = fun _ => a := by funext k; simp [spike,e]
      rw [z,cons_const f.cons]
    rcases h with hf | hg
    · obtain ⟨j,e⟩ := g.cons i (spike v a b)
      by_cases jv : j=v
      · have z : t = b := by simpa [t,spike,jv] using e
        rw [z]; exact hf u
      · exact triv (by simpa [t,spike,jv] using e)
    · exact triv (hg v)
  intro p; constructor
  · apply one _ p; exact h.elim (fun h => .inl (fun k => (h k).1)) (fun h => .inr (fun k => (h k).1))
  · apply one _ p; exact h.elim (fun h => .inl (fun k => (h k).2)) (fun h => .inr (fun k => (h k).2))

def enumFin (n) : Enumerated (Fin n) := ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩
def proj3 (B : Model σ) : Operation B :=
  ⟨Fin 3,enumFin 3,⟨0,1,2,by decide,by decide,by decide⟩,fun _ a => a 0,
    fun _ _ h => h 0,fun _ _ => ⟨0,rfl⟩⟩

abbrev Pair (B : Model σ) := (i : σ.S) × (B.D i × B.D i)
theorem enum_pairs (ss : Enumerated σ.S) (ds : ∀ i, Enumerated (B.D i)) : Enumerated (Pair B) :=
  enum_sigma ss (fun i => enum_prod (ds i) (ds i))

theorem globalNU (ss : Enumerated σ.S) (ds : ∀ i, Enumerated (B.D i)) (h : localNU B) : allNU B := by
  have aux (l : List (Pair B)) : ∃ f : Operation B, ∀ p ∈ l, NU f.op p.1 p.2.1 p.2.2 := by
    induction l with
    | nil => exact ⟨proj3 B,by simp⟩
    | cons p l ih =>
      obtain ⟨f,hf⟩ := ih
      have next : ∃ g : Operation B, NU g.op p.1 p.2.1 p.2.2 := by
        by_cases eq : p.2.1 = p.2.2
        · exact ⟨f,eq ▸ nu_same f.cons _ _⟩
        · exact h _ _ _ eq
      obtain ⟨g,hg⟩ := next
      refine ⟨star f g,?_⟩; intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact star_nu f g (.inr hg)
      · exact star_nu f g (.inl (hf z hz))
  let e := enum_pairs ss ds
  obtain ⟨f,hf⟩ := aux (listing e)
  exact ⟨f,fun i a b => hf ⟨i,a,b⟩ (covers e _)⟩

theorem inj_length {X : Type} (l : List X) {n : Nat} (f : Fin n → X)
    (inj : ∀ i j, f i = f j → i=j) (inside : ∀ i, f i ∈ l) : n ≤ l.length := by
  classical
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have small := ih (l.erase (f 0)) g (fun i j e => Fin.succ_inj.mp (inj _ _ e)) (by
      intro i
      apply (List.mem_erase_of_ne _).mpr (inside i.succ)
      intro eq; have bad := inj i.succ 0 eq; exact Fin.succ_ne_zero i bad)
    have := List.length_erase_of_mem (inside 0)
    have := List.length_pos_of_mem (inside 0); omega

theorem repeat_entry {X} (e : Enumerated X) {N} (lt : (listing e).length < N) (f : Fin N → X) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  classical
  apply Classical.byContradiction; intro norepeat
  have h := inj_length (listing e) f (fun i j eq => Classical.byContradiction
    (fun ne => norepeat ⟨i,j,ne,eq⟩)) (fun i => covers e _)
  omega

end ConservativeCSP
