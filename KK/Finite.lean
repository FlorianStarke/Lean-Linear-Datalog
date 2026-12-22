module
public import KK.Rooted

@[expose] public section
namespace KK
theorem minimum {X : Type u} (n : X → Nat) (p : X → Prop) {x : X} (hx : p x) :
    ∃ a, p a ∧ ∀ b, p b → n a ≤ n b := by
  classical
  suffices H : ∀ k a, n a = k → p a → ∃ z, p z ∧ ∀ b, p b → n z ≤ n b from H _ _ rfl hx
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a e h
    by_cases small : ∃ b, p b ∧ n b < n a
    · obtain ⟨b,hb,lt⟩ := small; exact ih _ (by omega) b rfl hb
    · exact ⟨a,h,fun b hb => by
        apply Nat.le_of_not_gt; intro lt; exact small ⟨b,hb,lt⟩⟩

noncomputable def listing {X : Type} (e : Enumerated X) : List X := Classical.choose
  (minimum List.length Covers (Classical.choose_spec e))
theorem covers {X : Type} (e : Enumerated X) : Covers (listing e) :=
  (Classical.choose_spec (minimum List.length Covers (Classical.choose_spec e))).1
theorem shortest {X : Type} (e : Enumerated X) (l : List X) (h : Covers l) :
    (listing e).length ≤ l.length :=
  (Classical.choose_spec (minimum List.length Covers (Classical.choose_spec e))).2 l h

theorem enum_sub {X : Type} (e : Enumerated X) (p : X → Prop) : Enumerated {x // p x} := by
  classical
  let f (x : X) : Option {x // p x} := if h : p x then some ⟨x,h⟩ else none
  refine ⟨(listing e).filterMap f,?_⟩
  rintro ⟨x,h⟩; exact List.mem_filterMap.mpr ⟨x,covers e x,by simp [f,h]⟩

theorem enum_image {X Y : Type} (e : Enumerated X) (f : X → Y) (h : ∀ y, ∃ x, f x = y) :
    Enumerated Y := by
  refine ⟨(listing e).map f,?_⟩
  intro y; obtain ⟨x,hx⟩ := h y; exact List.mem_map.mpr ⟨x,covers e x,hx⟩

theorem card_sub {X : Type} (e : Enumerated X) (p : X → Prop) :
    (listing (enum_sub e p)).length ≤ (listing e).length := by
  classical
  let f (x : X) : Option {x // p x} := if h : p x then some ⟨x,h⟩ else none
  apply Nat.le_trans _ (List.length_filterMap_le f (listing e))
  apply shortest
  rintro ⟨x,h⟩; exact List.mem_filterMap.mpr ⟨x,covers e x,by simp [f,h]⟩

theorem card_proper {X : Type} (e : Enumerated X) (p : X → Prop) (proper : ∃ x, ¬ p x) :
    (listing (enum_sub e p)).length < (listing e).length := by
  classical
  obtain ⟨y,hy⟩ := proper
  let f (x : X) : Option {x // p x} := if h : p x then some ⟨x,h⟩ else none
  have sm := shortest (enum_sub e p) (((listing e).erase y).filterMap f) (by
    rintro ⟨x,hx⟩
    have ne : x ≠ y := fun eq => hy (eq ▸ hx)
    exact List.mem_filterMap.mpr ⟨x,(List.mem_erase_of_ne ne).mpr (covers e x),by simp [f,hx]⟩)
  have := List.length_filterMap_le f ((listing e).erase y)
  have := List.length_erase_of_mem (covers e y)
  have hpos := List.length_pos_of_mem (covers e y)
  omega

def powerLists : List X → List (List X)
  | [] => [[]]
  | x::xs => powerLists xs ++ (powerLists xs).map (x :: ·)
theorem filter_mem_power (l : List X) (p : X → Bool) : l.filter p ∈ powerLists l := by
  induction l with
  | nil => simp [powerLists]
  | cons x l ih => cases h : p x <;> simp [h,powerLists,ih]

theorem enum_preds {X : Type} (e : Enumerated X) : Enumerated (X → Prop) := by
  classical
  refine ⟨(powerLists (listing e)).map (fun xs a => a ∈ xs),?_⟩
  intro p
  refine List.mem_map.mpr ⟨_,filter_mem_power (listing e) (fun x => decide (p x)),?_⟩
  funext x; apply propext; simp [covers e x]

def ShortImage {X : Type} (e : Enumerated X) (f : X → X) :=
  ∃ l : List X, l.length < (listing e).length ∧ ∀ x, f x ∈ l

theorem short_collision {X : Type} (e : Enumerated X) {f : X → X} {c d}
    (ne : c ≠ d) (eq : f c = f d) : ShortImage e f := by
  classical
  refine ⟨((listing e).erase c).map f,?_,?_⟩
  · have := List.length_pos_of_mem (covers e c)
    simp [List.length_erase_of_mem (covers e c)]; omega
  · intro x; by_cases h : x = c
    · subst x; exact List.mem_map.mpr ⟨d,(List.mem_erase_of_ne ne.symm).mpr (covers e d),eq.symm⟩
    · exact List.mem_map.mpr ⟨x,(List.mem_erase_of_ne h).mpr (covers e x),rfl⟩

theorem short_post {X : Type} {e : Enumerated X} {f : X → X} (g : X → X) (h : ShortImage e f) :
    ShortImage e (fun x => g (f x)) := by
  obtain ⟨l,hl,p⟩ := h
  exact ⟨l.map g,by simpa using hl,fun x => List.mem_map.mpr ⟨_,p x,rfl⟩⟩
theorem short_pre {X : Type} {e : Enumerated X} {f : X → X} (g : X → X) (h : ShortImage e f) :
    ShortImage e (fun x => f (g x)) := by
  obtain ⟨l,hl,p⟩ := h; exact ⟨l,hl,fun x => p _⟩
theorem short_omits {X : Type} {e : Enumerated X} {f : X → X} (h : ShortImage e f) :
    ∃ y, ¬ ∃ x, f x = y := by
  classical
  obtain ⟨l,lt,p⟩ := h
  apply Classical.byContradiction; intro all
  have hc : Covers l := by
    intro y; by_cases h : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := h; exact p x
    · exact False.elim (all ⟨y,h⟩)
  exact (Nat.not_lt_of_ge (shortest e l hc)) lt

theorem enum_fibre {S : Type} {D : S → Type} (e : Enumerated (Sigma D)) (i : S) :
    Enumerated (D i) := by
  classical
  let f (v : Sigma D) : Option (D i) := if h : v.1 = i then some (h ▸ v.2) else none
  refine ⟨(listing e).filterMap f,?_⟩
  intro x; exact List.mem_filterMap.mpr ⟨⟨i,x⟩,covers e _,by simp [f]⟩

variable {σ : Sig} {B I : Model σ}
@[simp] theorem spike_at (p : K) (a b : X) : spike p a b p = b := by classical simp [spike]
theorem spike_other {p k : K} (h : k ≠ p) (a b : X) : spike p a b k = a := by classical simp [spike,h]
theorem enum_prod {K L : Type} (e : Enumerated K) (d : Enumerated L) : Enumerated (K × L) := by
  refine ⟨(listing e).flatMap (fun x => (listing d).map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩; exact List.mem_flatMap.mpr ⟨x,covers e _,List.mem_map.mpr ⟨y,covers d _,rfl⟩⟩

theorem enum_pi (n) (D : Fin n → Type) (e : ∀ i, Enumerated (D i)) : Enumerated (∀ i, D i) := by
  induction n with
  | zero => exact ⟨[fun i => Fin.elim0 i],fun f => by simp; funext i; exact Fin.elim0 i⟩
  | succ n ih =>
    let F (p : D 0 × (∀ i : Fin n, D i.succ)) : (∀ i, D i) := Fin.cases p.1 p.2
    apply enum_image (enum_prod (e 0) (ih (fun i => D i.succ) (fun i => e i.succ))) F
    intro f; exact ⟨(f 0,fun j => f j.succ),by funext j; exact Fin.cases rfl (fun _ => rfl) j⟩

namespace Template
abbrev ss (T : Template) : Enumerated T.σ.S := ⟨T.sorts,T.cover⟩
noncomputable def size (T : Template) (i) := (listing (T.ds i)).length
end Template
theorem at_least_two {X : Type} (e : Enumerated X) {a b : X} (ne : a≠b) :
    2 ≤ (listing e).length := by
  classical
  have ha := covers e a
  have hb := covers e b
  cases h : listing e with
  | nil => simp [h] at ha
  | cons c l =>
    cases l with
    | nil => simp [h] at ha hb; exact (ne (ha.trans hb.symm)).elim
    | cons d l => simp

theorem another {X : Type} (e : Enumerated X) (c : X) (large : 2 ≤ (listing e).length) :
    ∃ d, d≠c := by
  classical
  apply Classical.byContradiction; intro no
  have one := shortest e [c] (by intro x; simp; exact Classical.byContradiction (fun h => no ⟨x,h⟩))
  simp at one; omega

noncomputable def binaryMinor (f : Operation B) (p : f.K) : Bin B := fun i x y => f.op i (spike p x y)
theorem binaryMinor_pres (f : Operation B) (p : f.K) : BP (binaryMinor f p) := by
  classical
  intro r xs ys hx hy
  have h := f.poly r (spike p xs ys) (by intro k; by_cases e : k=p <;> simp [spike,e,hx,hy])
  apply Eq.mp _ h; apply congrArg (B.rel r); funext j
  apply congrArg (f.op _); funext k; by_cases e : k=p <;> simp [spike,e]
end KK
