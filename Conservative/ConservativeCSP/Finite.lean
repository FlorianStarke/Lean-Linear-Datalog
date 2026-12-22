import ConservativeCSP.Rooted
namespace ConservativeCSP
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

def Covers (l : List X) := ∀ x, x ∈ l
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
end ConservativeCSP
