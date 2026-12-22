module
public import KK.Clock

@[expose] public section
namespace KK.Search
variable {σ : Sig} {I B : Model σ} {k : Nat}

theorem coverage {vs : List (Var I)} {control : List (Word (Var B) k → Prop)}
    (ev : Covers vs) (ec : Covers control) : Covers (configs vs control) := by
  rintro ⟨l,h,p⟩
  let t (w : Word (Var B) k) := ∃ a, p a ∧ rowCode h a = w
  refine List.mem_flatMap.mpr ⟨l,words_mem ev _ h,List.mem_map.mpr ⟨t,ec t,?_⟩⟩
  rw [decode,dif_pos h]
  have eq : (fun a => t (rowCode h a)) = p := by
    funext a
    apply propext
    exact ⟨fun ⟨_,hb,e⟩ => row_inj e ▸ hb,fun ha => ⟨a,ha,rfl⟩⟩
  rw [eq]

noncomputable def total (p : X → Prop) (xs : List X) : Nat := by
  classical exact (xs.filter fun x => decide (p x)).length

theorem total_le (p : X → Prop) (xs : List X) : total p xs ≤ xs.length :=
  List.length_filter_le _ _

theorem tally_le {p q r : X → Prop} (impl : ∀ x, p x → r x) {xs n}
    (h : Tally p q xs n) : n ≤ total r xs := by
  classical
  induction h with
  | nil => simp [total]
  | take check _ ih => simpa [total,impl _ check] using ih
  | @skip x xs m _ _ ih =>
    by_cases h : r x
    · simp [total,h]; exact Nat.le_succ_of_le ih
    · simpa [total,h] using ih

theorem exact_tally {p q r : X → Prop} (yes : ∀ x, p x ↔ r x) (no : ∀ x, q x ↔ ¬ r x)
    (xs : List X) (n) : Tally p q xs n ↔ n = total r xs := by
  classical
  constructor
  · intro h
    induction h with
    | nil => rfl
    | take check _ ih => simp [ih,total,(yes _).mp check]
    | skip check _ ih => simp [ih,total,(no _).mp check]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      by_cases h : r x
      · simpa [total,h] using Tally.take ((yes _).mpr h) ih
      · simpa [total,h] using Tally.skip ((no _).mpr h) ih

/-- If the known count is attained, no occurrence satisfying p could have
been skipped. No distinctness assumption on the enumeration is needed. -/
theorem full_tally (p q : X → Prop) (xs : List X) :
    Tally (fun x => p x ∧ q x) (fun _ => True) xs (total p xs) ↔
      ∀ x ∈ xs, p x → q x := by
  classical
  induction xs with
  | nil => exact ⟨by simp,fun _ => .nil⟩
  | cons x xs ih =>
    by_cases h : p x
    · have eq : total p (x::xs) = total p xs + 1 := by simp [total,h]
      rw [eq]
      constructor
      · intro t
        cases t with
        | take check rest =>
          intro y hy py
          rcases List.mem_cons.mp hy with rfl | m
          · exact check.2
          · exact ih.mp rest y m py
        | skip _ rest =>
          have le := tally_le (r:=p) (fun _ hp => hp.1) rest
          omega
      · intro u
        exact .take ⟨h,u x (by simp) h⟩ (ih.mpr fun y hy => u y (by simp [hy]))
    · have eq : total p (x::xs) = total p xs := by simp [total,h]
      rw [eq]
      constructor
      · intro t
        generalize hm : total p xs = m at t
        cases t with
        | take check _ => exact (h check.1).elim
        | skip _ rest =>
          intro y hy py
          rcases List.mem_cons.mp hy with rfl | mem
          · exact (h py).elim
          · exact ih.mp (hm.symm ▸ rest) y mem py
      · intro u
        exact .skip trivial (ih.mpr fun y hy => u y (by simp [hy]))
theorem initial (s : State I B k) : Within 0 s ↔ s = start I B k := by
  constructor
  · rintro ⟨m,le,h⟩
    obtain rfl : m = 0 := by omega
    cases h
    rfl
  · rintro rfl
    exact ⟨0,Nat.le_refl _,.init⟩

theorem gap_iff {L : List (State I B k)} (ev : Covers L) (i) (t : State I B k) :
    Gap L i (total (Within i) L) t ↔ ¬ Within (i+1) t := by
  unfold Gap
  rw [full_tally]
  constructor
  · rintro ⟨ne,exclude⟩ ⟨m,le,h⟩
    cases h with
    | init => exact ne rfl
    | @step n s prev l hl =>
      exact exclude s (ev s) ⟨n,Nat.le_of_succ_le_succ le,prev⟩ rfl
  · intro no
    refine ⟨fun eq => no (eq.symm ▸ (show Within (i+1) (start I B k) from
      ⟨0,Nat.zero_le _,.init⟩)),?_⟩
    rintro s _ ⟨m,le,h⟩ edge
    apply no
    refine ⟨m+1,Nat.succ_le_succ le,?_⟩
    exact Eq.mp (congrArg (AtStep I B k (m+1)) edge) (.step h t.bag t.small)

theorem counts_iff {L : List (State I B k)} (ev : Covers L) (i n : Nat) :
    Counts L i n ↔ n = total (Within i) L := by
  induction i generalizing n with
  | zero =>
    have base := exact_tally (fun s : State I B k => (initial s).symm)
      (fun s => not_congr (initial s).symm) L n
    exact ⟨fun h => by cases h with | zero b => exact base.mp b,
      fun h => .zero (base.mpr h)⟩
  | succ i ih =>
    have step := exact_tally (fun s : State I B k => Iff.rfl (a := Within (i+1) s))
      (gap_iff ev i) L n
    constructor
    · intro h
      cases h with
      | succ prev scan =>
        rw [(ih _).mp prev] at scan
        exact step.mp scan
    · intro eq
      exact .succ ((ih _).mpr rfl) (step.mpr eq)

theorem counts_bounded {L : List (State I B k)} (ev : Covers L) {i n : Nat} (h : Counts L i n) :
    n ≤ L.length := by
  rw [(counts_iff ev i n).mp h]
  exact total_le _ _

theorem short_iff {L : List (State I B k)} (ev : Covers L) (s : State I B k) :
    Within L.length s ↔ Reached I B k s := by
  constructor
  · rintro ⟨_,_,p⟩
    exact reached _ p
  · intro h
    obtain ⟨xs,nd,mem,reach⟩ := compress s h
    obtain ⟨m,le,p⟩ := reach s mem
    have short := count_codes id (fun _ _ h => h) xs L nd (fun t _ => ev t)
    exact ⟨m,Nat.le_trans le short,p⟩

theorem complement {L : List (State I B k)} (ev : Covers L) :
    Accept L ↔ ¬ refuted I B k := by
  classical
  have final := full_tally (Within L.length) (fun s : State I B k => ∃ a, s.table a) L
  constructor
  · rintro ⟨n,c,h⟩ ⟨s,r,empty⟩
    rw [(counts_iff ev _ _).mp c] at h
    obtain ⟨a,ha⟩ := final.mp h s (ev s) ((short_iff ev s).mpr r)
    exact empty a ha
  · intro no
    refine ⟨_,(counts_iff ev _ _).mpr rfl,final.mpr ?_⟩
    intro s _ h
    exact Classical.byContradiction fun bad =>
      no ⟨s,(short_iff ev s).mp h,fun a ha => bad ⟨a,ha⟩⟩

theorem positive (eb : Enumerated (Var B)) (h : Decides B) : Positive B := by
  classical
  obtain ⟨k,correct⟩ := h
  let controls := listing (enum_preds (word_enum eb k))
  refine ⟨k,controls,?_⟩
  intro I vs ev
  have allStates : Covers (configs vs controls) := coverage ev (covers _)
  refine ⟨allStates,?_,?_⟩
  · unfold configs
    rw [pairs_length]
    exact Nat.mul_le_mul_left _ (words_length vs k)
  · rw [complement allStates,correct I ⟨vs,ev⟩]
    exact ⟨Classical.byContradiction,fun h bad => bad h⟩
end KK.Search
