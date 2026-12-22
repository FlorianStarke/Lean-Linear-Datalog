module
public import KK.SearchProof
public import KK.Counting
public import KK.Powers

@[expose] public section
namespace KK.Search
variable {σ : Sig} {I B : Model σ} {k : Nat}

theorem count_codes {X Y : Type} (f : X → Y) (inj : ∀ a b, f a = f b → a = b)
    (xs : List X) (ys : List Y) (unique : xs.Nodup) (inList : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp unique
    have mem := inList a (by simp)
    have h := ih (ys.erase (f a)) nd (by
      intro b hb
      have ne : f b ≠ f a := fun e => nm (inj b a e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (inList b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

theorem pairs_length (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (pairs xs ys f).length = ys.length * xs.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change ((ys.map (f x)) ++ pairs xs ys f).length = _
    simp [ih,Nat.mul_succ,Nat.add_comm]

theorem words_mem {vs : List X} (h : Covers vs) (xs : List X) (le : xs.length ≤ k) :
    xs ∈ words vs k := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := by simpa using le
    simp [this,words]
  | succ k ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨x,h x,List.mem_map.mpr ⟨xs,ih xs (Nat.le_of_succ_le_succ le),rfl⟩⟩))

theorem words_length (vs : List X) (k) : (words vs k).length ≤ (vs.length+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.length_cons,pairs_length,Nat.pow_succ,Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.one_le_pow _ _ (by omega))

theorem word_enum (e : Enumerated X) (k : Nat) : Enumerated (Word X k) := by
  let f (l : List X) : Option (Word X k) := if h : l.length ≤ k then some ⟨l,h⟩ else none
  refine ⟨(words (listing e) k).filterMap f,?_⟩
  rintro ⟨l,h⟩
  exact List.mem_filterMap.mpr ⟨l,words_mem (covers e) l h,by simp [f,h]⟩

theorem row_inj {l : List (Var I)} {small : l.length ≤ k} {a b : RowOf B l}
    (eq : rowCode small a = rowCode small b) : a = b := by
  funext v hv
  have t := List.map_inj_left.mp (congrArg Subtype.val eq) ⟨v,hv⟩ (List.mem_attach _ _)
  exact eq_of_heq (Sigma.mk.inj t).2

/-- Configuration codes separate k input registers from a fixed finite
control whose type only mentions B and k. -/
def code (s : State I B k) : List (Var I) × (Word (Var B) k → Prop) :=
  (s.bag, fun w => ∃ a, s.table a ∧ rowCode s.small a = w)

theorem code_inj (s t : State I B k) (eq : code s = code t) : s = t := by
  rcases s with ⟨l,h,p⟩
  rcases t with ⟨l',h',q⟩
  have leq : l = l' := congrArg Prod.fst eq
  subst l'
  have same := congrArg Prod.snd eq
  have pe : p = q := by
    funext a
    have r := congrFun same (rowCode h a)
    apply propext
    constructor
    · intro ha
      obtain ⟨b,hb,e⟩ := Eq.mp r ⟨a,ha,rfl⟩
      exact row_inj e ▸ hb
    · intro ha
      obtain ⟨b,hb,e⟩ := Eq.mpr r ⟨a,ha,rfl⟩
      exact row_inj e ▸ hb
  rw [pe]

theorem state_bound (eb : Enumerated (Var B)) (vs : List (Var I)) (ev : Covers vs)
    (xs : List (State I B k)) (nd : xs.Nodup) :
    xs.length ≤ (listing (enum_preds (word_enum eb k))).length * (vs.length+1)^k := by
  let controls := listing (enum_preds (word_enum eb k))
  have inList (s : State I B k) : code s ∈ pairs (words vs k) controls Prod.mk :=
    List.mem_flatMap.mpr ⟨s.bag,words_mem ev _ s.small,
      List.mem_map.mpr ⟨(code s).2,covers _ _,rfl⟩⟩
  have le := count_codes code code_inj xs _ nd (fun s _ => inList s)
  rw [pairs_length] at le
  exact Nat.le_trans le (Nat.mul_le_mul_left _ (words_length vs k))
theorem reached (s : State I B k) {n : Nat} (h : AtStep I B k n s) : Reached I B k s := by
  induction h with
  | init => exact .startHere
  | step _ l h ih => exact .move ih l h

/-- Adding a previously visited state never needs a larger time budget. -/
theorem compress (s : State I B k) (h : Reached I B k s) :
    ∃ xs : List (State I B k), xs.Nodup ∧ s ∈ xs ∧
      ∀ t ∈ xs, ∃ n, n ≤ xs.length ∧ AtStep I B k n t := by
  classical
  induction h with
  | startHere =>
    refine ⟨[start I B k],by simp,by simp,?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨0,Nat.zero_le _,.init⟩
  | @move s _ l h ih =>
    obtain ⟨xs,nd,hs,reach⟩ := ih
    let u := advance s l h
    by_cases mem : u ∈ xs
    · exact ⟨xs,nd,mem,reach⟩
    · refine ⟨u::xs,List.nodup_cons.mpr ⟨mem,nd⟩,List.mem_cons_self,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | old
      · obtain ⟨m,le,atS⟩ := reach s hs
        exact ⟨m+1,Nat.succ_le_succ le,.step atS l h⟩
      · obtain ⟨m,le,atS⟩ := reach t old
        exact ⟨m,Nat.le_succ_of_le le,atS⟩

theorem clocked (eb : Enumerated (Var B)) (h : Decides B) : Clocked B := by
  obtain ⟨k,correct⟩ := h
  refine ⟨k,(listing (enum_preds (word_enum eb k))).length,?_⟩
  intro I vs ev
  rw [← correct I ⟨vs,ev⟩]
  constructor
  · rintro ⟨m,s,_,hs,empty⟩
    exact ⟨s,reached s hs,empty⟩
  · rintro ⟨s,hs,empty⟩
    obtain ⟨xs,nd,mem,run⟩ := compress s hs
    obtain ⟨m,le,atS⟩ := run s mem
    exact ⟨m,s,Nat.le_trans le (state_bound eb vs ev xs nd),atS,empty⟩
end KK.Search
