module
public import KK.Finite
@[expose] public section
namespace KK

theorem enum_inj {X Y : Type} (e : Enumerated Y) (f : X → Y)
    (inj : ∀ a b, f a = f b → a = b) : Enumerated X := by
  let P (y : Y) := ∃ x, f x = y
  apply enum_image (enum_sub e P) (fun y => Classical.choose y.property)
  intro x
  exact ⟨⟨f x,x,rfl⟩,inj _ _ (Classical.choose_spec (show P (f x) from ⟨x,rfl⟩))⟩

theorem enum_dep {S : Type} {D : S → Type} (es : Enumerated S) (e : ∀ i, Enumerated (D i)) :
    Enumerated (∀ i, D i) := by
  apply enum_inj (enum_preds (enum_sigma es e)) (fun f v => f v.1 = v.2)
  intro a b h; funext i
  exact Eq.mpr (congrFun h ⟨i,b i⟩) rfl

theorem enum_fn {X Y : Type} (ex : Enumerated X) (ey : Enumerated Y) : Enumerated (X → Y) :=
  enum_dep ex (fun _ => ey)

theorem repeat_in {X : Type} (xs : List X) (f : Nat → X) (h : ∀ i, f i ∈ xs) :
    ∃ a b, a < b ∧ f a = f b := by
  classical
  induction hn : xs.length using Nat.strongRecOn generalizing xs f with
  | ind n ih =>
    by_cases ok : ∃ i, f 0 = f (i+1)
    · obtain ⟨i,e⟩ := ok; exact ⟨0,i+1,by omega,e⟩
    have ne (i) : f (i+1) ≠ f 0 := fun p => ok ⟨i,p.symm⟩
    have small : (xs.erase (f 0)).length < n := by
      have := List.length_pos_of_mem (h 0)
      rw [List.length_erase_of_mem (h 0)]; omega
    obtain ⟨a,b,lt,e⟩ := ih _ small _ (fun i => f (i+1))
      (fun i => (List.mem_erase_of_ne (ne i)).mpr (h _)) rfl
    exact ⟨a+1,b+1,by omega,e⟩

abbrev Endo {S : Type} (D : S → Type) := ∀ i, D i → D i
variable {S : Type} {D : S → Type}
def it (f : Endo D) : Nat → Endo D
  | 0 => fun _ x => x
  | n+1 => fun i x => f i (it f n i x)
theorem it_add (f : Endo D) (n m : Nat) (i) (x) :
    it f (n+m) i x = it f n i (it f m i x) := by
  induction n with
  | zero => simp [it]
  | succ n ih => simp only [Nat.succ_add,it,ih]

theorem it_fixed (f : Endo D) {i x} (h : f i x = x) (n : Nat) : it f n i x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it,ih,h]

theorem stable_power (es : Enumerated S) (ds : ∀ i, Enumerated (D i)) (f : Endo D) :
    ∃ n : Nat, 0 < n ∧ ∀ i x, it f n i (it f n i x) = it f n i x := by
  let e : Enumerated (Endo D) := enum_dep es (fun i => enum_fn (ds i) (ds i))
  obtain ⟨a,b,lt,eq⟩ := repeat_in (listing e) (it f) (fun _ => covers e _)
  let d := b-a
  have pos : 0 < d := by unfold d; omega
  have per (n) (hn : a ≤ n) : it f (d+n) = it f n := by
    funext i x
    rw [show d+n=n-a+b by unfold d; omega,it_add,← eq,← it_add,Nat.sub_add_cancel hn]
  let m := (a+1)*d
  have h : a+1 ≤ m := Nat.le_mul_of_pos_right _ pos
  have rep (k) : it f (k*d+m) = it f m := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Nat.add_comm (k*d),Nat.add_assoc,per _ (by omega),ih]
  refine ⟨m,by omega,fun i x => ?_⟩
  rw [← it_add]
  exact congrFun (congrFun (rep (a+1)) i) x

variable {σ : Sig} {B : Model σ}
abbrev rows (q : Bin B) : Endo (fun v : Var B => B.D v.1) := fun v => q v.1 v.2
def powB (q : Bin B) (n : Nat) : Bin B := fun i a b => it (rows q) n ⟨i,a⟩ b

theorem powB_succ (q : Bin B) (n i x y) : powB q (n+1) i x y = q i x (powB q n i x y) := rfl
theorem powB_prop {q : Bin B} (hp : BP q) (hd : Diag q) (n) :
    BP (powB q n) ∧ Diag (powB q n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ hy => hy,fun _ _ => rfl⟩
  | succ n ih =>
    refine ⟨cap_pres (f := q) (g := powB q n) hp ih.1,fun i x => ?_⟩
    rw [powB_succ,ih.2,hd]

theorem row_power (T : Template) (q : Bin T.B) :
    ∃ n : Nat, 0 < n ∧ Retr (powB q n) := by
  obtain ⟨n,h,p⟩ := stable_power (enum_sigma T.ss T.ds)
    (fun v => T.ds v.1) (rows q)
  exact ⟨n,h,fun i x y => p ⟨i,x⟩ y⟩
end KK
