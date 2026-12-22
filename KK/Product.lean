module
public import KK.Algebra
public import KK.Selection

@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- Coordinatewise action of the idempotent polymorphisms on the product. -/
def productClone (B : Model σ) : Clone (Carrier B) where
  mem K f := ∃ g : Op B K, Pres g ∧ (∀ i x, g i (fun _ => x) = x) ∧ productOp g = f
  proj := by
    intro K _ k
    exact ⟨fun _ a => a k,fun r x hx => hx k,fun _ _ => rfl,rfl⟩
  comp := by
    intro J K _ _ _ _ f hf g hg
    obtain ⟨p,hp,ip,rfl⟩ := hf
    let q := fun j => Classical.choose (hg j)
    have hq : ∀ j, Pres (q j) ∧ (∀ i x, q j i (fun _ => x) = x) ∧ productOp (q j) = g j :=
      fun j => Classical.choose_spec (hg j)
    refine ⟨fun i a => p i (fun j => q j i a),?_,?_,?_⟩
    · intro r x hx
      exact hp r (fun j l => q j _ (fun k => x k l)) (fun j => (hq j).1 r x hx)
    · intro i x
      exact (congrArg (p i) (funext fun j => (hq j).2.1 i x)).trans (ip i x)
    · have eq : g = fun j => productOp (q j) := funext (fun j => (hq j).2.2.symm)
      rw [eq]
      rfl
  idem := by
    rintro K _ _ _ ⟨p,_,ip,rfl⟩ x
    exact funext (fun i => ip i (x i))

theorem product_kk (c : Chain B) : (productClone B).HasKK := by
  refine ⟨c.n,c.len,fun j => evalT (c.d j),?_,?_,?_,?_,?_⟩
  · intro j
    exact ⟨(fun i v => c.d j i (v 0) (v 1) (v 2)),
      fun r x hx => c.poly j r _ _ _ (hx 0) (hx 1) (hx 2),c.idem j,rfl⟩
  · exact fun _ _ _ => funext (fun i => c.first i _ _ _)
  · exact fun _ _ _ => funext (fun i => c.last i _ _ _)
  · exact fun j l e _ _ => ⟨funext (fun i => (c.even j l e i _ _).1),
      funext (fun i => (c.even j l e i _ _).2)⟩
  · exact fun j l e _ _ => funext (fun i => c.odd j l e i _ _)

theorem product_nu (live : ∀ i, Nonempty (B.D i)) (h : (productClone B).HasNU) : allNU B := by
  classical
  obtain ⟨K,e,t,f,⟨g,pg,ig,rfl⟩,nu⟩ := h
  refine ⟨⟨K,e,t,g,pg,ig⟩,?_⟩
  intro i
  let put (a : B.D i) : Carrier B := fun j =>
    if h : i = j then h ▸ a else Classical.choice (live j)
  have project (a b : B.D i) (p : K) : g i (spike p a b) = a := by
    have eq := congrFun (nu (put a) (put b) p) i
    have row : (fun k => spike p (put a) (put b) k i) = spike p a b := by
      funext k
      by_cases hk : k = p <;> simp [spike,hk,put]
    change g i (fun k => spike p (put a) (put b) k i) = put a i at eq
    rw [row] at eq
    simpa [put] using eq
  exact fun a b p => ⟨project a b p,project b a p⟩

theorem product_blocker (cube : CubeNUInput) (block : CubeBlockerInput) : BlockerInput := by
  rintro T ⟨c⟩ no
  have e := enum_dep T.ss T.ds
  have live : Nonempty (Carrier T.B) := ⟨fun i => Classical.choice (T.live i)⟩
  have missing : ¬ (productClone T.B).HasCube :=
    fun h => no (product_nu T.live (cube e live _ (product_kk c) h))
  obtain ⟨C,D,sub,inside,outside,absorb⟩ := block e live _ missing
  exact ⟨⟨C,D,sub,inside,outside,fun ek nk f p i =>
    absorb ek nk _ ⟨f,p,i,rfl⟩⟩⟩
end KK
