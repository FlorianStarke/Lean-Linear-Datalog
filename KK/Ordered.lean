module
public import KK.TagLists
/-! Ordered composition of the selected replacements. All choices of
enumerations and exponents below are made for the fixed template. -/
@[expose] public section
namespace KK.Select
variable {σ : Sig} {B I : Model σ}

/-- A single exponent works for every endomap in every sort, hence for
every component of every replacement, independently of the input. -/
def Uniform (T : Template) (n : Nat) := 0 < n ∧
  ∀ (I : Model T.σ) (g : Replacement I T.B) i x y,
    (Repeated g n).map i x ((Repeated g n).map i x y) = (Repeated g n).map i x y

theorem uniform_power (T : Template) : ∃ n, Uniform T n := by
  let S := (i : T.σ.S) × (T.B.D i → T.B.D i)
  let D (a : S) := T.B.D a.1
  let u : Endo D := fun a => a.2
  obtain ⟨n,pos,h⟩ := stable_power (enum_sigma T.ss (fun i => enum_fn (T.ds i) (T.ds i)))
    (fun p => T.ds p.1) u
  refine ⟨n,pos,?_⟩
  intro I g i x y
  have eq (m z) : (Repeated g m).map i x z = it u m ⟨i,g.map i x⟩ z := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (g.map i x) ih
  simp only [eq]; exact h _ _

noncomputable def orderedSort (s) (vs : List (Var I)) : List (I.D s) := by
  classical
  exact vs.filterMap fun v => if h : v.1=s then some (h ▸ v.2) else none

theorem sort_cover (s) {vs : List (Var I)} (cover : Covers vs) : Covers (orderedSort s vs) := by
  intro x; exact List.mem_filterMap.mpr ⟨⟨s,x⟩,cover _,by simp⟩

noncomputable def liftOrder (T : Template) {I : Model T.σ} (s) (c d : T.B.D s) (x : I.D s)
    (vs : List (Var I)) : List (Var (pinned T.B I s x c d)) :=
  vs.flatMap fun v => (listing (T.ds v.1)).map fun b => ⟨⟨v.1,b⟩,v.2⟩

theorem lift_cover (T : Template) {I : Model T.σ} (s) (c d : T.B.D s) (x : I.D s)
    {vs : List (Var I)} (cover : Covers vs) : Covers (liftOrder T s c d x vs) := by
  rintro ⟨⟨i,b⟩,y⟩
  exact List.mem_flatMap.mpr ⟨⟨i,y⟩,cover _,List.mem_map.mpr ⟨b,covers _ _,rfl⟩⟩

variable {T : Template} {J : Model T.σ} {q : Bin T.B} {s : T.σ.S} {c d : T.B.D s}
    {vs : List (Var J)}

theorem pin_possible (hp : BP q) (hd : Diag q) (ar : Arrow q s c d) {x : J.D s}
    (h : Possible J T.B s x d) : Nonempty (PinSol q s c d x) := by
  obtain ⟨w,eq⟩ := h
  let a := (inducedStep hp w).toHom
  refine ⟨⟨a.map,?_⟩⟩
  intro r y hy
  cases r with
  | tag r b h => exact a.pres (.tag r b h) y hy
  | unary => exact pin_respected hd ar w.map eq hy

noncomputable def oneStep (c d : T.B.D s) (cv : Covers vs) (sub : Selector (liftTarget q))
    (x : J.D s) : Replacement J T.B := by
  classical
  exact if h : Nonempty (PinSol q s c d x) then
    (unpin (sub _ _ (lift_cover T s c d x cv) h)).toReplacement else .id

theorem one_still (cv : Covers vs) (sub : Selector (liftTarget q)) (x : J.D s) :
    Still q (oneStep c d cv sub x) := by
  classical
  unfold oneStep; split
  · rename_i h
    intro i imm y b
    obtain ⟨a,e⟩ := (unpin (sub _ _ (lift_cover T s c d x cv) h)).allowed i y b
    exact e.symm.trans (imm _ _)
  · exact fun _ _ _ _ => rfl

/-- Composition follows the input order, including for noncommuting maps. -/
def composeInOrder {X} (F : X → Replacement I B) : List X → Replacement I B
  | [] => .id
  | x::xs => (composeInOrder F xs).comp (F x)

theorem compose_still {q : Bin B} {X} {F : X → Replacement I B} (h : ∀ a, Still q (F a))
    (xs : List X) : Still q (composeInOrder F xs) := by
  induction xs with
  | nil => exact fun _ _ _ _ => rfl
  | cons a xs ih => exact fun i e x y => (ih i e x _).trans (h a i e x y)

theorem compose_short {X} (F : X → Replacement I B) (xs : List X)
    {i} (x : I.D i) {e : Enumerated (B.D i)} {a : X} (mem : a ∈ xs)
    (h : ShortImage e ((F a).map i x)) :
    ShortImage e ((composeInOrder F xs).map i x) := by
  induction xs with
  | nil => cases mem
  | cons b xs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact short_post ((composeInOrder F xs).map i x) h
    · exact short_pre ((F b).map i x) (ih m)

noncomputable def composite (c d : T.B.D s) (cv : Covers vs) (sub : Selector (liftTarget q))
    (n : Nat) : Replacement J T.B :=
  Repeated (composeInOrder (oneStep c d cv sub) (orderedSort s vs)) n

theorem composite_still (c d : T.B.D s) (cv : Covers vs) (sub : Selector (liftTarget q))
    (n : Nat) : Still q (composite c d cv sub n) := by
  have h := compose_still (fun x => one_still (c:=c) (d:=d) cv sub x) (orderedSort s vs)
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih => exact fun i e x y => (h i e x _).trans (ih i e x y)

theorem composite_short (hp : BP q) (hd : Diag q) (ar : Arrow q s c d)
    (cv : Covers vs) (sub : Selector (liftTarget q)) {n} (pos : 0 < n)
    (x : J.D s) (ok : Possible J T.B s x d) :
    ShortImage (T.ds s) ((composite c d cv sub n).map s x) := by
  classical
  have yes := pin_possible hp hd ar ok
  have short : ShortImage (T.ds s) ((oneStep c d cv sub x).map s x) := by
    unfold oneStep; rw [dif_pos yes]
    have eq := collision (sub _ _ (lift_cover T s c d x cv) yes)
    exact short_collision _ ar.1 (eq.1.trans eq.2.symm)
  cases n with
  | zero => omega
  | succ n =>
    exact short_pre ((composite c d cv sub n).map s x)
      (compose_short (oneStep c d cv sub) _ x (sort_cover s cv x) short)

def values (I B : Model σ) (s i) (x : I.D i) (a : B.D i) := i=s → Possible I B i x a

theorem closed (s i) (x : I.D i) : ClosedAt B i (values I B s i x) := by
  intro K p hp a ha eq
  let w := fun k => Classical.choose (ha k eq)
  have he (k) : (w k).map i x = a k := Classical.choose_spec (ha k eq)
  exact ⟨⟨fun j y => p j (fun k => (w k).map j y),
    fun r y h => hp r _ (fun k => (w k).pres r y h)⟩,congrArg (p i) (funext he)⟩

theorem stable_values (G : Replacement I B) (s i) (x : I.D i) (a) (h : values I B s i x a) :
    values I B s i x (G.map i x a) := by
  intro e; obtain ⟨w,eq⟩ := h e
  exact ⟨⟨fun j y => G.map j y (w.map j y),fun r y hy => G.pres r y _ hy (w.pres r y hy)⟩,
    congrArg (G.map i x) eq⟩

theorem restrict_valid (yes : Nonempty (Hom J T.B)) (G : Replacement J T.B)
    (fixed : Still q G) (idem : ∀ i x y, G.map i x (G.map i x y) = G.map i x y)
    (top : T.TopActive q s) (short : ∀ x : J.D s, Possible J T.B s x d →
      ShortImage (T.ds s) (G.map s x)) (i) (x : J.D i) :
    T.Valid s i (values J T.B s i x,G.map i x) := by
  obtain ⟨w⟩ := yes
  have all (ne : i ≠ s) (b) : values J T.B s i x b := fun e => (ne e).elim
  refine ⟨closed s i x,⟨_,fun _ => ⟨w,rfl⟩⟩,stable_values G s i x,idem i x,?_,all,?_⟩
  · intro e; subst i
    by_cases h : Possible J T.B s x d
    · obtain ⟨a,miss⟩ := short_omits (short x h)
      exact ⟨a,fun e => miss ⟨a,e.2⟩⟩
    · exact ⟨d,fun e => h (e.1 rfl)⟩
  · intro lt
    have ne : i ≠ s := fun e => (Nat.lt_irrefl _ (e ▸ lt))
    exact Prod.ext (funext fun b => propext ⟨fun _ => trivial,fun _ => all ne b⟩)
      (funext (fixed i (top i lt) x))

noncomputable def byReplacement (hp : BP q) (hd : Diag q) (ar : Arrow q s c d)
    (top : T.TopActive q s) {n} (uniform : Uniform T n)
    (pin : Selector (liftTarget q)) (reduced : Selector (T.reduced s)) : Selector T.B := by
  intro I order cv yes
  let G := composite c d cv pin n
  have valid := restrict_valid yes G (composite_still c d cv pin n) (uniform.2 I _)
    top (composite_short hp hd ar cv pin uniform.1)
  let sel : ∀ i, I.D i → T.Idx s i := fun i x => ⟨_,valid i x⟩
  have ok : Nonempty (Hom (listInput I sel) (T.reduced s)) := by
    obtain ⟨w⟩ := yes
    have mem (p) (x : (listInput I sel).D p) :
        T.domainAt s p.1 p.2 (G.map p.1 x.val (w.map p.1 x.val)) := by
      apply Eq.mp (congrArg (fun a => T.domainAt s p.1 a (G.map p.1 x.val (w.map p.1 x.val))) x.property)
      exact ⟨stable_values G s _ x.val _ (fun _ => ⟨w,rfl⟩),uniform.2 I _ _ _ _⟩
    refine ⟨⟨fun p x => ⟨_,mem p x⟩,?_⟩⟩
    intro r a ha
    refine ⟨?_,G.pres r.1 _ _ ha (w.pres r.1 _ ha)⟩
    have eq : (fun j => sel _ (a j).val) = r.2 := funext fun j => (a j).property
    apply Eq.mp (congrArg (fun b => T.compatible s ⟨r.1,b⟩) eq)
    exact fun b h => G.pres r.1 _ b ha h
  exact eraseListHom (reduced _ _ (split_cover sel cv) ok)
end KK.Select
