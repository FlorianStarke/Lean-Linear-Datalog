module
public import KK.Smaller
public import KK.Obstructions
@[expose] public section
namespace KK
variable {σ : Sig} {B I : Model σ}

/-- Composition of runs with a polymorphism, used to obtain closed root sets. -/
theorem run_poly {K} (p : Op B K) (hp : Pres p) (t : Tape (Var I))
    (f g : K → Assignment I B) (h : ∀ k, Runs I B t (f k) (g k)) :
    Runs I B t (fun i x => p i (fun k => f k i x)) (fun i x => p i (fun k => g k i x)) := by
  induction t generalizing f g with
  | bag l =>
    exact ⟨fun r x hx ins => hp r _ (fun k => (h k).1 r x hx ins),
      fun i x hx => congrArg (p i) (funext fun k => (h k).2 i x hx)⟩
  | seq u v a b =>
    let z := fun k => Classical.choose (show ∃ z, Runs I B u (f k) z ∧ Runs I B v z (g k) from h k)
    have hz (k) : Runs I B u (f k) (z k) ∧ Runs I B v (z k) (g k) :=
      Classical.choose_spec (show ∃ z, Runs I B u (f k) z ∧ Runs I B v z (g k) from h k)
    exact ⟨_,a f z (fun k => (hz k).1),b z g (fun k => (hz k).2)⟩

theorem run_act (G : Replacement I B) (t : Tape (Var I)) {f g} (h : Runs I B t f g) :
    Runs I B t (G.applyMap f) (G.applyMap g) := by
  induction t generalizing f g with
  | bag l => exact ⟨G.local h.1,fun i x hx => congrArg (G.map i x) (h.2 i x hx)⟩
  | seq u v a b => obtain ⟨z,p,q⟩ := h; exact ⟨G.applyMap z,a p,b q⟩

def roots (B : Model σ) (v : Var I) (t : Tape (Var I)) (x : B.D v.1) :=
  ∃ f g, Runs I B (t.bags (fun b => v::b)) f g ∧ f _ v.2 = x
theorem roots_closed (B : Model σ) (v : Var I) (t : Tape (Var I)) :
    ClosedAt B v.1 (roots B v t) := by
  intro K p hp xs h
  let f := fun k => Classical.choose (h k)
  let g := fun k => Classical.choose (Classical.choose_spec (h k))
  have runs (k) : Runs I B (t.bags (fun b => v::b)) (f k) (g k) ∧ f k _ v.2 = xs k :=
    Classical.choose_spec (Classical.choose_spec (h k))
  exact ⟨_,_,run_poly p hp _ f g (fun k => (runs k).1),
    congrArg (p v.1) (funext (fun k => (runs k).2))⟩

def Immobile (q : Bin B) (i) := ∀ a b, q i a b = a
def Active (q : Bin B) (i) := ¬ Immobile q i

theorem active_iff_arrow {q : Bin B} (hr : Retr q) (i) :
    Active q i ↔ ∃ a b, Arrow q i a b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a b
    exact Eq.symm (Classical.byContradiction fun ne => no ⟨a,_,ne,hr i a b⟩)
  · rintro ⟨a,b,ne,eq⟩ f
    exact ne ((f a b).symm.trans eq)

def Still (q : Bin B) (G : Replacement I B) :=
  ∀ i, Immobile q i → ∀ x y, G.map i x y = y

theorem combine {s} {c d : B.D s} {q : Bin B} (ar : Arrow q s c d)
    (ei : Enumerated (Var I)) (es : Enumerated (B.D s)) :
    ∃ G : Replacement I B, Still q G ∧
      ∀ x : I.D s, Nonempty (PinSol q s c d x) → ShortImage es (G.map s x) := by
  classical
  have aux (l : List (I.D s)) : ∃ G : Replacement I B, Still q G ∧
      ∀ x ∈ l, Nonempty (PinSol q s c d x) → ShortImage es (G.map s x) := by
    induction l with
    | nil => exact ⟨.id,fun _ _ _ _ => rfl,by simp⟩
    | cons x l ih =>
      obtain ⟨g,fixed,good⟩ := ih
      by_cases yes : Nonempty (PinSol q s c d x)
      · let f := unpin (Classical.choice yes)
        refine ⟨f.toReplacement.comp g,?_,?_⟩
        · intro i h z y
          obtain ⟨a,ha⟩ := f.allowed i z (g.map i z y)
          exact ha.symm.trans ((h _ _).trans (fixed i h z y))
        intro y hy ok
        rcases List.mem_cons.mp hy with rfl | hy
        · have e := collision (Classical.choice yes)
          exact short_pre (g.map s y) (f := f.map s y) (short_collision es ar.1 (e.1.trans e.2.symm))
        · exact short_post (f.map s y) (f := g.map s y) (good y hy ok)
      · exact ⟨g,fixed,fun y hy ok => good y (by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (yes ok).elim
          · exact hy) ok⟩
  let e := enum_fibre ei s
  obtain ⟨g,fixed,good⟩ := aux (listing e)
  exact ⟨g,fixed,fun x => good x (covers e x)⟩

def Repeated (G : Replacement I B) : Nat → Replacement I B
  | 0 => .id
  | n+1 => G.comp (Repeated G n)

theorem simultaneous {s} {c d : B.D s} {q : Bin B} (ar : Arrow q s c d)
    (ei : Enumerated (Var I)) (eb : ∀ i, Enumerated (B.D i)) :
    ∃ G : Replacement I B, Still q G ∧
      (∀ i x y, G.map i x (G.map i x y) = G.map i x y) ∧
      ∀ x : I.D s, Nonempty (PinSol q s c d x) → ShortImage (eb s) (G.map s x) := by
  obtain ⟨g,fixed,good⟩ := combine ar ei (eb s)
  let f : Endo (fun v : Var I => B.D v.1) := fun v => g.map _ v.2
  obtain ⟨n,pos,h⟩ := stable_power ei (fun v => eb v.1) f
  have eq (m i x y) : (Repeated g m).map i x y = it f m ⟨i,x⟩ y := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (g.map i x) ih
  refine ⟨Repeated g n,?_,?_,?_⟩
  · intro i hi x y
    rw [eq]; exact it_fixed f (i:=⟨i,x⟩) (x:=y) (fixed i hi x y) n
  · intro i x y; simp only [eq]; exact h ⟨i,x⟩ y
  · intro x pin; cases n with
    | zero => omega
    | succ n => exact short_pre ((Repeated g n).map s x) (f:=g.map s x) (good x pin)

namespace Template
variable (T : Template) {s : T.σ.S} {q : Bin T.B}
def TopActive (T : Template) (q : Bin T.B) (s : T.σ.S) :=
  ∀ i, T.size s < T.size i → Immobile q i

/-- Only one guard per failed variable is needed. Its complete set of root
values is closed, is stable under every replacement, and omits the pin. -/
theorem assemble {I : Model T.σ} (hp : BP q) (hd : Diag q) {c d : T.B.D s}
    (ar : Arrow q s c d) (top : T.TopActive q s) {j}
    (liftDual : Dual (liftTarget q) j) (ei : Enumerated (Var I))
    (pass : Passes I T.B (j+1)) (G : Replacement I T.B) (st : Still q G)
    (idem : ∀ i x y, G.map i x (G.map i x y) = G.map i x y)
    (short : ∀ x : I.D s, Nonempty (PinSol q s c d x) → ShortImage (T.ds s) (G.map s x))
    (i) (x : I.D i) :
    ∃ p : T.Idx s i, p.val.2 = G.map i x ∧
      Nonempty (Guard I T.B j ⟨i,x⟩ (fun f => T.domainAt s i p (G.applyMap f i x))) := by
  classical
  by_cases e : i = s
  · subst i
    by_cases ok : Nonempty (PinSol q s c d x)
    · obtain ⟨y,hy⟩ := short_omits (short x ok)
      let p : T.Idx s s := ⟨(fun _ => True,G.map s x),fun _ _ _ _ => trivial,⟨c,trivial⟩,
        fun _ _ => trivial,idem s x,fun _ => ⟨y,fun h => hy ⟨y,h.2⟩⟩,fun ne => (ne rfl).elim,fun h => (Nat.lt_irrefl _ h).elim⟩
      exact ⟨p,rfl,⟨.bag [],Nat.zero_le _,fun f _ _ => ⟨trivial,idem _ _ _⟩⟩⟩
    · let test := rootedTest hp hd ar x liftDual ei T.ds ok
      let v : Var I := ⟨s,x⟩
      let a := roots T.B v test.test
      have ex : ∃ y, a y := by
        obtain ⟨f,g,run⟩ := pass (test.test.bags (fun b => v::b))
          (Tape.bound_subst test.small (fun l h => by change (v::l).length ≤ _; simpa using h))
        exact ⟨_,f,g,run,rfl⟩
      have keep : ∀ y, a y → a (G.map s x y) := by
        rintro y ⟨f,g,run,rfl⟩
        exact ⟨_,_,run_act G _ run,rfl⟩
      have no : ¬ a d := by
        rintro ⟨f,g,run,eq⟩; exact test.forces f g run eq
      let p : T.Idx s s := ⟨(a,G.map s x),roots_closed T.B v test.test,ex,keep,idem s x,
        fun _ => ⟨d,fun h => no h.1⟩,fun ne => (ne rfl).elim,fun h => (Nat.lt_irrefl _ h).elim⟩
      exact ⟨p,rfl,⟨test.test,test.small,fun f g h => ⟨keep _ ⟨f,g,h,rfl⟩,idem _ _ _⟩⟩⟩
  · obtain ⟨y⟩ := T.live i
    let p : T.Idx s i := ⟨(fun _ => True,G.map i x),fun _ _ _ _ => trivial,⟨y,trivial⟩,
      fun _ _ => trivial,idem i x,fun h => (e h).elim,fun _ _ => trivial,
      fun h => Prod.ext rfl (funext (st i (top i h) x))⟩
    exact ⟨p,rfl,⟨.bag [],Nat.zero_le _,fun f _ _ => ⟨trivial,idem _ _ _⟩⟩⟩

theorem transfer_pos (hp : BP q) (hd : Diag q) {c d : T.B.D s}
    (ar : Arrow q s c d) (top : T.TopActive q s) {j t}
    (liftDual : Dual (liftTarget q) j) (subDual : Dual (T.reduced s) t)
    (pos : 1 ≤ t) : Dual T.B (t+j) := by
  intro I ei pass
  have pass1 : Passes I T.B (j+1) := by
    intro u hu
    apply pass
    induction u with
    | bag l => change l.length ≤ _ at hu ⊢; omega
    | seq u v a b => exact ⟨a hu.1,b hu.2⟩
  obtain ⟨G,st,idem,short⟩ := simultaneous ar ei T.ds
  have ex := T.assemble hp hd ar top liftDual ei pass1 G st idem short
  let sel := fun i x => Classical.choose (ex i x)
  have eq (i x) : (sel i x).val.2 = G.map i x := (Classical.choose_spec (ex i x)).1
  apply guarded_transfer (T.domainAt s) sel (T.compatible s) _ _ G (w:=j) _ subDual ei pass
  · intro r x hx b hb
    change T.B.rel r (fun j => (sel _ (x j)).val.2 (b j))
    simp only [eq]; exact G.pres r x b hx hb
  · exact fun i x _ => T.live_idx s i (sel i x)
  · exact fun v => Classical.choice (Classical.choose_spec (ex _ v.2)).2
/-- Capacity zero is possible in the internal induction. Enlarge only that case. -/
theorem transfer (hp : BP q) (hd : Diag q) {c d : T.B.D s}
    (ar : Arrow q s c d) (top : T.TopActive q s) {j t}
    (liftDual : Dual (liftTarget q) j) (subDual : Dual (T.reduced s) t) :
    Dual T.B (max 1 t + j) := by
  apply T.transfer_pos hp hd ar top liftDual _ (Nat.le_max_left 1 t)
  intro J ej good
  apply subDual J ej
  intro u hu
  apply good
  induction u with
  | bag l => exact Nat.le_trans hu (Nat.le_max_right 1 t)
  | seq u v a b => exact ⟨a hu.1,b hu.2⟩

/-- Proposition prop:transfer. The two capacities are t+1 and j+1.
The distinguished root already occurs in the outer bag. -/
theorem transfer_width (hp : BP q) (hd : Diag q) {c d : T.B.D s}
    (ar : Arrow q s c d) (top : T.TopActive q s) {j t}
    (hJ : ObstructionDual (liftTarget q) (j+1)) (hR : ObstructionDual (T.reduced s) (t+1)) :
    ObstructionDual T.B (t+j+1+1) := by
  rw [show t+j+1+1 = (t+1)+(j+1) by omega]
  exact tapes_to_obstruction T.live (T.transfer_pos hp hd ar top
    (obstruction_to_tapes hJ) (obstruction_to_tapes hR) (by omega))
end Template
end KK
