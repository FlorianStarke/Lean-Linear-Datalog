import ConservativeCSP.SmallUnary
namespace ConservativeCSP.Ordinary
abbrev BOp (n : Nat) := (Fin n → Bool) → Bool
def ternary (g : Bool → Bool → Bool → Bool) : BOp 3 := fun t => g (t 0) (t 1) (t 2)
def meetOp : BOp 2 := fun t => t 0 && t 1
def parityOp : BOp 3 := fun t => t 0 ^^ t 1 ^^ t 2
def flipOp (f : BOp n) : BOp n := fun t => !(f (fun k => !(t k)))
theorem flip_twice (f : BOp n) : flipOp (flipOp f) = f := by funext t; simp [flipOp]

inductive Term {m} (g : BOp m) (n : Nat) : BOp n → Prop
  | var (j : Fin n) : Term g n (fun t => t j)
  | app (v : Fin m → BOp n) (h : ∀ j, Term g n (v j)) : Term g n (fun t => g (fun j => v j t))

structure BoolClone (C : ∀ n, BOp n → Prop) : Prop where
  proj : ∀ n (j : Fin n), C n (fun t => t j)
  comp : ∀ m n (f : BOp m) (v : Fin m → BOp n), C m f → (∀ j, C n (v j)) → C n (fun t => f (fun j => v j t))
  idem : ∀ n f, C n f → ∀ b, f (fun _ => b)=b

/-- The portion of Post's lattice excluding the three displayed ternary operations.
The projection clone is included in each term clone. Complementing the labels
turns the join clone into the meet clone. -/
def Post := ∀ C : ∀ n, BOp n → Prop, BoolClone C → ¬ C 3 (ternary maj) →
  ¬ C 3 (ternary blocker) → ¬ C 3 (ternary dual) →
  (∀ n f, 0<n → C n f → Term meetOp n f) ∨
  (∀ n f, 0<n → C n f → Term meetOp n (flipOp f)) ∨
  (∀ n f, 0<n → C n f → Term parityOp n f)

def invariant {X : Type} {n k : Nat} (f : (Fin n → X) → X) (R : (Fin k → X) → Prop) :=
  ∀ t : Fin n → (Fin k → X), (∀ j, R (t j)) → R (fun j => f (fun i => t i j))

def Geiger := ∀ (L : Lang) (B : Structure L), Finite B → ∀ (k : Nat) (R : (Fin k → B.D) → Prop),
  (∃ t, R t) → (∀ (n : Nat) (f : (Fin n → B.D) → B.D), 0<n → B.pol f → invariant f R) → PPDef B R

theorem terms_preserve {g : BOp m} {R : (Fin k → Bool) → Prop} (keep : invariant g R)
    {f : BOp n} (term : Term g n f) : invariant f R := by
  induction term with
  | var j => exact fun _ h => h j
  | app v _ ih => exact fun t ht => keep (fun j l => v j (fun i => t i l)) (fun j => ih j t ht)

theorem meet_horn (r) : invariant meetOp (horn.rel r) := by
  cases r with
  | singleton b =>
    intro t h
    change (t 0 (0:Fin 1) && t 1 (0:Fin 1))=b
    have h₀ : t 0 (0:Fin 1)=b := h 0
    have h₁ : t 1 (0:Fin 1)=b := h 1
    rw [h₀,h₁]; cases b <;> rfl
  | clause =>
    intro t h
    change (t 0 (0:Fin 3) && t 1 (0:Fin 3))=true → (t 0 (1:Fin 3) && t 1 (1:Fin 3))=true → (t 0 (2:Fin 3) && t 1 (2:Fin 3))=true
    simp only [Bool.and_eq_true]
    rintro ⟨x₀,x₁⟩ ⟨y₀,y₁⟩
    exact ⟨h 0 x₀ y₀,h 1 x₁ y₁⟩

theorem parity_affine (r) : invariant parityOp (affine.rel r) := by
  cases r with
  | pin b =>
    intro t h
    change (t 0 (0:Fin 1) ^^ t 1 (0:Fin 1) ^^ t 2 (0:Fin 1)) = b
    have e (i) : t i (0:Fin 1) = b := h i
    rw [e,e,e]; cases b <;> rfl
  | zeroSum =>
    intro t h
    let a (j k : Fin 3) := t j k
    have hh (j : Fin 3) : (a j 0 ^^ a j 1 ^^ a j 2)=false := h j
    change ((a 0 0 ^^ a 1 0 ^^ a 2 0) ^^ (a 0 1 ^^ a 1 1 ^^ a 2 1) ^^ (a 0 2 ^^ a 1 2 ^^ a 2 2))=false
    calc
      _ = ((a 0 0 ^^ a 0 1 ^^ a 0 2) ^^ (a 1 0 ^^ a 1 1 ^^ a 1 2) ^^ (a 2 0 ^^ a 2 1 ^^ a 2 2)) := by simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
      _ = false := by rw [hh,hh,hh]; rfl
  
variable {L : Lang} {B : Structure L}
def Restr (B : Structure L) (a b : B.D) (n : Nat) (h : BOp n) := ∃ f, B.pol f ∧
  ∀ u, f (fun k => chooseBit (u k) a b) = chooseBit (h u) a b

theorem label_inj {a b : X} (ne : a≠b) {j k : Bool} (h : chooseBit j a b=chooseBit k a b) : j=k := by
  cases j <;> cases k <;> simp_all [chooseBit,Ne.symm ne]

theorem restr_clone (pins : ∀ a : B.D, Named B (fun x => x = a)) (a b : B.D) (ne : a≠b) : BoolClone (Restr B a b) := by
  constructor
  · intro n j; exact ⟨fun v => v j,fun _ _ h => h j,fun _ => rfl⟩
  · intro m n f v hf hv
    obtain ⟨g,gp,eq⟩ := hf
    let w (j) := Classical.choose (hv j)
    have hw (j) := Classical.choose_spec (hv j)
    refine ⟨fun t => g (fun j => w j t),fun r ts h => gp r _ (fun j => (hw j).1 r ts h),?_⟩
    intro u
    exact (congrArg g (funext (fun j => (hw j).2 u))).trans (eq _)
  · intro n h hh z
    obtain ⟨g,gp,eq⟩ := hh
    have constant := named_closed (pins (chooseBit z a b)) gp (fun _ => chooseBit z a b) (fun _ => rfl)
    exact label_inj ne ((eq (fun _ => z)).symm.trans constant)

theorem swap_bit (j : Bool) (a b : X) : chooseBit (!j) a b = chooseBit j b a := by cases j <;> rfl

theorem restr_flip {a b : B.D} {f : BOp n} (h : Restr B b a n f) : Restr B a b n (flipOp f) := by
  obtain ⟨g,gp,eq⟩ := h; refine ⟨g,gp,?_⟩
  intro u
  simpa [flipOp,swap_bit] using eq (fun j => !(u j))

theorem ternary_witness {a b : B.D} {m} (h : Restr B a b 3 (ternary m)) :
    ∃ t : Tri B.model, TP t ∧ Table (i:=()) a b t m := by
  obtain ⟨f,fp,ef⟩ := h
  let t : Tri B.model := fun _ x y z => f (triple x y z)
  have project {X Y : Type} (e : X → Y) (x y z : X) : (fun k => e (triple x y z k)) = triple (e x) (e y) (e z) := by
    funext k; by_cases h : k=0 <;> by_cases h' : k=1 <;> simp [triple,h,h']
  refine ⟨t,?_,?_⟩
  · intro r x y z hx hy hz
    have pr := fp r (triple x y z) (by intro k; unfold triple; split <;> first | assumption | split <;> assumption)
    exact Eq.mp (congrArg (B.rel r) (funext (fun j => congrArg f (project (fun v => v j) x y z)))) pr
  · intro u v w
    have eq := ef (triple u v w)
    rw [project (fun j => chooseBit j a b)] at eq
    exact eq

theorem supported_pp (geiger : Geiger) (fin : Finite B) {a b : B.D}
    (pair : Named B (fun x => x = a ∨ x = b))
    {R : (Fin k → Bool) → Prop} (inh : ∃ t, R t)
    (keep : ∀ n f, 0<n → Restr B a b n f → invariant f R) : PPDef B (supported a b R) := by
  classical
  apply geiger L B fin
  · obtain ⟨t,h⟩ := inh; exact ⟨_,t,h,fun _ => rfl⟩
  · intro n f pos fp
    let g (u : Fin n → Bool) := decide (f (fun j => chooseBit (u j) a b) = b)
    have eq (u) : f (fun j => chooseBit (u j) a b) = chooseBit (g u) a b := by
      by_cases eb : f (fun j => chooseBit (u j) a b)=b
      · exact eb.trans (congrArg (fun z => chooseBit z a b) (show g u = true from decide_eq_true eb)).symm
      · have inside := named_closed pair fp (fun j => chooseBit (u j) a b)
          (by intro j; cases z : u j <;> simp [chooseBit,z])
        have val := inside.resolve_right eb
        exact val.trans (congrArg (fun z => chooseBit z a b) (show g u = false from decide_eq_false eb)).symm
    have inv := keep n g pos ⟨f,fp,eq⟩
    intro vs hv
    let t (j) := Classical.choose (hv j)
    have rows (j) := Classical.choose_spec (hv j)
    refine ⟨_,inv t (fun j => (rows j).1),?_⟩
    intro j; exact (congrArg f (funext (fun k => (rows k).2 j))).trans (eq _)

def PairWitness (B : Structure L) (a b : B.D) :=
  ∃ t : Tri B.model, TP t ∧ (Table (i:=()) a b t maj ∨ Table (i:=()) a b t blocker ∨
    Table (i:=()) a b t dual)

def OnPair (B : Structure L) (a b : B.D) {G : Lang}
    (R : ∀ r : G.R, (Fin (G.ar r) → Bool) → Prop) :=
  ∀ r, PPDef B (supported a b (R r))

/-- lem:bool. Only the singletons and the particular failed pair are named.
The pp-definitions are supported on that very pair. -/
theorem failed_pair (post : Post) (geiger : Geiger) (fin : Finite B)
    (pins : ∀ a : B.D, Named B (fun x => x = a)) {a b : B.D} (ne : a ≠ b)
    (pair : Named B (fun x => x = a ∨ x = b)) (bad : ¬ PairWitness B a b) :
    OnPair B a b (G:=hornLang) horn.rel ∨ OnPair B b a (G:=hornLang) horn.rel ∨
    OnPair B a b (G:=affineLang) affine.rel := by
  have swap : Named B (fun x => x = b ∨ x = a) := by
    simpa only [or_comm] using pair
  have absent (m) (incl : ∀ t : Tri B.model, Table (i:=()) a b t m →
      Table (i:=()) a b t maj ∨ Table (i:=()) a b t blocker ∨ Table (i:=()) a b t dual) :
      ¬ Restr B a b 3 (ternary m) := by
    intro h; obtain ⟨t,tp,ht⟩ := ternary_witness h; exact bad ⟨t,tp,incl t ht⟩
  have hn (r) : ∃ t, horn.rel r t := by
    cases r with
    | singleton j => exact ⟨fun _ => j,rfl⟩
    | clause => exact ⟨fun _ => true,fun _ _ => rfl⟩
  have an (r) : ∃ t, affine.rel r t := by
    cases r with
    | pin b => exact ⟨fun _ => b,rfl⟩
    | zeroSum => exact ⟨fun _ => false,rfl⟩
  rcases post _ (restr_clone pins a b ne) (absent maj (fun _ => Or.inl))
    (absent blocker (fun _ h => .inr (.inl h))) (absent dual (fun _ h => .inr (.inr h))) with h | h | h
  · exact Or.inl (fun r => supported_pp geiger fin pair (hn r)
      (fun n f pos hr => terms_preserve (meet_horn r) (h n f pos hr)))
  · exact Or.inr (Or.inl (fun r => supported_pp geiger fin swap (hn r) (fun n f pos hr =>
      terms_preserve (meet_horn r) (by simpa only [flip_twice] using h n (flipOp f) pos (restr_flip hr)))))
  · exact Or.inr (Or.inr (fun r => supported_pp geiger fin pair (an r)
      (fun n f pos hr => terms_preserve (parity_affine r) (h n f pos hr))))

theorem local_to_pair (post : Post) (geiger : Geiger) (fin : Finite B) (cons : SmallUnary B)
    (good : NoLocal B) : PairCondition B.model := by
  intro i a b ne; cases i
  have pins (x : B.D) : Named B (fun y => y=x) := by simpa using cons [x] (by simp)
  have pair : Named B (fun x => x=a ∨ x=b) := by simpa using cons [a,b] (by simp)
  have ok : PairWitness B a b := by
    apply Classical.byContradiction
    intro bad
    rcases failed_pair post geiger fin pins ne pair bad with h|h|h
    · exact good.1 ⟨a,b,ne,h⟩
    · exact good.1 ⟨b,a,ne.symm,h⟩
    · exact good.2 ⟨a,b,ne,h⟩
  obtain ⟨t,hp,tab⟩ := ok
  refine ⟨t,hp,?_,tab⟩
  intro i x y z; cases i
  obtain ⟨r,ar,rel⟩ := cons [x,y,z] (by simp)
  have pr := hp r (fun _ => x) (fun _ => y) (fun _ => z)
    ((rel _).2 (fun _ => by simp)) ((rel _).2 (fun _ => by simp)) ((rel _).2 (fun _ => by simp))
  simpa using (rel _).1 pr ⟨0,by omega⟩
end ConservativeCSP.Ordinary
