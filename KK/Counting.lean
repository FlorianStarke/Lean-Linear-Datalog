module
public import KK.Search

@[expose] public section
namespace KK.Search
variable {σ : Sig} {I B : Model σ} {k : Nat}

def pairs (xs : List X) (ys : List Y) (f : X → Y → Z) : List Z :=
  xs.flatMap (fun x => ys.map (f x))

def words (vs : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => [] :: pairs vs (words vs k) List.cons

abbrev Word (X : Type) (k : Nat) := {l : List X // l.length ≤ k}

def rowCode {l : List (Var I)} (small : l.length ≤ k) (b : RowOf B l) : Word (Var B) k :=
  ⟨l.attach.map (fun v => ⟨v.val.1,b v.val v.property⟩),by simpa using small⟩

def decode (l : List (Var I)) (p : Word (Var B) k → Prop) : State I B k :=
  if h : l.length ≤ k then ⟨l,h,fun a => p (rowCode h a)⟩ else start I B k

def configs (vs : List (Var I)) (control : List (Word (Var B) k → Prop)) :=
  pairs (words vs k) control decode

/-- Nondeterministically scan a list. Each occurrence either contributes 1
with evidence yes, or contributes 0 with evidence no. -/
inductive Tally (yes no : X → Prop) : List X → Nat → Prop
  | nil : Tally yes no [] 0
  | take {x xs n} (check : yes x) (rest : Tally yes no xs n) : Tally yes no (x::xs) (n+1)
  | skip {x xs n} (check : no x) (rest : Tally yes no xs n) : Tally yes no (x::xs) n

def Within (i : Nat) (s : State I B k) := ∃ m, m ≤ i ∧ AtStep I B k m s
def Edge (s t : State I B k) := advance s t.bag t.small = t

/-- To certify nonreachability in i+1 steps, account for the full previous
count, exhibiting a path to each counted state and checking its next move. -/
def Gap (L : List (State I B k)) (i n : Nat) (t : State I B k) :=
  t ≠ start I B k ∧ Tally (fun s => Within i s ∧ ¬ Edge s t) (fun _ => True) L n

inductive Counts (L : List (State I B k)) : Nat → Nat → Prop
  | zero {n} (base : Tally (fun s => s = start I B k) (fun s => s ≠ start I B k) L n) :
      Counts L 0 n
  | succ {i n m} (prev : Counts L i n)
      (scan : Tally (Within (i+1)) (Gap L i n) L m) : Counts L (i+1) m

def Accept (L : List (State I B k)) := ∃ n, Counts L L.length n ∧
  Tally (fun s => Within L.length s ∧ ∃ a, s.table a) (fun _ => True) L n

/-- The state enumeration is given by the list of input elements and a
fixed finite list of controls. It can be scanned repeatedly. -/
def Positive (B : Model σ) := ∃ (k : Nat) (control : List (Word (Var B) k → Prop)),
  ∀ (I : Model σ) (vs : List (Var I)), Covers vs →
    let L := configs vs control
    Covers L ∧ L.length ≤ control.length * (vs.length+1)^k ∧
    (Accept L ↔ Nonempty (Hom I B))
end KK.Search
