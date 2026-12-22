import ConservativeCSP.Language
namespace ConservativeCSP.Ordinary
variable {L : Lang} {B : Structure L}

/-- All subsets of size at most three are named. Repeated entries in a list
give the same predicate and the empty list supplies the empty relation. -/
def SmallUnary (B : Structure L) := ∀ xs : List B.D, xs.length ≤ 3 → Named B (fun x => x∈xs)

theorem named_closed {p : B.D → Prop} (hp : Named B p) {f : (Fin n → B.D) → B.D}
    (fp : B.pol f) (xs : Fin n → B.D) (h : ∀ j, p (xs j)) : p (f xs) := by
  obtain ⟨r,ar,rel⟩ := hp
  have pres := fp r (fun j _ => xs j) (fun j => (rel _).2 (fun _ => h j))
  exact (rel _).1 pres ⟨0,by omega⟩

theorem small_core (h : SmallUnary B) : IsCore B := by
  intro w
  have fix (x : B.D) : w.map () x=x := by
    obtain ⟨r,ar,rel⟩ := h [x] (by change 1≤3; decide)
    have pr := w.pres r (fun _ => x) ((rel _).2 (fun _ => by simp))
    simpa using (rel _).1 pr ⟨0,by omega⟩
  exact ⟨w,fun x => (fix _).trans (fix x),fun x => (fix _).trans (fix x)⟩

theorem small_idempotent (h : SmallUnary B) {f : (Fin n → B.D) → B.D} (fp : B.pol f) (x : B.D) :
    f (fun _ => x)=x := by
  simpa using named_closed (h [x] (by change 1≤3; decide)) fp (fun _ => x) (fun _ => by simp)

theorem small_pair_closed (h : SmallUnary B) {f : (Fin n → B.D) → B.D} (fp : B.pol f)
    (a b : B.D) (u : Fin n → Bool) :
    f (fun j => chooseBit (u j) a b)=a ∨ f (fun j => chooseBit (u j) a b)=b := by
  simpa using named_closed (h [a,b] (by change 2≤3; decide)) fp (fun j => chooseBit (u j) a b)
    (by intro j; cases z : u j <;> simp [chooseBit,z])

theorem small_triple_closed (h : SmallUnary B) {f : (Fin 3 → B.D) → B.D} (fp : B.pol f) (a b c : B.D) :
    f (triple a b c)=a ∨ f (triple a b c)=b ∨ f (triple a b c)=c := by
  simpa using named_closed (h [a,b,c] (by change 3≤3; decide)) fp (triple a b c)
    (by intro j; by_cases e : j=0 <;> by_cases q : j=1 <;> simp [triple,e,q])
end ConservativeCSP.Ordinary
