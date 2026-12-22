module
public import KK.Search
public import KK.Obstructions

@[expose] public section
namespace KK.Search
variable {σ : Sig} {I B : Model σ} {k : Nat}

def readRow (l : List (Var I)) (a : Assignment I B) : RowOf B l := fun v _ => a v.1 v.2

theorem sound (w : Hom I B) {s : State I B k} (h : Reached I B k s) :
    s.table (readRow s.bag w.map) := by
  induction h with
  | startHere => exact trivial
  | @move s prev l h ih =>
    exact ⟨fun r x hx _ => w.pres r x hx,readRow s.bag w.map,ih,fun _ _ _ => rfl⟩

/-- Fill coordinates outside the old bag with the new assignment. This is
a proof device. The search stores only a predicate on the current rows. -/
theorem rewind (s : State I B k) (l : List (Var I)) (hl : l.length ≤ k)
    (g : Assignment I B) (hg : (advance s l hl).table (readRow l g)) :
    ∃ f : Assignment I B, s.table (readRow s.bag f) ∧ BagRel I B l f g := by
  classical
  obtain ⟨ok,a,ha,e⟩ := hg
  let f : Assignment I B := fun i x =>
    if h : (⟨i,x⟩ : Var I) ∈ s.bag then a ⟨i,x⟩ h else g i x
  have re : readRow s.bag f = a := by
    funext v hv
    cases v
    simp [readRow,f,hv]
  have ag : Agree l f g := by
    intro i x h
    unfold f
    split
    next t => exact e ⟨i,x⟩ t h
    next => rfl
  refine ⟨f,by rwa [re],?_,ag⟩
  intro r x hx ins
  have eq : (fun j => f _ (x j)) = fun j => g _ (x j) := funext (fun j => ag _ _ (ins j))
  rw [eq]
  exact ok r x hx ins

theorem simulate (t : Tape (Var I)) (h : t.bound k) (s : State I B k) (hs : Reached I B k s) :
    ∃ u : State I B k, Reached I B k u ∧ ∀ g : Assignment I B,
      u.table (readRow u.bag g) → ∃ f, s.table (readRow s.bag f) ∧ Runs I B t f g := by
  induction t generalizing s with
  | bag l => exact ⟨advance s l h,.move hs l h,rewind s l h⟩
  | seq u v a b =>
    obtain ⟨m,hm,p⟩ := a h.1 s hs
    obtain ⟨n,hn,q⟩ := b h.2 m hm
    refine ⟨n,hn,?_⟩
    intro g hg
    obtain ⟨z,hz,r⟩ := q g hg
    obtain ⟨f,hf,r'⟩ := p z hz
    exact ⟨f,hf,z,r',r⟩

theorem of_pathwidth (live : ∀ i, Nonempty (B.D i)) (pw : PathwidthDuality B) :
    Decides B := by
  classical
  obtain ⟨k,d⟩ := pw
  refine ⟨k,fun I ei => ⟨?_,?_⟩⟩
  · rintro ⟨s,h,empty⟩ ⟨w⟩
    exact empty _ (sound w h)
  · intro no
    apply Classical.byContradiction
    intro nr
    apply no
    apply obstruction_to_tapes d I ei
    intro t ht
    obtain ⟨u,hu,r⟩ := simulate t ht (start I B k) .startHere
    obtain ⟨b,hb⟩ : ∃ b, u.table b := by
      exact Classical.byContradiction (fun h => nr ⟨u,hu,fun a ha => h ⟨a,ha⟩⟩)
    let g : Assignment I B := fun i x =>
      if h : (⟨i,x⟩ : Var I) ∈ u.bag then b ⟨i,x⟩ h else Classical.choice (live i)
    have re : readRow u.bag g = b := by
      funext v hv
      cases v
      simp [readRow,g,hv]
    obtain ⟨f,_,run⟩ := r g (by rwa [re])
    exact ⟨f,g,run⟩
end KK.Search
