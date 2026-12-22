module
public import KK.Lift
/-! Construction of the absorbing binary operation in the search appendix. -/
@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- A near-unanimity lifts to the replacement domain by applying the row retraction. -/
theorem nu_bare {q : Bin B} (hp : BP q) (hr : Retr q) (h : allNU B) : allNU (bare q) := by
  classical
  obtain ⟨f,nf⟩ := h
  let v : Op (bare q) f.K := fun p x =>
    ⟨q p.1 p.2 (f.op p.1 (fun j => (x j).val)),_,rfl⟩
  have vp : Pres v := by
    intro r ts ht
    cases r with
    | tag r a ha => exact hp r a _ ha (f.poly r (fun k j => (ts k j).val) ht)
    | unary => obtain ⟨k,_⟩ := f.three; exact (ht k).elim
  have vd (p x) : v p (fun _ => x) = x := by
    apply Subtype.ext
    unfold v; simp only [f.idem]; exact row_fixed hr x.property
  have single (p) (a b : (bare q).D p) (j : f.K) : v p (spike j a b) = a := by
    apply Subtype.ext
    have e : (fun k => (spike j a b k).val) = spike j a.val b.val := by
      funext k; by_cases eq : k=j <;> simp [spike,eq]
    change q p.1 p.2 (f.op p.1 _) = a.val
    rw [e,(nf p.1 a.val b.val j).1]; exact row_fixed hr a.property
  exact ⟨⟨_,f.finite,f.three,v,vp,vd⟩,fun p a b j => ⟨single p a b j,single p b a j⟩⟩

/-- Choose a shortest list of coordinates whose minor reflects the tag.
Split off its first coordinate. Both proper parts give nonunits. -/
theorem nu_meet {P : Pointed B} (m : Two P) (h : allNU B) : HasMeet P := by
  classical
  obtain ⟨f,nf⟩ := h
  let v (l : List f.K) : Unary B := fun i x => f.op i (fun j => if j ∈ l then x else P.z i)
  have full : Reflect P (v (listing f.finite)) := by
    intro i x hx
    have mem (j : f.K) : j ∈ listing f.finite := covers _ _
    simpa only [v,mem,if_true,f.idem] using hx
  obtain ⟨l,ok,least⟩ := minimum List.length (fun l => Reflect P (v l)) full
  obtain ⟨i₀,x₀,ne⟩ := m.nontrivial
  cases l with
  | nil => exact (ne (ok i₀ x₀ (by simp [v,f.idem]))).elim
  | cons a l =>
    let t : Bin B := fun i x y =>
      f.op i (fun j => if j=a then x else if j∈l then y else P.z i)
    have ht : Based P t := by
      constructor
      · intro r x y hx hy
        let z : Tuple B.D r := fun j => P.z (σ.ty r j)
        let ts := fun j : f.K => if j=a then x else if j∈l then y else z
        have good (j) : B.rel r (ts j) := by
          unfold ts; split
          · exact hx
          · split
            · exact hy
            · exact P.constant r x hx
        apply Eq.mp _ (f.poly r ts good)
        apply congrArg (B.rel r); funext b; apply congrArg (f.op _); funext j
        by_cases e : j=a <;> by_cases h : j∈l <;> simp [ts,z,e,h]
      · intro i; simp [t,f.idem]
    apply normalize_meet m ht
    · have eq : diagonal t = v (a::l) := by
        funext i x; apply congrArg (f.op i); funext j
        by_cases e : j=a <;> simp [e]
      rwa [eq]
    · intro ref
      apply ne; apply ref
      apply Eq.trans _ (nf i₀ (P.z i₀) x₀ a).1
      apply congrArg (f.op i₀); funext j
      simp [spike]
    · let rest := l.filter (fun j => decide (j ≠ a))
      have eq : rhs P t = v rest := by
        funext i x; apply congrArg (f.op i); funext j
        by_cases e : j=a <;> simp [rest,e]
      rw [eq]
      intro h
      have low := least rest h
      have le : rest.length ≤ l.length := List.length_filter_le _ _
      simp only [List.length_cons] at low; omega

def Absorbs (B : Model σ) (z : Carrier B) := ∃ s : Bin B, BP s ∧ Diag s ∧
  (∀ i x, s i (z i) x = z i) ∧ ∀ i x, s i x (z i) = z i

theorem restore_meet {q : Bin B} (d : Diag q) (h : HasMeet (mark d)) :
    Absorbs (liftTarget q) (tagVal d) := by
  obtain ⟨s,hp,hd,axes⟩ := h
  refine ⟨s,?_,hd,axes⟩
  intro r x y hx hy
  cases r with
  | tag r a h => exact hp (.tag r a h) x y hx hy
  | unary i a b =>
    let j : Fin 1 := 0
    have e : x j = y j := Subtype.ext ((show (x j).val=b from hx).trans
      (show (y j).val=b from hy).symm)
    change (s ⟨i,a⟩ (x j) (y j)).val = b
    rw [e,hd]; exact hy

theorem two_marks (T : Template) {q : Bin T.B} (d : Diag q) (mv : Moves q)
    (least : MinimalPoint (mark d)) : Two (mark d) := by
  refine ⟨(T.lift q d).ss,(T.lift q d).ds,?_,least⟩
  obtain ⟨i,a,b,ne,h⟩ := mv
  exact ⟨⟨i,a⟩,⟨b,b,h⟩,fun e => ne (congrArg Subtype.val e.symm)⟩

/-- lem:nu-search, including the case in which decision stops immediately. -/
theorem search_arrow (block : BlockerInput) (T : Template) (c : Chain T.B)
    (big : ∃ i, 2 ≤ T.size i) :
    ∃ (q : Bin T.B) (d : Diag q), BP q ∧ Retr q ∧ Moves q ∧
      Absorbs (liftTarget q) (tagVal d) := by
  classical
  by_cases nu : allNU T.B
  · obtain ⟨i,large⟩ := big
    obtain ⟨x⟩ := T.live i
    obtain ⟨y,ne⟩ := another (T.ds i) x large
    let r : Bin T.B := fun _ _ b => b
    have rp : BP r := fun _ _ _ _ hb => hb
    obtain ⟨q,hp,⟨hd,hr⟩,mv,least⟩ := minimal_in T (fun q => Diag q ∧ Retr q) r rp
      ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩ ⟨i,y,x,ne,rfl⟩
    have m := two_idempotents_general hp hd hr (fun f fp fd fr _ => least f fp ⟨fd,fr⟩)
    exact ⟨q,hd,hp,hr,mv,restore_meet hd (nu_meet (two_marks T hd mv m) (nu_bare hp hr nu))⟩
  · obtain ⟨A⟩ := block T ⟨c⟩ nu
    obtain ⟨q,hp,sl,mv,least⟩ := minimal_sl T A c
    have m := two_marks T sl.1 mv (two_idempotents hp sl least)
    exact ⟨q,sl.1,hp,sl.2.1,mv,restore_meet sl.1
      (meet_exists (markedJoin hp sl) m (bareChain (liftChain c hp sl.2.1)))⟩
end KK
