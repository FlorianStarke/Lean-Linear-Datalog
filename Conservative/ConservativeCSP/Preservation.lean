import ConservativeCSP.Boolean
namespace ConservativeCSP.Ordinary

private theorem indices {X : Type} (e : Enumerated X) :
    ∃ (n : Nat) (decode : Fin n → X) (encode : X → Fin n), ∀ x, decode (encode x)=x := by
  let l := listing e
  have pos (x : X) : ∃ j : Fin l.length, l.get j=x := List.get_of_mem (covers e x)
  exact ⟨l.length,l.get,fun x => Classical.choose (pos x),fun x => Classical.choose_spec (pos x)⟩

/-- Finite preservation for a nonempty relation. Each row of the relation
gives a coordinate. The existential variables are the elements of the
corresponding direct power, and the formula includes its positive diagram. -/
theorem finite_preservation : Geiger := by
  classical
  intro L B finite k R nonempty closed
  obtain ⟨n,row,number,rows⟩ := indices (enum_sub (enum_pi k (fun _ => B.D) (fun _ => finite.1)) R)
  obtain ⟨t₀,hr₀⟩ := nonempty
  have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) (number ⟨t₀,hr₀⟩).isLt
  let V := Fin n → B.D
  obtain ⟨m,decode,idOf,get_id⟩ := indices (enum_pi n (fun _ => B.D) (fun _ => finite.1))
  let col (j : Fin k) : V := fun i => (row i).val j
  let facts (r : L.R) (v : Fin (L.ar r) → V) := ∀ i, B.rel r (fun j => v j i)
  let eFacts := enum_sigma finite.2.1 (fun r => enum_sub
    (enum_pi (L.ar r) (fun _ => V) (fun _ => enum_pi n (fun _ => B.D) (fun _ => finite.1))) (facts r))
  let atom (p : (r : L.R) × {v // facts r v}) : Atom L (Fin k ⊕ Fin m) :=
    .rel p.1 (fun j => .inr (idOf (p.2.val j)))
  let pin (j : Fin k) : Atom L (Fin k ⊕ Fin m) := .eq (.inl j) (.inr (idOf (col j)))
  refine ⟨m,(listing eFacts).map atom ++ (listing (enumFin k)).map pin,?_⟩
  intro t; constructor
  · intro ht
    let i := number ⟨t,ht⟩
    refine ⟨fun z => decode z i,?_⟩
    intro b hb
    rcases List.mem_append.mp hb with rel | eq
    · obtain ⟨⟨r,v,hv⟩,_,rfl⟩ := List.mem_map.mp rel
      change B.rel r (fun j => decode (idOf (v j)) i)
      simpa only [get_id] using hv i
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp eq
      change t j = decode (idOf (col j)) i
      rw [get_id]
      exact (congrArg (fun z : {z // R z} => z.val j) (rows ⟨t,ht⟩)).symm
  · rintro ⟨z,hz⟩
    let f (v : V) := z (idOf v)
    have poly : B.pol f := by
      intro r ts ht
      let v (j) : V := fun i => ts i j
      let p : (a : L.R) × {w // facts a w} := ⟨r,v,ht⟩
      exact hz (atom p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,covers eFacts p,rfl⟩))
    have pins (j) : t j=f (col j) :=
      hz (pin j) (List.mem_append_right _ (List.mem_map.mpr ⟨j,covers _ j,rfl⟩))
    have result := closed n f pos poly (fun i => (row i).val) (fun i => (row i).property)
    exact Eq.mp (congrArg R (funext (fun j => (pins j).symm))) result
end ConservativeCSP.Ordinary
