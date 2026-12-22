module
public import KK.Language
@[expose] public section
namespace KK.Ordinary
variable {L : Lang}

/-- Every endomorphism is an automorphism. -/
def IsCore (C : Structure L) := ∀ f : Hom C.model C.model,
  ∃ g : Hom C.model C.model, (∀ x, g.map () (f.map () x) = x) ∧
    ∀ x, f.map () (g.map () x) = x

def CoreOf (C B : Structure L) := Finite C ∧ IsCore C ∧
  Nonempty (Hom C.model B.model) ∧ Nonempty (Hom B.model C.model)

def CoreChain (B : Structure L) := ∃ C, CoreOf C B ∧ Nonempty (Chain C.model)

def NecessityInput := ∀ {G} (C : Structure G), Finite C → Nonempty C.D →
  IsCore C → PathwidthDuality C.model → Nonempty (Chain C.model)

def DalmauEquivalence := ∀ {G} (B : Structure G), Finite B → Nonempty B.D →
  (PathwidthDuality B.model ↔ LinearDatalog B)

/-- Four conditions in the order of the manuscript. -/
structure Classification (B : Structure L) : Prop where
  core_path : CoreChain B ↔ PathwidthDuality B.model
  path_linear : PathwidthDuality B.model ↔ LinearDatalog B
  linear_exclusions : LinearDatalog B ↔ Excludes B
end KK.Ordinary
