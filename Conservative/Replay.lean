import Lean
/-! Replay the conservative proof and both examples in a fresh Std environment. -/
open Lean

def selected : List Name := [
  `ConservativeCSP.Ordinary.six_conditions,
  `ConservativeCSP.Ordinary.six_conditions_small_unaries,
  `ConservativeCSP.Ordinary.failed_pair,
  `ConservativeCSP.Ordinary.finite_preservation,
  `ConservativeCSP.Ordinary.kk_no_construction,
  `ConservativeCSP.typed_pair_theorem,
  `ConservativeCSP.obstruction_transfer,
  `ConservativeCSP.dual_iff_obstruction,
  `ConservativeCSP.FourVertex.program_correct,
  `ConservativeCSP.Phases.conservative,
  `ConservativeCSP.Phases.pair_tables,
  `ConservativeCSP.Phases.preservation,
  `ConservativeCSP.Phases.profiles,
  `ConservativeCSP.Phases.leaf_domains]

def permitted : List Name := [`propext,`Quot.sound,`Classical.choice]
abbrev Decls := Std.HashMap Name ConstantInfo

def additions (base env : Environment) : IO Decls := do
  let mut result : Decls := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (base.getModuleIdx? m).isNone then
      unless m.getRoot == `ConservativeCSP do
        throw (IO.userError s!"unexpected import {m}")
      for c in env.header.moduleData[i]!.constants do
        if let .axiomInfo _ := c then throw (IO.userError s!"new axiom {c.name}")
        if !c.isUnsafe && !c.isPartial then result := result.insert c.name c
  return result

def auditAxioms (env : Environment) : IO Unit := do
  for n in selected do
    let some (.thmInfo _) := env.find? n | throw (IO.userError s!"missing theorem {n}")
    let (_,st) := ((CollectAxioms.collect n).run env).run {}
    IO.println s!"  {n} uses {st.axioms}"
    for a in st.axioms do
      unless permitted.contains a do throw (IO.userError s!"forbidden dependency {a}")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init},{module := `Std}] {}
  let proof ← importModules #[{module := `ConservativeCSP}] {}
  let source ← additions base proof
  IO.println s!"Replaying the conservative proof with {source.size} declarations"
  let checked ← base.replay source
  auditAxioms checked
  IO.println "Conservative kernel replay passed."
