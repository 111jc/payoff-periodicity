import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let project ← importModules #[{module := `Family}] {} 0
  let expected := #[`Discrepancy, `Periodicity, `PayoffData, `Examples, `Family]
  let extraModules := project.header.moduleNames.filter (!base.header.moduleNames.contains ·)
  unless expected.all extraModules.contains && extraModules.all expected.contains do
    throw <| IO.userError s!"Unexpected modules over Std: {extraModules}"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut implementationOnly := 0
  for (name, ci) in project.constants.toList do
    unless base.contains name do
      if ci.isUnsafe || ci.isPartial then
        implementationOnly := implementationOnly + 1
      else
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected safe axiom in project: {name}"
        decls := decls.insert name ci
  let checked ← Environment.replay decls base
  let endpoints := #[`PayoffPeriod.affine_period, `PayoffPeriod.discrepancy_period,
                     `PayoffPeriod.max_only, `PayoffPeriod.bounded_period_test,
                     `PayoffPeriod.Example.tail_word, `PayoffPeriod.Example.exact_family]
  for n in endpoints do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"Missing replayed theorem: {n}"
  IO.println s!"Kernel replay accepted {decls.size} safe total declarations over Init and Std."
  IO.println s!"All {endpoints.size} endpoints present. New safe axioms: 0."
  IO.println s!"Compiler-generated unsafe/partial implementation declarations outside proof replay: {implementationOnly}."
