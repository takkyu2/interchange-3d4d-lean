module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Local inspection of theorem types, definitions, and logical closures

Adapted from `scripts/Interface.lean` in `square-interchange-lean` (Apache-2.0).

This local verification script inspects the constant maps of the independently
compiled `Challenge` and `Solution` modules before serialization, and should be
run only on trusted local builds. Independent replay from untrusted exports is
performed separately by Lake Comparator and its kernels. This file is never
imported by any proof module.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`Toth34).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  -- Separate modules can emit the same equation lemma. Count each kernel name once.
  let unique := (Std.HashSet.ofArray locals).toArray
  IO.println s!"{n} has {locals.size} local entries and {unique.size} distinct kernel names."
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, unique)

/-- Start the same Lake traversal at *every* local kernel declaration, including
private lemmas, generated auxiliaries, constructors and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut recursion := #[]
  let mut roots := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial then
      -- Compiling a recursive definition creates a separate implementation.
      -- Its source constant must have a total kernel definition.
      let .str parent "_unsafe_rec" := n | throw (IO.userError s!"Unexpected recursion {n}")
      let some (.defnInfo defn) := env.constMap[parent]?
        | throw (IO.userError s!"Missing kernel definition {parent}")
      unless defn.safety == .safe do throw (IO.userError s!"Non-total parent {parent}")
      recursion := recursion.push n
    if !ci.isPartial && !ci.isUnsafe then roots := roots.push n
    if ci.isUnsafe then
      throw (IO.userError s!"Unexpected unsafe local implementation {n}")
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  IO.println s!"{label} implementation details for {recursion.size} recursive definitions."
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  -- The logical closure excludes executable implementations. Traverse them too
  -- to check dependencies without allowing them to justify any theorem.
  IO.ofExcept <| (Lake.Check.Axioms.loop.run ctx).run'
    { checked with worklist := recursion }
  IO.println s!"{label} logical closure {checked.checked.size}."
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

private def placeholder : Expr → Bool
  | .lam _ _ e _ => placeholder e
  | .mdata _ e => placeholder e
  | e => e.isSorry && !e.isSyntheticSorry

private def goals : Array Name := #[
    `Toth34.pairMass_le_tail, `Toth34.clock_construction, `Toth34.lattice_action,
    `Toth34.cycle_fraction, `Toth34.finite_to_infinite,
    `Toth34.three_dimensions, `Toth34.four_dimensions]

private def model : Array Name := #[
    `Toth34.Long, `Toth34.orbitIn, `Toth34.pairMass, `Toth34.Site,
    `Toth34.Edge, `Toth34.Clock, `Toth34.Layer, `Toth34.Sample,
    `Toth34.Tick, `Toth34.pieces, `Toth34.rate, `Toth34.clockLaw,
    `Toth34.layerLaw, `Toth34.law, `Toth34.lo, `Toth34.hi,
    `Toth34.sites, `Toth34.bonds, `Toth34.nextCoord, `Toth34.endpoint,
    `Toth34.ticks, `Toth34.key, `Toth34.tickOrder, `Toth34.word,
    `Toth34.run, `Toth34.box, `Toth34.lattice, `Toth34.InfiniteAt,
    `Toth34.torusTail, `Toth34.latticeTail, `Toth34.theta, `Toth34.pairProb,
    `Toth34.Construction, `Toth34.Limits, `Toth34.Existence,
    `Toth34.step, `Toth34.tip, `Toth34.ClosedLayer, `Toth34.localEdges, `Toth34.localRun]

private def common : Array Import :=
  (#[
    `Mathlib.Dynamics.PeriodicPts.Defs,
    `Mathlib.Probability.Distributions.Poisson.Basic,
    `Mathlib.Probability.ProductMeasure,
    `Mathlib.MeasureTheory.Constructions.UnitInterval,
    `Mathlib.Data.Finset.Sort,
    `Mathlib.Data.Int.Interval,
    `Mathlib.Data.Fintype.Pi,
    `Mathlib.Order.Prod.Lex.Basic,
    `Mathlib.Order.PiLex] : Array Name).map fun n => { module := n }

private def dependencies (env : LeanExport.ExportedEnv) (locals allowed : Array Name)
    (goal : Name) (dir : System.FilePath) : IO Unit := do
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, state) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := #[goal], checked := {} }
  let all := state.checked
  let mut axs := #[]
  for n in all do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Unresolved dependency {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Non-logical dependency {n}")
    if let .axiomInfo _ := ci then axs := axs.push n
  let project := locals.filter (all.contains ·)
  let path := dir / s!"{goal}.txt"
  let rows := (all.toArray.map Name.toString).qsort (· < ·)
  IO.FS.writeFile path (String.intercalate "\n" rows.toList ++ "\n")
  IO.FS.writeFile (dir / s!"{goal}.local.txt")
    (String.intercalate "\n" ((project.map Name.toString).qsort (· < ·)).toList ++ "\n")
  IO.println s!"{goal} closure {all.size}, local {project.size}, axioms {axs.qsort Name.quickLt}."
  if goal == `Toth34.three_dimensions || goal == `Toth34.four_dimensions then
    for n in #[`Toth34.Existence, `Toth34.lattice, `Toth34.clockLaw, `Toth34.pairProb,
        `Toth34.physical_lower, `Toth34.torus_estimates, `Toth34.bridge,
        `Toth34.Grid.profile_exists, `Toth34.Grid.Chart.fits, `Toth34.Grid.Chart.decay,
        `Toth34.Wiring.power_test, `Toth34.Switch.harmonic, `Toth34.Pace.onePoint,
        `Toth34.Deck.continuation, `Toth34.Torus.actual, `Toth34.stable_lattice] do
      unless all.contains n do throw (IO.userError s!"Missing dependency {n} in {goal}")

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory, dir] := args | throw (IO.userError "Expected config, module inventory and output directory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore common).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  unless names == goals && defs.isEmpty do throw (IO.userError "Unexpected comparison targets")
  for n in names do
    let some (.thmInfo question) := challenge.constMap[n]?
      | throw (IO.userError s!"Missing independent statement {n}")
    unless placeholder question.value do throw (IO.userError s!"Expected explicit placeholder {n}")
    let some (.thmInfo target) := solution.constMap[n]?
      | throw (IO.userError s!"No proof of {n}")
    unless question.toConstantVal == target.toConstantVal do
      throw (IO.userError s!"Non-identical theorem types {n}")
    if n == `Toth34.three_dimensions || n == `Toth34.four_dimensions then
      unless target.levelParams.isEmpty && target.type.isAppOfArity `Toth34.Existence 1 do
        throw (IO.userError s!"Unexpected parameters on {n}")
      IO.println s!"Closed type of {n} is {target.type}."
    dependencies solution locals permitted n dir
  auditAll "Challenge definitions" challenge (challengeLocals.filter (!names.contains ·)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"{model.size} matching model definitions, including all quantities and quantifiers."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"Matched {names.size} theorem types and checked their dependencies."
  IO.println "This diagnostic is separate from comparator export and both kernel replays."
