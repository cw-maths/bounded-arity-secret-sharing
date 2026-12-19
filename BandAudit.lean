import BoundedArity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Reproducible bounded-width axiom audit

From the project root run `lake build BoundedArity`,
then `lake env lean BandAudit.lean`. This standalone audit deliberately uses the non-`module` import
mode to include the private theorem declarations of transitive imports.
Selection is by defining module, including theorems in `BoundedArity` or other
namespaces. Counts include private and compiler-generated theorem declarations.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modulePrefix := `BoundedArity.Band
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut counts : Array (Name × Nat) := #[]
  let mut total := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless modulePrefix.isPrefixOf modName do continue
    let mut n := 0
    for decl in env.header.moduleData[i]!.constants do
      match decl with
      | .axiomInfo val => throwError "Band module {modName} declares axiom {val.name}"
      | .thmInfo val =>
        let used ← collectAxioms val.name
        let unexpected := used.filter (fun ax => !allowed.contains ax)
        unless unexpected.isEmpty do
          throwError "Theorem {val.name} in {modName} depends on forbidden axioms {unexpected}"
        n := n + 1
      | _ => pure ()
    counts := counts.push (modName, n)
    total := total + n
  if total == 0 then throwError "No bounded-width theorems found in the imported environment"
  let root := ("BoundedArity" : System.FilePath) / "Band"
  for file in (← root.walkDir) do
    if file.extension == some "lean" then
      let srcModule := (file.withExtension "").components.foldl Name.str .anonymous
      unless counts.any (fun entry => entry.1 == srcModule) do
        throwError "Source module {srcModule} is absent from the audited import graph"
  for (modName, n) in counts.qsort (fun x y => Name.lt x.1 y.1) do
    logInfo m!"{modName}: {n} theorem declarations checked"
  logInfo m!"PASS: {total} theorem declarations in {counts.size} Band modules; allowed axioms {allowed}"

open BoundedArity.Band

#check band_witness
#check band_ceiling
#check band_rank_ceilings
#check almost_all_ceiling
#check almost_all_ceiling_by_parity
#check almost_all_rank_ceilings
#check band_bit_model
#check band_bit_entropy
#check BitModel.uniformBitWitness
#check band_countable_ceiling
#check almost_all_any_arity
#check band_simultaneous
#check sliceFraction_le_simultaneous
#check korshunovInput_of_slices
#check almost_all_simultaneous
#check almost_all_simultaneous_of_slices
#check WorkedExample.grouped_values
#check WorkedExample.arity_three_constants
