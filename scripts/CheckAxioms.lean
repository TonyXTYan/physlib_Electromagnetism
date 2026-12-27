/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibElectromagnetism
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
After `lake build`, check that the compiled root directly imports every source module and
that every declaration, including private helpers, depends only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `PhyslibElectromagnetism
  let some idx := env.header.moduleNames.idxOf? root
    | throwError "missing root module {root}"
  let imports := env.header.moduleData[idx]!.imports.map (·.module)
  forEachModuleInDir root.toString fun name => do
    let mod := root ++ name
    unless imports.contains mod do
      logError m!"missing `import {mod}` in {root}.lean"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless root.isPrefixOf mod do continue
    unless ← (modToFilePath "." mod "lean").pathExists do
      logError m!"missing source file for compiled module {mod}"
    for c in env.header.moduleData[i]!.constNames do
      let axs ← liftCoreM <| collectAxioms c
      checked := checked + 1
      let extra := axs.filter (fun a => !allowed.contains a)
      unless extra.isEmpty do bad := bad.push (c, extra)
  logInfo m!"checked {checked} declarations; standard axioms only: {bad.isEmpty}"
  -- Guard: a changed import or module prefix must not let the check pass vacuously.
  if checked == 0 then
    logError "no declarations checked: is `PhyslibElectromagnetism` imported?"
  for (c, extra) in bad do
    logError m!"{c} uses {extra}"
