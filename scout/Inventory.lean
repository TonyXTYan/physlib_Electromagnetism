/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
The optional upstream survey. Pass the compiled module names listed in scout/README.md.
Print a tab-separated index of public source declarations and their axiom dependencies.
Keep this separate from the everyday build and the reference for our own library.
-/

open Lean Meta

def inventory (modules : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut rows := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if n.isInternalDetail || isPrivateName n || isAuxRecursor env n ||
          isNoConfusion env n || env.isProjectionFn n || (← isMatcher n) then continue
      let some r := declRangeExt.find? env n | continue
      let some c := env.find? n | continue
      let kind ← if ← isInstance n then pure "instance" else
        match c with
        | .thmInfo _ => pure "theorem"
        | .defnInfo d => pure (if d.hints.isAbbrev then "abbrev" else "def")
        | .inductInfo _ => pure (if isStructure env n then "structure" else "inductive")
        | .axiomInfo _ => pure "axiom"
        | .opaqueInfo _ => pure "opaque"
        | _ => continue
      let axs ← collectAxioms n
      let deps := String.intercalate ", " (axs.toList.map toString)
      rows := rows.push s!"{n}\t{kind}\t{mod}\t{r.range.pos.line}\t{deps}"
  return rows.qsort (· < ·)

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "supply the Physlib modules to index"
  let modules := args.toArray.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.map fun m => { module := m }) {} (loadExts := true)
  let (rows, _) ← MetaM.toIO (inventory modules)
    { fileName := "", fileMap := default, maxHeartbeats := 0, options := {} } { env }
  if rows.isEmpty then throw <| IO.userError "empty inventory"
  IO.println "name\tkind\tmodule\tline\taxioms"
  for row in rows do IO.println row
