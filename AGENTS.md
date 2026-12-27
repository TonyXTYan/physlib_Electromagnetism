# Working on physlib_Electromagnetism

Read the [README](README.md) and [memory index](.ai/memory/MEMORY.md), then only the records needed
for the task. This library is for reusable physics. Proofs specific to a numerical algorithm stay
with [EMKit](https://github.com/TonyXTYan/EMKit).

## Build and check

Look up existing results in the [survey](scout/README.md). Keep its upstream inventory separate
from [our generated reference](docs/README.md). See the survey for the optional full dependency audit.

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean
```

Include the final axiom-check line with each result. Regenerate and commit `docs/` when the
statements, docstrings or import list change. The generator removes stale pages. Keep handwritten
material outside `docs/`. CI checks the build, axioms and reference on pushes and pull requests.

## Proofs

- Check Mathlib, the pinned [Physlib fork](https://github.com/TonyXTYan/physlib), upstream proposals
  and the [external catalogue](interop/README.md) before designing a proof. Prefer a direct
  import, then a bridge. Document any remaining gap before proving a result from scratch.
  Run the pin, licence and axiom checks there before promoting a candidate to the library.
- Keep the Lean, Mathlib and Physlib pins aligned with the sibling libraries. Route changes to
  Physlib itself through the fork.
- Make the hypotheses explicit in the docstring, README and pull request. Check that they are
  satisfiable. State units, orientation, field conventions, regularity and the treatment of sources.
- No `sorry`, `native_decide` or added axioms. Only `propext`, `Classical.choice` and `Quot.sound` are
  allowed. Give new Lean files the sibling Apache 2.0 header and import each module in
  `PhyslibElectromagnetism.lean`. Keep optional interoperability probes under `interop/probes/`
  outside this import list until their dependencies are compatible.

## Changes and records

- After initial setup, work on a branch such as `formalise/<topic>`, `fix/<topic>` or `docs/<topic>`.
  Open a pull request. Merge only with passing checks and Tony's agreement. Update branches one
  at a time because they share the root import list and generated documentation.
- Keep changes focused. Ask before hard-to-reverse choices. Write in British English.
- Keep open questions in `.ai/memory/project_<topic>.md`. When requested or accepted, record a decision
  and its reason in `.ai/memory/results/<yyyy-mm-dd>-<topic>.md` with `date` and `status: settled` in
  the front matter. Update the index with one line per file.
- Move superseded decisions to `.ai/memory/deprecated/` with a dated note linking the replacement
  and explaining why. Preserve the history. Keep useful session notes in `.ai/sessions/<yyyy-mm-dd>-<topic>/`.
- All records are public. Keep private project names, local paths, credentials and unpublished data
  out of files, commits and pull requests.
