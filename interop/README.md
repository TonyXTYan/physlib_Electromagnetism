# Lean interoperability

[Programme and sibling issues](https://github.com/TonyXTYan/physlib_Electromagnetism/issues/2)
· [External theorems](theorems.tsv) · [Source revisions and licence records](projects.json)
· [Pinned Physlib inventory](../scout/physlib.tsv)

Start with a quantity or theorem name. The search matches every word, ignoring case,
and prints the hypotheses in brief, reuse notes and an immutable source link.
The TSV is also searchable on GitHub. Use Python 3.9 or newer from the repository root.

```sh
python3 -B interop/catalogue.py search flux
python3 -B interop/catalogue.py search lean4em helmholtz
python3 -B interop/catalogue.py search openai port
grep -i 'continuityEquation' scout/physlib.tsv
```

Before writing a new proof, check Mathlib, Physlib, the siblings and the external results.
Read the full Lean statement. Try the narrowest import first. If the objects differ,
prove the change of coordinates, units, regularity or hypotheses once. Record any
remaining obstruction before taking on a separate proof.

## Pilot results

The target is Lean 4.36.0, [Mathlib fc4f59e5][mathlib] and [Physlib 9e41c325][physlib].
Of 14 external declarations, four are imported by the library, five compiled unchanged
in isolation, three needed a temporary port and two are indexed from source only.
The 12 checked results and ten local bridge theorems used only `propext`,
`Classical.choice` and `Quot.sound` in this environment.

| Project and upstream Lean | Evidence at the host pins | Bridge and next step |
| --- | --- | --- |
| [TauCeti][tau], 4.36.0 | **import**. Two results from the same fork and revision used in Quantum Optics. All common Lake pins agree. | [Coulomb](../docs/PhyslibElectromagnetism/Interop/Coulomb.md) connects the scalar potential distribution to the fundamental solution and obtains the sign of the weak Poisson equation. |
| [Atlas Coelestis][atlas], 4.37.0-rc2 | **probe**. Centred flux and both Fresnel equivalences compile. The latter import the retained Stoodfast module. Atlas also vendors [another Physlib][vendored]. | [AtlasFlux](probes/AtlasFlux.lean) relates the centred sphere flux to the weak source at zero, for positive radius. Seek a small upstream package without duplicate Physlib modules. Use `Coelestis` proofs. `CoelestisStatements` contains placeholders with the same names. |
| [Maxwell 1865][maxwell], 4.36.0 | **import**. The direct Physlib pin overrides community Physlib `3a61c790`. All other shared pins agree. The audit checks both sides of that override and the [NOTICE][notice]. | [MaxwellBox](../docs/PhyslibElectromagnetism/Interop/MaxwellBox.md) uses the corrected equations at rest, positive μ and k, smooth potentials, charge and current, and an ordered box. The derivative stays inside the integral. A growing charge density gives a strictly negative outward current. |
| [Lean4EM][lean4em], 4.33.0 | **probe**. The electric and magnetic Helmholtz theorems compile with the host Mathlib despite the different lockfile. | [Phasor](probes/Phasor.lean) uses exp(−iωt), constant vacuum coefficients and componentwise C² fields to obtain (ω/c)². [Quantum Optics](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/14) imports Lean4EM directly and proves spatial analyticity and unique continuation. |
| [OpenAI Math][openai], 4.34.1 | **port**. Its Mathlib and TauCeti pins differ. [Line 36][port] needs an explicit real endpoint in `isOpen_Ioi` under 4.36.0. All three selected proof bodies are unchanged. | [Energy](probes/Energy.lean) applies the normalised bound to E and cB, giving ‖E×B‖/μ₀ ≤ c(ε₀‖E‖² + ‖B‖²/μ₀)/2 for arbitrary fields. Seek an upstream compatibility fix. The global Vlasov theorem is outside the probe. |

**source** marks TauCeti's centred derivative flux and Atlas's Poynting theorem.
The audit checks their source positions but makes no assertion about their axiom
closure. In particular the Atlas result imports two broad bundles of vendored modules.

## Repeat the checks

After [building the library](../README.md#build-and-use), run the commands below.
The family check takes the parent of sibling checkouts. It reads their actual working
toolchains and resolved manifests, including inherited packages. It checks all six
required projects and includes any additional `physlib_*` directories.

```sh
python3 -B -m unittest discover -s interop
python3 interop/family.py ..
lake env python3 -B interop/catalogue.py audit tau
lake env python3 -B interop/catalogue.py audit maxwell
```

The family check rejects missing or duplicate packages, unresolved pins, different
sources, revisions, subdirectories or Lean versions, and cycles among sibling packages.
A checkout ahead of a sibling's locked revision generates a warning. In the pilot,
Cold Atoms pinned Quantum Mechanics `399f56f877a2` while its checkout was at
`0a8ab3b255aa`. All six agreed on the shared pins. A manifest check alone cannot
establish module compatibility or the absence of declaration collisions.

TauCeti and MaxwellLean enter the library build. The other three tests are opt-in because
compiling Lean sources can execute code. Review the pinned sources first. Pass
a Git repository containing the listed commit. The runner reads blobs at that commit,
compiles only listed files in a temporary directory using the host dependencies, and
leaves the source checkout and both Lake manifests alone. Run one probe at a time.

```sh
lake env python3 -B interop/catalogue.py audit atlas ../atlas-coelestis
lake env python3 -B interop/catalogue.py audit lean4em ../Lean4EM
lake env python3 -B interop/catalogue.py audit openai ../math --port
```

The OpenAI command takes the repository root containing `lean/`. Omit `--port`
to reproduce the failure in `exists_local_retarded_branch`. The port adds
`(a := (0 : ℝ))` to that single use of `isOpen_Ioi` in the temporary file.
A successful probe covers the selected module closure. It leaves resolution of the
upstream package, its other modules and its full test suite open.

## Review a new entry or pin

1. Add the source commit, package root and resolved revisions in [projects.json](projects.json).
   Inspect copyright, licence, notice files and vendored code at that revision. Record
   each reviewed file's Git blob ID with `git rev-parse <commit>:<path>`.
   The runner compares the IDs and checks for new top-level notices in reviewed directories.
   A file fingerprint detects changes. Human review determines the obligations.
2. Add the qualified name, actual proving module, line, hypotheses and proposed
   use in [theorems.tsv](theorems.tsv). Put the optional modules in dependency order.
   Avoid cycles between libraries. Keep experimental imports in [probes](probes/).
3. Run the audit. It compares every common package by source and revision, then uses
   [Lean's inventory](../scout/Inventory.lean) to check origin, theorem kind and transitive
   axioms. Missing results, an empty bridge or a forbidden axiom fail the run.
   Inspect explicit hypotheses separately. The allowance for axioms does not establish
   that a model has an instance or that its assumptions describe the intended physics.
4. For a library import, align the pins, add the module to the root, check the full
   library, regenerate the reference and add the audit to CI. Repeat on pin changes.

### Licence scope

The pilot imports through Lake or compiles transiently from the named checkouts.
No upstream proof files are redistributed here. TauCeti, Atlas (including the
[Stoodfast port][stoodfast]), Maxwell 1865 and [OpenAI's Lean package][openai-licence]
use Apache-2.0. Keep licences and applicable notices when distributing, identify
modifications and review Maxwell's [NOTICE][notice] separately from its historical
scans. [Lean4EM][mit] uses MIT. Preserve its copyright and permission notice with
copies or substantial portions. These findings cover the selected Lean sources.

[mathlib]: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842
[physlib]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3
[tau]: https://github.com/TonyXTYan/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f
[atlas]: https://github.com/sherrylixuecheng/atlas-coelestis/tree/6960ba25e98c41bb3cc3f0c26fa5bdd84070beb9
[vendored]: https://github.com/sherrylixuecheng/atlas-coelestis/blob/6960ba25e98c41bb3cc3f0c26fa5bdd84070beb9/vendor/physlib/PORTING.md
[stoodfast]: https://github.com/sherrylixuecheng/atlas-coelestis/blob/6960ba25e98c41bb3cc3f0c26fa5bdd84070beb9/vendor/stoodfast-lean/PORTING.md
[maxwell]: https://github.com/kitdev-ai/maxwell-1865-lean/tree/9e4533ed83b00f6dd12a44c47940892a81216342
[notice]: https://github.com/kitdev-ai/maxwell-1865-lean/blob/9e4533ed83b00f6dd12a44c47940892a81216342/NOTICE
[lean4em]: https://github.com/SheenaAsuka/Lean4EM/tree/ea1eae85a532908b0585b1697b163cabf729b8c1
[mit]: https://github.com/SheenaAsuka/Lean4EM/blob/ea1eae85a532908b0585b1697b163cabf729b8c1/LICENSE
[openai]: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
[openai-licence]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE
[port]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/VlasovMaxwell/Flow/ExtendedLorentz.lean#L36
