# Lean interoperability

[Programme and sibling issues](https://github.com/TonyXTYan/physlib_Electromagnetism/issues/2)
· [External theorems](theorems.tsv) · [Source revisions and licence records](projects.json)
· [Family imports and bridges](bridges.tsv) · [Pinned Physlib inventory](../scout/physlib.tsv)

Search 14 external candidates and 37 results used or proved across the family.
Start with a quantity or theorem name. The search matches every word, ignoring case,
and prints the hypotheses in brief, reuse notes and an immutable source link.
Both TSV files are also searchable on GitHub. Use Python 3.9 or newer from the repository root.

```sh
python3 -B interop/catalogue.py search flux
python3 -B interop/catalogue.py search lean4em helmholtz
python3 -B interop/catalogue.py search openai port
python3 -B interop/catalogue.py search quantum carrier
python3 -B interop/catalogue.py search boost_observables
grep -i 'continuityEquation' scout/physlib.tsv
```

Before writing a new proof, check Mathlib, Physlib, the siblings and the external results.
Read the full Lean statement. Try the narrowest import first. If the objects differ,
prove the change of coordinates, units, regularity or hypotheses once. Record any
remaining obstruction before taking on a separate proof.

## Pilot results

The target is Lean 4.36.0, [Mathlib fc4f59e5][mathlib] and [Physlib 9e41c325][physlib].
In [theorems.tsv](theorems.tsv), evidence refers to the Electromagnetism build.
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

## Use all six libraries together

[Combined.lean](combined/Combined.lean) imports the six **library roots** in one Lean
environment. It does not add sibling dependencies to Electromagnetism. For a beam in
the positive x direction, the following equalities connect the models.

| Result | What the proof uses |
| --- | --- |
| `gap_ordinary` | The ensemble uses cycles per unit time. At ν = ω/(2π) its level spacing is ℏω. |
| `boosted_gap` | For a boost of speed βc along the beam with \|β\| < 1, the spacing acquires a factor √((1−β)/(1+β)). The theorem transforms the wave vector only. |
| `carrier_eq_phasor` | In units c = 1 the two real samples of a unit beam give the electric Maxwell phasor times exp(−it) after a cyclic permutation of axes. |
| `beam_vacuumPhoton` | The momentum ℏk along the beam is a vacuum carrier in the scattering model. |
| `photon_gap` | A vacuum photon of momentum q in any local frame gives a level spacing c‖q‖. |

### Reproduce the combined build

Use trusted checkouts of the five siblings beside this repository, with their GitHub
directory names. The table records the revisions used together for the catalogue.
Keep this Electromagnetism checkout on a revision containing the combined project.
The [source index](combined/sources.json) pins [62eb6c7](https://github.com/TonyXTYan/physlib_Electromagnetism/tree/62eb6c7d49e9b9c96a8b9c03a37990623e283c91)
for the two Electromagnetism bridge files. The audit compares their contents with
that snapshot. The combined project itself was added later.

| Sibling | Reusable modules | Model inputs |
| --- | --- | --- |
| [Cold Atoms](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/4d03e37fd69c27108ab747ef6037fd1bad694506) | [`Scattering.VacuumPhotons`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/4d03e37fd69c27108ab747ef6037fd1bad694506/PhyslibColdAtoms/Scattering/VacuumPhotons.lean) | Positive carrier frequencies, ħ > 0 and a separate orthogonal frame per photon. A prescribed laser envelope needs its own field proof. |
| [Quantum Mechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics/tree/3a5d6bd1789f89443dbb70a16c178697c05bd76e) | [`Dynamics.HarmonicDrive`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/3a5d6bd1789f89443dbb70a16c178697c05bd76e/PhyslibQuantumMechanics/Dynamics/HarmonicDrive.lean) | Signed dipole law and rotating-wave equations. The pulse estimate retains the detuning and intensity assumptions. |
| [Quantum Optics](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/ff4fde0b99f6825054b4961bfd4bc2ff5dd9c89a) | [`Analysis.Phasor`](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/ff4fde0b99f6825054b4961bfd4bc2ff5dd9c89a/PhyslibQuantumOptics/Analysis/Phasor.lean) | Componentwise C² regularity for one field and differentiability of the other. Continuation assumes a preconnected open set. |
| [Relativity](https://github.com/TonyXTYan/physlib_Relativity/tree/b8e828607b2e510436d29cfbee98444ccc87c0bf) | [`SR.PlaneWave`](https://github.com/TonyXTYan/physlib_Relativity/blob/b8e828607b2e510436d29cfbee98444ccc87c0bf/PhysLibRelativity/SR/PlaneWave.lean) | Positive angular frequency, a unit direction and a subluminal boost. Polarisation is separate. |
| [Statistical Mechanics](https://github.com/TonyXTYan/physlib_StatisticalMechanics/tree/0a64fca12bd5d7ad2f8bb893ddeda8715926738b) | [`Ensembles.PhotonMode`](https://github.com/TonyXTYan/physlib_StatisticalMechanics/blob/0a64fca12bd5d7ad2f8bb893ddeda8715926738b/PhyslibStatisticalMechanics/Ensembles/PhotonMode.lean) | A positive-frequency mode at positive temperature. The free energy comparison assumes a finite mean energy. |

Run these commands from the Electromagnetism root. The local path requirements in
[the project](combined/lakefile.toml) let Lake rebuild the dependants of the proposed
revisions without changing the six standalone lockfiles. In particular, Cold Atoms
on its own still pins Quantum Mechanics `399f56f8` and Statistical Mechanics `88681a51`.
The warnings about those two checkouts are expected with the revisions above.

```sh
python3 -B interop/family.py ..
cd interop/combined
lake exe cache get
lake build
lake env python3 -B ../catalogue.py combined
```

The audit compares the combined lockfile with the individual manifests, rejects duplicate
compiled module paths, checks the licence and notice files against reviewed Git blobs,
and compares the Lean source files against the permalinks. Keep the commits in [sources.json](combined/sources.json)
and [projects.json](projects.json) available in the corresponding Git repositories.
A shallow clone may need to fetch a listed commit. Lean checks the module, theorem
kind and transitive axioms of the 37 entries in [bridges.tsv](bridges.tsv), the six
TauCeti, MaxwellLean and Lean4EM imports from the pilot, and the five results above.
This optional check requires the sibling checkouts. CI on the main package checks its
own imports, the catalogue and the structure of the combined lockfile.

Mathlib, Physlib and the six sibling sources use Apache-2.0. No separate top-level
notice was present at those revisions. Preserve licences and any applicable notices
when distributing copies. The specific external sources are covered below.

## Repeat the checks

After [building the library](../README.md#build-and-use), run the commands below.
The family check takes the parent of sibling checkouts. It reads their actual working
toolchains and resolved manifests, including inherited packages. It checks all six
required projects and includes any additional `physlib_*` directories.

```sh
python3 -B -m unittest discover -s interop
python3 -B interop/family.py ..
lake env python3 -B interop/catalogue.py audit tau
lake env python3 -B interop/catalogue.py audit maxwell
```

The family check rejects missing or duplicate packages, unresolved pins, different
sources, revisions, subdirectories or Lean versions, and cycles among sibling packages.
A checkout at a different revision from a sibling's lockfile generates a warning.
A manifest check alone cannot establish module compatibility or the absence of
declaration collisions. Use the combined build for this.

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
3. For a family result, record the defining module and theorem in [bridges.tsv](bridges.tsv),
   using the line of the declaration itself. Update [sources.json](combined/sources.json) at
   a reviewed revision. Build the combined consumer and run its audit. A changed source file
   requires a new permalink even when the Lean name is unchanged.
4. Run the audit. It compares every common package by source and revision, then uses
   [Lean's inventory](../scout/Inventory.lean) to check origin, theorem kind and transitive
   axioms. Missing results, an empty bridge or a forbidden axiom fail the run.
   Inspect explicit hypotheses separately. The allowance for axioms does not establish
   that a model has an instance or that its assumptions describe the intended physics.
5. For a library import, align the pins, add the module to the root, check the full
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
