# Electromagnetism in Lean

Surveyed 26 December 2026. **Start with Physlib's potentials and field equations.**
The shared revision already covers smooth fields, distributional point charges, the infinite wire,
plane waves and two forms of charge conservation. The first proposed extension,
an integral Gauss law in Physlib's own coordinates, now has a
[local proof](../docs/PhyslibElectromagnetism/Fields/BoxFlux.md) with explicit
boundary hypotheses. The tables below retain the original survey priorities.

| Question | Where to look |
| --- | --- |
| What can I import today? | [Physlib field guide](physlib.md) and the [compiled declaration index](physlib.tsv) |
| What has landed since the pin? | [Upstream changes and open pull requests](physlib.md#upstream-changes-and-work-in-progress) |
| What already exists elsewhere? | [Five sibling libraries, Mathlib, TauCeti and other formalisations](other-libraries.md) |
| Which external proofs have been tried here? | [Searchable catalogue, bridge proofs and interoperability checks](../interop/README.md) |
| What has this repository proved itself? | [Generated local reference](../docs/README.md) |
| Where do numerical comparisons belong? | [EMKit](https://github.com/TonyXTYan/EMKit) for simulations and checks of particular algorithms |

## Evidence at the shared pin

We built all 38 Lean files in the two electromagnetism directories at
[`9e41c325`](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3)
and queried the compiled environment with Lean 4.36.0.

| Directory | Files built | Theorems including lemmas | Other declarations | Total indexed |
| --- | ---: | ---: | ---: | ---: |
| Physlib | 36 | 370 | 89 | 459 |
| PhyslibAlpha | 2 | 19 | 3 | 22 |
| Total | 38 | 389 | 92 | 481 |

Every indexed entry uses only `propext`, `Classical.choice` and `Quot.sound`. The
[index](physlib.tsv) gives the full Lean name, kind, module, starting line and axiom dependencies.
It lists public declarations with source locations, including instances and some generated lemmas.
It skips private and internal names, constructors, projections and recursors. A count of these names
measures API size. For example, `CircularCoil.lean` compiles but contributes no rows.

Search for `gaussLaw`, `PointParticle` or `continuityEquation` first. To see every hypothesis, import
the module in the third column and ask Lean for the type, for example in a scratch file after the build below.

```lean
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
import PhyslibAlpha.Electromagnetism.BoxChargeConservation

#check @Electromagnetism.ThreeDimension.gaussLawElectric
#check @Space.integral_div_box
```

## Priorities suggested by the survey

These are proposals. The novelty assessment is relative to the linked revisions and reviewed proposals.
Independent projects use different representations and may already prove the underlying mathematics.

| Priority | Question and approach | First test or reason to wait |
| --- | --- | --- |
| 1 | Can we sum the six signed face fluxes of a smooth field in `Space 3`? Combine `Space.integral_div_box` in Alpha with the pointwise Gauss laws. Work at fixed time on an ordered box. | Check a constant field, then E(x) = a x. Opposing faces cancel in the first case. In the second the total is 3a times the volume by direct integration. A point charge inside needs a separate distributional argument. |
| 2 | Can we recover the vacuum wave impedance from a concrete solution? Specialise `harmonicWaveX` to a transverse component and compare E with H = B/μ₀ using the [checked scalar identities](../docs/PhyslibElectromagnetism/Vacuum/Impedance.md). | Test the positive first axis first. Reverse propagation by rotating the solution. Negating k alone in k(ct − x) leaves its travel direction unchanged. Use a signed field identity valid at nodes. An amplitude ratio needs a nonzero denominator. General travelling profiles can carry constant offsets. |
| 3 | Can a smooth single-frequency Maxwell field provide the free-space Helmholtz hypotheses used by quantum optics? Work component by component with a fixed phase convention. | Check an explicit plane wave. A concrete outgoing scattering model still needs radiation, interface, energy and uniqueness proofs. |
| Coordinate first | Poynting flux, on-axis loops, gyration, polarisation, Fresnel coefficients and screened potentials have active or merged upstream work. | Check the [status table](physlib.md#upstream-changes-and-work-in-progress) before starting. Keep the shared pin until a coordinated update. |

## Reproduce the inventory

From the project root, after fetching the Mathlib cache, run the following in Bash. The module list
comes from the tracked files of the pinned dependency. This larger build is optional for normal use.

```bash
mapfile -t mods < <(git -C .lake/packages/Physlib ls-files \
  'Physlib/Electromagnetism/*.lean' 'PhyslibAlpha/Electromagnetism/*.lean' |
  sed 's/\.lean$//; s,/,.,g')
lake build "${mods[@]}"
mkdir -p build
lake env lean --run scout/Inventory.lean "${mods[@]}" > build/physlib.tsv
diff -u scout/physlib.tsv build/physlib.tsv
```

The inventory covers these directories only. The guide also follows imports to supporting mathematics,
compares the public fork with upstream and checks related repositories and active proposals by source.
Only the pinned inventory and local library were built for this Lean survey. A source review cannot
establish compatibility or rule out work on other branches. Recheck upstream status before claiming a gap.
