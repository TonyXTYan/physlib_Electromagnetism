# physlib_Electromagnetism

Classical electromagnetism in Lean 4, built on the same
[Physlib revision](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3)
as the other `physlib_*` libraries.

**[Read the survey](scout/README.md)** or search the [481 declarations in Physlib and PhyslibAlpha](scout/physlib.tsv).
The [field guide](scout/physlib.md) explains the assumptions behind Maxwell's equations, gauge transformations,
waves and singular sources. It distinguishes results at the pin from newer upstream work.

## What this library proves

The [generated reference](docs/README.md) lists the hypotheses and conclusions of each
theorem. The examples below use right-handed Cartesian axes and SI units.
For phasors take the real part with exp(+iωt).

| Topic | Result and assumptions |
| --- | --- |
| [Reflection](docs/PhyslibElectromagnetism/Transmission/Reflection.md) | For finite passive Z and positive real line impedance z in ohms, the accepted fraction is 4z Re Z / \|Z + z\|². Positive resistance gives finite VSWR. A pure reactance reflects all power. |
| [Poynting balance](docs/PhyslibElectromagnetism/Fields/Poynting.md) | For real fields with differentiable spatial slices, time derivatives at the event, the two curl equations and constant scalar ε and μ, ∂ₜu + div(E × H) = −E · J. With J = σE and σ ≥ 0 this sum is nonpositive. Point sources and jumps are excluded. |
| [Dipole](docs/PhyslibElectromagnetism/Radiation/Dipole.md) | Given the far-field transverse projection for a unit electric dipole and a unit ray in homogeneous lossless space, the normalised power is sin²θ. Integration over solid angle gives a mean of 2/3 and peak directivity of 3/2. |
| [Discrete charge](docs/PhyslibElectromagnetism/Discrete/Gauss.md) | Three commuting additive differences give div curl = 0. Under the integrated Ampère update the Gauss residual is preserved exactly when the discrete continuity equation holds. Periodic Cartesian differences satisfy the condition. Check boundary stencils separately. |
| [Fresnel scattering](docs/PhyslibElectromagnetism/Optics/Fresnel.md) | For phase-matched propagating modes with positive real admittances and no sheet sources, tangential E and H continuity determines both outgoing amplitudes and conserves normal power. A 3/2 admittance ratio gives reflected tangential E of −1/5 for unit incidence. |
| [Lorentz motion](docs/PhyslibElectromagnetism/Motion/Lorentz.md) | For positive mass in uniform prescribed E along y and nonzero B along z, the nonrelativistic velocity combines x drift E/B with signed gyration. Nonzero qB/m gives a circular transverse orbit in the drifting frame. |
| [Bloch evolution](docs/PhyslibElectromagnetism/Resonance/Bloch.md) | A freely precessing packet with constant detuning and unit equilibrium along +z solves the rotating-frame equations. Nonnegative rates give contraction for forward times. An ideal x half-turn refocuses the transverse phase after equal delays, retaining T₂ decay. |

For example, a uniform E(t) = E₀ + t v, constant H and J = −ε v realise the
local curl equations. The energy balance is pointwise. It makes no assertion about
an integral across a material interface. A separate [EMKit](https://github.com/TonyXTYan/EMKit)
test suite checks particular discretisations and floating-point implementations.

### Vacuum impedance

The vacuum module uses Physlib's `Electromagnetism.FreeSpace`, which carries
positive ε₀ and μ₀ and defines c = 1/√(ε₀μ₀). With SI inputs the impedance is in ohms.

| Result | Lean declaration in `Vacuum/Impedance` |
| --- | --- |
| Define Z₀ = μ₀ c | `vacuumImpedance` |
| Z₀ is positive | `vacuumImpedance_pos` |
| Z₀² = μ₀/ε₀ | `vacuumImpedance_sq` |
| Z₀ = 1/(ε₀ c) | `vacuumImpedance_eq_one_div` |

These are scalar identities. Relating E and H in a travelling wave still requires a field argument.
The axiom check permits only `propext`, `Classical.choice` and `Quot.sound`.

## Build and use

Lean and Mathlib are both pinned to v4.36.0. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean
```

In another Lake project with the same toolchain, add the following dependency and run
`lake update PhyslibElectromagnetism`. For reproducible builds replace the branch with a commit.

```toml
[[require]]
name = "PhyslibElectromagnetism"
git = "https://github.com/TonyXTYan/physlib_Electromagnetism"
rev = "main"
```

```lean
import PhyslibElectromagnetism

#check @PhyslibElectromagnetism.vacuumImpedance_sq
```

The [build](.github/workflows/build.yml) checks the library, axioms and generated reference.
The [website workflow](.github/workflows/docs-site.yml) builds the HTML documentation and
deploys from `main` when GitHub Pages is enabled with GitHub Actions as its source.

## Related projects

[EMKit](https://github.com/TonyXTYan/EMKit) is the companion teaching and simulation project.
The [related libraries survey](scout/other-libraries.md) covers relativity, quantum optics,
quantum mechanics, cold atoms, statistical mechanics and independent formal work.

See [AGENTS.md](AGENTS.md) for development and [LICENSE](LICENSE) for Apache 2.0.
