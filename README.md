# physlib_Electromagnetism

Classical electromagnetism in Lean 4, built on the same
[Physlib revision](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3)
as the other `physlib_*` libraries.

**[Read the survey](scout/README.md)** or search the [481 declarations in Physlib and PhyslibAlpha](scout/physlib.tsv).
The [field guide](scout/physlib.md) explains the assumptions behind Maxwell's equations, gauge transformations,
waves and singular sources. It distinguishes results at the pin from newer upstream work.

## What this library proves

The first build checks a small example against Physlib's `Electromagnetism.FreeSpace`, which carries
positive ε₀ and μ₀ and defines c = 1/√(ε₀μ₀). With SI inputs the impedance is in ohms.

| Result | Lean declaration in `Vacuum/Impedance` |
| --- | --- |
| Define Z₀ = μ₀ c | `vacuumImpedance` |
| Z₀ is positive | `vacuumImpedance_pos` |
| Z₀² = μ₀/ε₀ | `vacuumImpedance_sq` |
| Z₀ = 1/(ε₀ c) | `vacuumImpedance_eq_one_div` |

These are scalar identities. Relating E and H in a travelling wave still requires a field argument.
The [generated reference](docs/README.md) gives every local statement and its hypotheses.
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
