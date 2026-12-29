# PhyslibElectromagnetism: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
282 theorems and 115 definitions (with structures and instances) in
55 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i impedance docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "vacuumImpedance" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`Discrete/`

- [Discrete Gauss constraint with sources](PhyslibElectromagnetism/Discrete/Gauss.md): `PhyslibElectromagnetism.Discrete.Gauss`, 2 theorems, 2 definitions

`Fields/`

- [Gauss flux through six coordinate faces](PhyslibElectromagnetism/Fields/BoxFlux.md): `PhyslibElectromagnetism.Fields.BoxFlux`, 11 theorems, 3 definitions
- [Local energy balance in a linear medium](PhyslibElectromagnetism/Fields/Poynting.md): `PhyslibElectromagnetism.Fields.Poynting`, 3 theorems, 1 definition

`Interop/`

- [The Coulomb potential from TauCeti's fundamental solution](PhyslibElectromagnetism/Interop/Coulomb.md): `PhyslibElectromagnetism.Interop.Coulomb`, 4 theorems, 1 definition
- [Charge balance for the corrected Maxwell equations](PhyslibElectromagnetism/Interop/MaxwellBox.md): `PhyslibElectromagnetism.Interop.MaxwellBox`, 2 theorems, 3 definitions

`Metamaterials/`

- [Spherical mixtures, passive rings and slab retrieval](PhyslibElectromagnetism/Metamaterials/Effective.md): `PhyslibElectromagnetism.Metamaterials.Effective`, 4 theorems, 0 definitions
- [Normal power in a Fourier expansion of a lossless grating](PhyslibElectromagnetism/Metamaterials/Grating.md): `PhyslibElectromagnetism.Metamaterials.Grating`, 3 theorems, 0 definitions
- [Frequency conversion in matched resonator chains](PhyslibElectromagnetism/Metamaterials/Modulation.md): `PhyslibElectromagnetism.Metamaterials.Modulation`, 4 theorems, 0 definitions
- [Time reversal and energy in a dielectric Bloch expansion](PhyslibElectromagnetism/Metamaterials/Photonic.md): `PhyslibElectromagnetism.Metamaterials.Photonic`, 3 theorems, 4 definitions
- [Work and passive bounds for tangential sheet transitions](PhyslibElectromagnetism/Metamaterials/Sheets.md): `PhyslibElectromagnetism.Metamaterials.Sheets`, 3 theorems, 3 definitions
- [Extraordinary refraction and zero-index transmission](PhyslibElectromagnetism/Metamaterials/Tensors.md): `PhyslibElectromagnetism.Metamaterials.Tensors`, 5 theorems, 1 definition
- [Local material, flux and phase laws for transformation optics](PhyslibElectromagnetism/Metamaterials/Transformation.md): `PhyslibElectromagnetism.Metamaterials.Transformation`, 8 theorems, 1 definition

`Models/`

- [Continuum balances for one-dimensional dispersive propagation](PhyslibElectromagnetism/Models/FDTD.md): `PhyslibElectromagnetism.Models.FDTD`, 3 theorems, 1 definition
- [Steady filament currents in vacuum](PhyslibElectromagnetism/Models/Magnetostatics.md): `PhyslibElectromagnetism.Models.Magnetostatics`, 3 theorems, 2 definitions
- [Passive electric oscillators](PhyslibElectromagnetism/Models/Materials.md): `PhyslibElectromagnetism.Models.Materials`, 5 theorems, 2 definitions
- [Bloch propagation and waveguide cutoff](PhyslibElectromagnetism/Models/Modes.md): `PhyslibElectromagnetism.Models.Modes`, 4 theorems, 0 definitions
- [Lossless characteristic matrices](PhyslibElectromagnetism/Models/Multilayer.md): `PhyslibElectromagnetism.Models.Multilayer`, 3 theorems, 4 definitions
- [Electromagnetic invariants under an arbitrary inertial boost](PhyslibElectromagnetism/Models/Relativity.md): `PhyslibElectromagnetism.Models.Relativity`, 3 theorems, 2 definitions

`Motion/`

- [Lorentz motion in uniform crossed fields](PhyslibElectromagnetism/Motion/Lorentz.md): `PhyslibElectromagnetism.Motion.Lorentz`, 6 theorems, 2 definitions

`Nonlinear/`

- [Quasistatic relay energetics](PhyslibElectromagnetism/Nonlinear/Hysteresis.md): `PhyslibElectromagnetism.Nonlinear.Hysteresis`, 7 theorems, 6 definitions
- [Self-phase, cross-phase and four-wave exchange](PhyslibElectromagnetism/Nonlinear/Kerr.md): `PhyslibElectromagnetism.Nonlinear.Kerr`, 4 theorems, 1 definition
- [A fundamental bright soliton](PhyslibElectromagnetism/Nonlinear/NLSE.md): `PhyslibElectromagnetism.Nonlinear.NLSE`, 3 theorems, 3 definitions
- [Instantaneous scalar Kerr and saturating dielectric response](PhyslibElectromagnetism/Nonlinear/NonlinearMaxwell.md): `PhyslibElectromagnetism.Nonlinear.NonlinearMaxwell`, 9 theorems, 4 definitions
- [Spectral photon balance with a delayed response](PhyslibElectromagnetism/Nonlinear/PhotonBalance.md): `PhyslibElectromagnetism.Nonlinear.PhotonBalance`, 2 theorems, 0 definitions
- [Homogeneous solutions and sidebands in a driven Kerr ring](PhyslibElectromagnetism/Nonlinear/Resonator.md): `PhyslibElectromagnetism.Nonlinear.Resonator`, 3 theorems, 3 definitions
- [Three-wave power exchange and singly resonant threshold](PhyslibElectromagnetism/Nonlinear/ThreeWave.md): `PhyslibElectromagnetism.Nonlinear.ThreeWave`, 5 theorems, 1 definition

`Optics/`

- [Coherence from incident field overlap](PhyslibElectromagnetism/Optics/Coherence.md): `PhyslibElectromagnetism.Optics.Coherence`, 5 theorems, 1 definition
- [Single-mode photon detection and emission](PhyslibElectromagnetism/Optics/Detection.md): `PhyslibElectromagnetism.Optics.Detection`, 19 theorems, 14 definitions
- [From a planar Maxwell field to a driven two-level atom](PhyslibElectromagnetism/Optics/DipoleDrive.md): `PhyslibElectromagnetism.Optics.DipoleDrive`, 2 theorems, 1 definition
- [Trajectory error for fast polarisation elimination](PhyslibElectromagnetism/Optics/Elimination.md): `PhyslibElectromagnetism.Optics.Elimination`, 8 theorems, 2 definitions
- [Passive two-mirror cavity](PhyslibElectromagnetism/Optics/Etalon.md): `PhyslibElectromagnetism.Optics.Etalon`, 9 theorems, 3 definitions
- [Two-sided Fresnel scattering in a fixed tangential basis](PhyslibElectromagnetism/Optics/Fresnel.md): `PhyslibElectromagnetism.Optics.Fresnel`, 5 theorems, 1 definition
- [A Gaussian solution of the paraxial wave equation](PhyslibElectromagnetism/Optics/Gaussian.md): `PhyslibElectromagnetism.Optics.Gaussian`, 6 theorems, 3 definitions
- [Two-path interference](PhyslibElectromagnetism/Optics/Interference.md): `PhyslibElectromagnetism.Optics.Interference`, 7 theorems, 1 definition
- [Class-B laser dynamics with spatial saturation](PhyslibElectromagnetism/Optics/Laser.md): `PhyslibElectromagnetism.Optics.Laser`, 7 theorems, 0 definitions
- [From three-dimensional Maxwell fields to a slab](PhyslibElectromagnetism/Optics/Maxwell3D.md): `PhyslibElectromagnetism.Optics.Maxwell3D`, 11 theorems, 9 definitions
- [Airy reflection from a differential Maxwell boundary problem](PhyslibElectromagnetism/Optics/MaxwellSlab.md): `PhyslibElectromagnetism.Optics.MaxwellSlab`, 8 theorems, 3 definitions
- [From a two-level dissipative generator to the class-B equations](PhyslibElectromagnetism/Optics/Medium.md): `PhyslibElectromagnetism.Optics.Medium`, 7 theorems, 3 definitions
- [Resonant dipole coupling and repeated interactions](PhyslibElectromagnetism/Optics/Microscopic.md): `PhyslibElectromagnetism.Optics.Microscopic`, 13 theorems, 9 definitions
- [Forward angular spectra and the paraxial approximation](PhyslibElectromagnetism/Optics/Paraxial.md): `PhyslibElectromagnetism.Optics.Paraxial`, 5 theorems, 1 definition
- [A family of oblique plane waves](PhyslibElectromagnetism/Optics/PlaneWave.md): `PhyslibElectromagnetism.Optics.PlaneWave`, 2 theorems, 0 definitions

`Radiation/`

- [Directivity of a short electric dipole](PhyslibElectromagnetism/Radiation/Dipole.md): `PhyslibElectromagnetism.Radiation.Dipole`, 5 theorems, 3 definitions

`Resonance/`

- [Free Bloch evolution and a spin echo](PhyslibElectromagnetism/Resonance/Bloch.md): `PhyslibElectromagnetism.Resonance.Bloch`, 5 theorems, 3 definitions

`Transmission/`

- [Power at a passive one-port](PhyslibElectromagnetism/Transmission/Reflection.md): `PhyslibElectromagnetism.Transmission.Reflection`, 6 theorems, 1 definition

`Vacuum/`

- [Impedance of free space](PhyslibElectromagnetism/Vacuum/Impedance.md): `PhyslibElectromagnetism.Vacuum.Impedance`, 3 theorems, 1 definition

`Volume/`

- [Sensitivity of a finite electromagnetic evolution](PhyslibElectromagnetism/Volume/Adjoint.md): `PhyslibElectromagnetism.Volume.Adjoint`, 3 theorems, 0 definitions
- [Edge voltages, face fluxes and dielectric averages](PhyslibElectromagnetism/Volume/Geometry.md): `PhyslibElectromagnetism.Volume.Geometry`, 3 theorems, 0 definitions
- [Transverse radiation from equivalent surface currents](PhyslibElectromagnetism/Volume/NearFar.md): `PhyslibElectromagnetism.Volume.NearFar`, 3 theorems, 1 definition
- [Travelling-wave ports and coherent passivity](PhyslibElectromagnetism/Volume/Ports.md): `PhyslibElectromagnetism.Volume.Ports`, 3 theorems, 0 definitions
- [Geometric references for periodic resonator cells](PhyslibElectromagnetism/Volume/UnitCells.md): `PhyslibElectromagnetism.Volume.UnitCells`, 3 theorems, 0 definitions
- [Work and stability for an adjoint pair of staggered curl updates](PhyslibElectromagnetism/Volume/Yee.md): `PhyslibElectromagnetism.Volume.Yee`, 7 theorems, 1 definition

`Waves/`

- [Symmetry and flux at a planar reflector](PhyslibElectromagnetism/Waves/Metasurface.md): `PhyslibElectromagnetism.Waves.Metasurface`, 4 theorems, 1 definition
- [Second-harmonic exchange and pump depletion](PhyslibElectromagnetism/Waves/Poling.md): `PhyslibElectromagnetism.Waves.Poling`, 4 theorems, 2 definitions
- [A matched negative-index slab](PhyslibElectromagnetism/Waves/Slab.md): `PhyslibElectromagnetism.Waves.Slab`, 3 theorems, 0 definitions
- [Finite spectra and wave propagation](PhyslibElectromagnetism/Waves/Spectrum.md): `PhyslibElectromagnetism.Waves.Spectrum`, 4 theorems, 1 definition
