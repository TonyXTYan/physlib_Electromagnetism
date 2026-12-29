# PhyslibElectromagnetism: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
968 theorems and 571 definitions (with structures and instances) in
160 files.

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

`Curved/`

- [Stationarity of the covariant Maxwell action](PhyslibElectromagnetism/Curved/Action.md): `PhyslibElectromagnetism.Curved.Action`, 2 theorems, 3 definitions
- [Compact connection variations](PhyslibElectromagnetism/Curved/ActionRegularity.md): `PhyslibElectromagnetism.Curved.ActionRegularity`, 6 theorems, 2 definitions
- [Adiabatic evolution of a gamma-law ideal magnetofluid](PhyslibElectromagnetism/Curved/Adiabatic.md): `PhyslibElectromagnetism.Curved.Adiabatic`, 4 theorems, 2 definitions
- [Coordinate and gauge primitives on the overlap](PhyslibElectromagnetism/Curved/AdvancedCoordinates.md): `PhyslibElectromagnetism.Curved.AdvancedCoordinates`, 8 theorems, 4 definitions
- [Axisymmetric magnetic multipoles](PhyslibElectromagnetism/Curved/Angular.md): `PhyslibElectromagnetism.Curved.Angular`, 10 theorems, 7 definitions
- [Associated Legendre functions and real azimuthal harmonics](PhyslibElectromagnetism/Curved/Associated.md): `PhyslibElectromagnetism.Curved.Associated`, 7 theorems, 6 definitions
- [Analytic transition and determinant on the hemisphere disks](PhyslibElectromagnetism/Curved/AxisDeterminant.md): `PhyslibElectromagnetism.Curved.AxisDeterminant`, 6 theorems, 2 definitions
- [Pullback of the disk metric and gauge](PhyslibElectromagnetism/Curved/AxisOverlap.md): `PhyslibElectromagnetism.Curved.AxisOverlap`, 3 theorems, 0 definitions
- [Hemisphere transitions for the bifurcation chart](PhyslibElectromagnetism/Curved/AxisTransition.md): `PhyslibElectromagnetism.Curved.AxisTransition`, 9 theorems, 3 definitions
- [Stress, energy and momentum balance](PhyslibElectromagnetism/Curved/Balance.md): `PhyslibElectromagnetism.Curved.Balance`, 5 theorems, 2 definitions
- [Maxwell fields in a coordinate chart](PhyslibElectromagnetism/Curved/Basic.md): `PhyslibElectromagnetism.Curved.Basic`, 2 theorems, 11 definitions
- [Axisymmetric Bianchi I with an ideal magnetofluid](PhyslibElectromagnetism/Curved/Bianchi.md): `PhyslibElectromagnetism.Curved.Bianchi`, 11 theorems, 11 definitions
- [Expansion and continuation bounds](PhyslibElectromagnetism/Curved/BianchiBounds.md): `PhyslibElectromagnetism.Curved.BianchiBounds`, 6 theorems, 1 definition
- [Bianchi I metric and its Levi-Civita connection](PhyslibElectromagnetism/Curved/BianchiChart.md): `PhyslibElectromagnetism.Curved.BianchiChart`, 7 theorems, 9 definitions
- [Global continuation of expanding homogeneous solutions](PhyslibElectromagnetism/Curved/BianchiContinuation.md): `PhyslibElectromagnetism.Curved.BianchiContinuation`, 1 theorem, 0 definitions
- [Einstein equations for a magnetised Bianchi I universe](PhyslibElectromagnetism/Curved/BianchiCurvature.md): `PhyslibElectromagnetism.Curved.BianchiCurvature`, 7 theorems, 6 definitions
- [Focusing and dilution](PhyslibElectromagnetism/Curved/BianchiDecay.md): `PhyslibElectromagnetism.Curved.BianchiDecay`, 7 theorems, 0 definitions
- [Well-posedness in the homogeneous sector](PhyslibElectromagnetism/Curved/BianchiFlow.md): `PhyslibElectromagnetism.Curved.BianchiFlow`, 7 theorems, 1 definition
- [Global future flow and continuous dependence](PhyslibElectromagnetism/Curved/BianchiFuture.md): `PhyslibElectromagnetism.Curved.BianchiFuture`, 7 theorems, 2 definitions
- [Future isotropisation](PhyslibElectromagnetism/Curved/BianchiIsotropy.md): `PhyslibElectromagnetism.Curved.BianchiIsotropy`, 11 theorems, 1 definition
- [From covariant fluid dynamics to proper-time balance](PhyslibElectromagnetism/Curved/BianchiMatter.md): `PhyslibElectromagnetism.Curved.BianchiMatter`, 11 theorems, 2 definitions
- [Maxwell evolution and compact stationarity on the Bianchi I chart](PhyslibElectromagnetism/Curved/BianchiMaxwell.md): `PhyslibElectromagnetism.Curved.BianchiMaxwell`, 7 theorems, 2 definitions
- [The nonlinear Einstein–Maxwell–fluid initial-value problem](PhyslibElectromagnetism/Curved/BianchiSolution.md): `PhyslibElectromagnetism.Curved.BianchiSolution`, 4 theorems, 2 definitions
- [A bifurcation chart at either simple Kerr–Newman horizon](PhyslibElectromagnetism/Curved/Bifurcation.md): `PhyslibElectromagnetism.Curved.Bifurcation`, 4 theorems, 8 definitions
- [Asymptotic data for every Schwarzschild electromagnetic solution](PhyslibElectromagnetism/Curved/BoundaryData.md): `PhyslibElectromagnetism.Curved.BoundaryData`, 15 theorems, 7 definitions
- [Unitary Maxwell scattering on the sum of angular channels](PhyslibElectromagnetism/Curved/ChannelSpace.md): `PhyslibElectromagnetism.Curved.ChannelSpace`, 6 theorems, 11 definitions
- [A charged test particle from the minimally coupled Lagrangian](PhyslibElectromagnetism/Curved/Charged.md): `PhyslibElectromagnetism.Curved.Charged`, 9 theorems, 11 definitions
- [First derivatives in the cosine chart](PhyslibElectromagnetism/Curved/ChartJet.md): `PhyslibElectromagnetism.Curved.ChartJet`, 24 theorems, 16 definitions
- [Differentiating an action on a compact test region](PhyslibElectromagnetism/Curved/CompactVariation.md): `PhyslibElectromagnetism.Curved.CompactVariation`, 12 theorems, 1 definition
- [Kerr–Newman connection in the cosine chart](PhyslibElectromagnetism/Curved/Connection.md): `PhyslibElectromagnetism.Curved.Connection`, 7 theorems, 2 definitions
- [Palatini variation at an arbitrary affine connection](PhyslibElectromagnetism/Curved/ConnectionAction.md): `PhyslibElectromagnetism.Curved.ConnectionAction`, 7 theorems, 5 definitions
- [The Copson electrostatic kernel in Schwarzschild spacetime](PhyslibElectromagnetism/Curved/Copson.md): `PhyslibElectromagnetism.Curved.Copson`, 12 theorems, 7 definitions
- [The Gauss charges of the Copson field](PhyslibElectromagnetism/Curved/CopsonCharge.md): `PhyslibElectromagnetism.Curved.CopsonCharge`, 7 theorems, 1 definition
- [The off-centre static Maxwell solution](PhyslibElectromagnetism/Curved/CopsonMaxwell.md): `PhyslibElectromagnetism.Curved.CopsonMaxwell`, 5 theorems, 2 definitions
- [Einstein–Maxwell stationarity for compact tests](PhyslibElectromagnetism/Curved/CoupledAction.md): `PhyslibElectromagnetism.Curved.CoupledAction`, 4 theorems, 3 definitions
- [Local exchange of energy and momentum on a curved chart](PhyslibElectromagnetism/Curved/Coupling.md): `PhyslibElectromagnetism.Curved.Coupling`, 3 theorems, 4 definitions
- [Pullbacks to the bifurcation chart](PhyslibElectromagnetism/Curved/Crossing.md): `PhyslibElectromagnetism.Curved.Crossing`, 3 theorems, 1 definition
- [Hodge dual and the sourced Maxwell equation](PhyslibElectromagnetism/Curved/Dual.md): `PhyslibElectromagnetism.Curved.Dual`, 2 theorems, 3 definitions
- [First variation of Einstein–Hilbert gravity with a Maxwell field](PhyslibElectromagnetism/Curved/EinsteinHilbert.md): `PhyslibElectromagnetism.Curved.EinsteinHilbert`, 3 theorems, 7 definitions
- [Reissner–Nordström solves Einstein–Maxwell](PhyslibElectromagnetism/Curved/EinsteinMaxwell.md): `PhyslibElectromagnetism.Curved.EinsteinMaxwell`, 5 theorems, 1 definition
- [Uniqueness of the Schwarzschild electrostatic potential](PhyslibElectromagnetism/Curved/ElectrostaticUniqueness.md): `PhyslibElectromagnetism.Curved.ElectrostaticUniqueness`, 5 theorems, 3 definitions
- [Continuation and escape in the charged spherical tower](PhyslibElectromagnetism/Curved/Escape.md): `PhyslibElectromagnetism.Curved.Escape`, 10 theorems, 5 definitions
- [Maxwell evolution on spatial slices](PhyslibElectromagnetism/Curved/Evolution.md): `PhyslibElectromagnetism.Curved.Evolution`, 13 theorems, 11 definitions
- [Topology of the horizon extension](PhyslibElectromagnetism/Curved/ExtensionAtlas.md): `PhyslibElectromagnetism.Curved.ExtensionAtlas`, 6 theorems, 3 definitions
- [Paths through the rotating extension](PhyslibElectromagnetism/Curved/ExtensionPaths.md): `PhyslibElectromagnetism.Curved.ExtensionPaths`, 4 theorems, 1 definition
- [Finite part of a retarded world-tube flux](PhyslibElectromagnetism/Curved/FinitePart.md): `PhyslibElectromagnetism.Curved.FinitePart`, 7 theorems, 2 definitions
- [Ideal magnetofluid stress and energy exchange](PhyslibElectromagnetism/Curved/Fluid.md): `PhyslibElectromagnetism.Curved.Fluid`, 3 theorems, 5 definitions
- [Geometric optics from the vacuum Maxwell residual](PhyslibElectromagnetism/Curved/GeometricOptics.md): `PhyslibElectromagnetism.Curved.GeometricOptics`, 10 theorems, 21 definitions
- [Real harmonic electromagnetic fields on the Schwarzschild exterior](PhyslibElectromagnetism/Curved/HarmonicWave.md): `PhyslibElectromagnetism.Curved.HarmonicWave`, 2 theorems, 1 definition
- [Metric variation of the field action](PhyslibElectromagnetism/Curved/Hilbert.md): `PhyslibElectromagnetism.Curved.Hilbert`, 1 theorem, 3 definitions
- [Electric and magnetic sectors on a static spherical metric](PhyslibElectromagnetism/Curved/HodgeSphere.md): `PhyslibElectromagnetism.Curved.HodgeSphere`, 6 theorems, 2 definitions
- [Kerr–Newman electrovacuum across the horizons](PhyslibElectromagnetism/Curved/Horizon.md): `PhyslibElectromagnetism.Curved.Horizon`, 10 theorems, 0 definitions
- [Kerr–Newman horizon geometry and the first law](PhyslibElectromagnetism/Curved/HorizonGeometry.md): `PhyslibElectromagnetism.Curved.HorizonGeometry`, 6 theorems, 2 definitions
- [Transition between neighbouring Kerr–Newman regions](PhyslibElectromagnetism/Curved/HorizonStrip.md): `PhyslibElectromagnetism.Curved.HorizonStrip`, 15 theorems, 7 definitions
- [Infinite Schwarzschild Maxwell packets](PhyslibElectromagnetism/Curved/InfiniteWaves.md): `PhyslibElectromagnetism.Curved.InfiniteWaves`, 2 theorems, 2 definitions
- [A chart through the Kerr–Newman horizons](PhyslibElectromagnetism/Curved/Ingoing.md): `PhyslibElectromagnetism.Curved.Ingoing`, 9 theorems, 6 definitions
- [Ricci and Einstein tensors through the Kerr–Newman horizons](PhyslibElectromagnetism/Curved/IngoingConnection.md): `PhyslibElectromagnetism.Curved.IngoingConnection`, 3 theorems, 0 definitions
- [Kerr–Newman connection in the advanced chart](PhyslibElectromagnetism/Curved/IngoingGamma.md): `PhyslibElectromagnetism.Curved.IngoingGamma`, 3 theorems, 2 definitions
- [Electromagnetic source in advanced coordinates](PhyslibElectromagnetism/Curved/IngoingStress.md): `PhyslibElectromagnetism.Curved.IngoingStress`, 3 theorems, 0 definitions
- [Regular Schwarzschild scattering equations on a compact interval](PhyslibElectromagnetism/Curved/Interaction.md): `PhyslibElectromagnetism.Curved.Interaction`, 3 theorems, 9 definitions
- [Kerr–Newman solves Einstein–Maxwell](PhyslibElectromagnetism/Curved/KerrNewman.md): `PhyslibElectromagnetism.Curved.KerrNewman`, 10 theorems, 0 definitions
- [Fixing the regular field of a static charge](PhyslibElectromagnetism/Curved/LinetUniqueness.md): `PhyslibElectromagnetism.Curved.LinetUniqueness`, 4 theorems, 0 definitions
- [Perpendicular relativistic magnetofluid shocks](PhyslibElectromagnetism/Curved/MagneticShock.md): `PhyslibElectromagnetism.Curved.MagneticShock`, 8 theorems, 14 definitions
- [Energy and Euler equations for an ideal magnetofluid on a curved chart](PhyslibElectromagnetism/Curved/Magnetofluid.md): `PhyslibElectromagnetism.Curved.Magnetofluid`, 8 theorems, 7 definitions
- [Metric formulation of the coupled variation](PhyslibElectromagnetism/Curved/MetricAction.md): `PhyslibElectromagnetism.Curved.MetricAction`, 2 theorems, 0 definitions
- [Variation and compatibility of the metric density](PhyslibElectromagnetism/Curved/MetricDensity.md): `PhyslibElectromagnetism.Curved.MetricDensity`, 13 theorems, 3 definitions
- [Varying the Levi-Civita connection along a metric family](PhyslibElectromagnetism/Curved/MetricFamily.md): `PhyslibElectromagnetism.Curved.MetricFamily`, 4 theorems, 2 definitions
- [Coordinate work of the metric from variation](PhyslibElectromagnetism/Curved/MetricWork.md): `PhyslibElectromagnetism.Curved.MetricWork`, 5 theorems, 2 definitions
- [Axial electromagnetic waves of every positive degree](PhyslibElectromagnetism/Curved/Multipole.md): `PhyslibElectromagnetism.Curved.Multipole`, 10 theorems, 4 definitions
- [Weighted staggered evolution on static diagonal metrics](PhyslibElectromagnetism/Curved/Numerics.md): `PhyslibElectromagnetism.Curved.Numerics`, 14 theorems, 12 definitions
- [Charged test particles in Kerr–Newman](PhyslibElectromagnetism/Curved/Orbits.md): `PhyslibElectromagnetism.Curved.Orbits`, 5 theorems, 6 definitions
- [Overlap and null generators of the advanced Kerr–Newman chart](PhyslibElectromagnetism/Curved/Overlap.md): `PhyslibElectromagnetism.Curved.Overlap`, 7 theorems, 4 definitions
- [Approximation in radial power](PhyslibElectromagnetism/Curved/PacketDensity.md): `PhyslibElectromagnetism.Curved.PacketDensity`, 3 theorems, 0 definitions
- [Ricci variation at the Levi-Civita connection](PhyslibElectromagnetism/Curved/Palatini.md): `PhyslibElectromagnetism.Curved.Palatini`, 4 theorems, 4 definitions
- [Force-free fields and ideal induction](PhyslibElectromagnetism/Curved/Plasma.md): `PhyslibElectromagnetism.Curved.Plasma`, 9 theorems, 6 definitions
- [Two-sided scattering of both Maxwell parities for any azimuthal order](PhyslibElectromagnetism/Curved/PolarisedScattering.md): `PhyslibElectromagnetism.Curved.PolarisedScattering`, 5 theorems, 3 definitions
- [Global continuation of the ingoing principal congruence](PhyslibElectromagnetism/Curved/Principal.md): `PhyslibElectromagnetism.Curved.Principal`, 7 theorems, 3 definitions
- [Passing from the azimuth cover to the angular sphere](PhyslibElectromagnetism/Curved/Projection.md): `PhyslibElectromagnetism.Curved.Projection`, 5 theorems, 3 definitions
- [Algebraic kernel of the Palatini connection variation](PhyslibElectromagnetism/Curved/Projective.md): `PhyslibElectromagnetism.Curved.Projective`, 5 theorems, 4 definitions
- [The projective freedom of Einstein–Maxwell gravity](PhyslibElectromagnetism/Curved/ProjectiveAction.md): `PhyslibElectromagnetism.Curved.ProjectiveAction`, 13 theorems, 5 definitions
- [A Coulomb field on a curved spherical chart](PhyslibElectromagnetism/Curved/Radial.md): `PhyslibElectromagnetism.Curved.Radial`, 6 theorems, 3 definitions
- [Global propagation across a compact radial interval](PhyslibElectromagnetism/Curved/RadialFlow.md): `PhyslibElectromagnetism.Curved.RadialFlow`, 1 theorem, 0 definitions
- [Radiation and the local Lorentz–Abraham–Dirac balance](PhyslibElectromagnetism/Curved/RadiationReaction.md): `PhyslibElectromagnetism.Curved.RadiationReaction`, 14 theorems, 11 definitions
- [Recovering electromagnetic modes from compact trajectories](PhyslibElectromagnetism/Curved/Reconstruction.md): `PhyslibElectromagnetism.Curved.Reconstruction`, 10 theorems, 3 definitions
- [Regular rotation axes of a Kerr–Newman bifurcation chart](PhyslibElectromagnetism/Curved/RegularAxis.md): `PhyslibElectromagnetism.Curved.RegularAxis`, 4 theorems, 9 definitions
- [Retarded point-charge field from the Liénard–Wiechert potential](PhyslibElectromagnetism/Curved/Retarded.md): `PhyslibElectromagnetism.Curved.Retarded`, 8 theorems, 5 definitions
- [Curvature obstruction at the charged ring](PhyslibElectromagnetism/Curved/RingSingularity.md): `PhyslibElectromagnetism.Curved.RingSingularity`, 9 theorems, 3 definitions
- [Source-free Maxwell equations on a rotating charged background](PhyslibElectromagnetism/Curved/Rotating.md): `PhyslibElectromagnetism.Curved.Rotating`, 6 theorems, 13 definitions
- [Kerr–Newman electromagnetic stress in the cosine chart](PhyslibElectromagnetism/Curved/RotatingStress.md): `PhyslibElectromagnetism.Curved.RotatingStress`, 10 theorems, 3 definitions
- [Rectilinear motion under the finite retarded recoil](PhyslibElectromagnetism/Curved/Runaway.md): `PhyslibElectromagnetism.Curved.Runaway`, 11 theorems, 10 definitions
- [Rescaling scattering states](PhyslibElectromagnetism/Curved/ScaledWaves.md): `PhyslibElectromagnetism.Curved.ScaledWaves`, 2 theorems, 1 definition
- [Electromagnetic dipole waves on a static spherical chart](PhyslibElectromagnetism/Curved/Scattering.md): `PhyslibElectromagnetism.Curved.Scattering`, 10 theorems, 9 definitions
- [Two-sided Schwarzschild electromagnetic scattering matrix](PhyslibElectromagnetism/Curved/ScatteringMatrix.md): `PhyslibElectromagnetism.Curved.ScatteringMatrix`, 8 theorems, 11 definitions
- [Scattering states and uniqueness for two incident electromagnetic waves](PhyslibElectromagnetism/Curved/ScatteringState.md): `PhyslibElectromagnetism.Curved.ScatteringState`, 10 theorems, 2 definitions
- [Schwarzschild scattering as a Maxwell boundary-value problem](PhyslibElectromagnetism/Curved/SchwarzschildWaves.md): `PhyslibElectromagnetism.Curved.SchwarzschildWaves`, 7 theorems, 0 definitions
- [Local and history terms of electromagnetic reaction](PhyslibElectromagnetism/Curved/SelfForce.md): `PhyslibElectromagnetism.Curved.SelfForce`, 5 theorems, 6 definitions
- [Weak balance at a planar discontinuity](PhyslibElectromagnetism/Curved/Shock.md): `PhyslibElectromagnetism.Curved.Shock`, 3 theorems, 6 definitions
- [A family of compressive magnetised shocks](PhyslibElectromagnetism/Curved/ShockFamily.md): `PhyslibElectromagnetism.Curved.ShockFamily`, 6 theorems, 3 definitions
- [Two signed copies of advanced Kerr–Newman](PhyslibElectromagnetism/Curved/SignedCharts.md): `PhyslibElectromagnetism.Curved.SignedCharts`, 14 theorems, 4 definitions
- [The Smith–Will electrostatic self-force](PhyslibElectromagnetism/Curved/SmithWill.md): `PhyslibElectromagnetism.Curved.SmithWill`, 7 theorems, 3 definitions
- [The variational source of Reissner–Nordström curvature](PhyslibElectromagnetism/Curved/Source.md): `PhyslibElectromagnetism.Curved.Source`, 2 theorems, 0 definitions
- [Reconstructing a Maxwell field from Schwarzschild scattering states](PhyslibElectromagnetism/Curved/SpectralField.md): `PhyslibElectromagnetism.Curved.SpectralField`, 5 theorems, 1 definition
- [Spherical horizon coordinates](PhyslibElectromagnetism/Curved/Spherical.md): `PhyslibElectromagnetism.Curved.Spherical`, 11 theorems, 5 definitions
- [Four-dimensional charts on the physical extension](PhyslibElectromagnetism/Curved/SphericalAtlas.md): `PhyslibElectromagnetism.Curved.SphericalAtlas`, 5 theorems, 4 definitions
- [Magnetic vector spherical harmonics as Maxwell potentials](PhyslibElectromagnetism/Curved/SphericalField.md): `PhyslibElectromagnetism.Curved.SphericalField`, 5 theorems, 4 definitions
- [Connectivity with the axes included](PhyslibElectromagnetism/Curved/SphericalPaths.md): `PhyslibElectromagnetism.Curved.SphericalPaths`, 3 theorems, 2 definitions
- [Kerr–Newman tower with physical angular spheres](PhyslibElectromagnetism/Curved/SphericalTower.md): `PhyslibElectromagnetism.Curved.SphericalTower`, 11 theorems, 8 definitions
- [Static vacuum history and electrostatic point splitting](PhyslibElectromagnetism/Curved/StaticHistory.md): `PhyslibElectromagnetism.Curved.StaticHistory`, 1 theorem, 0 definitions
- [Static Schwarzschild self-force and the required history contribution](PhyslibElectromagnetism/Curved/StaticTail.md): `PhyslibElectromagnetism.Curved.StaticTail`, 9 theorems, 5 definitions
- [Superposition of polarised spherical waves](PhyslibElectromagnetism/Curved/Superposition.md): `PhyslibElectromagnetism.Curved.Superposition`, 5 theorems, 1 definition
- [The interior history term as a Maxwell field](PhyslibElectromagnetism/Curved/TailField.md): `PhyslibElectromagnetism.Curved.TailField`, 5 theorems, 5 definitions
- [The alternating Kerr–Newman extension](PhyslibElectromagnetism/Curved/Tower.md): `PhyslibElectromagnetism.Curved.Tower`, 8 theorems, 6 definitions
- [Exterior calculus and the first variation of Maxwell's Lagrangian](PhyslibElectromagnetism/Curved/Variation.md): `PhyslibElectromagnetism.Curved.Variation`, 3 theorems, 2 definitions
- [Maxwell separation at every azimuthal order](PhyslibElectromagnetism/Curved/VectorHarmonic.md): `PhyslibElectromagnetism.Curved.VectorHarmonic`, 2 theorems, 1 definition
- [Scattering powers from interior Maxwell data](PhyslibElectromagnetism/Curved/WaveLimits.md): `PhyslibElectromagnetism.Curved.WaveLimits`, 6 theorems, 2 definitions
- [Normal convergence of Maxwell field expansions](PhyslibElectromagnetism/Curved/WaveSeries.md): `PhyslibElectromagnetism.Curved.WaveSeries`, 2 theorems, 4 definitions
- [Convergent infinite superpositions on an open chart](PhyslibElectromagnetism/Curved/WeightedSeries.md): `PhyslibElectromagnetism.Curved.WeightedSeries`, 2 theorems, 2 definitions
- [Gluing along an open strip](PhyslibElectromagnetism/Curved/Weld.md): `PhyslibElectromagnetism.Curved.Weld`, 9 theorems, 5 definitions
- [Maxwell stress on a tube of fixed retarded distance](PhyslibElectromagnetism/Curved/WorldTube.md): `PhyslibElectromagnetism.Curved.WorldTube`, 12 theorems, 8 definitions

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

- [Two-sided Fresnel scattering in a fixed tangential basis](PhyslibElectromagnetism/Optics/Fresnel.md): `PhyslibElectromagnetism.Optics.Fresnel`, 5 theorems, 1 definition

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
