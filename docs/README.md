# PhyslibElectromagnetism: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
1473 theorems and 889 definitions (with structures and instances) in
260 files.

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
- [Finite affine endpoints](PhyslibElectromagnetism/Curved/AffineEnd.md): `PhyslibElectromagnetism.Curved.AffineEnd`, 4 theorems, 0 definitions
- [Simultaneous angular and frequency scattering](PhyslibElectromagnetism/Curved/AllChannels.md): `PhyslibElectromagnetism.Curved.AllChannels`, 1 theorem, 6 definitions
- [Axisymmetric magnetic multipoles](PhyslibElectromagnetism/Curved/Angular.md): `PhyslibElectromagnetism.Curved.Angular`, 10 theorems, 7 definitions
- [Angular singular subtraction on the Schwarzschild source sphere](PhyslibElectromagnetism/Curved/AngularSubtraction.md): `PhyslibElectromagnetism.Curved.AngularSubtraction`, 5 theorems, 4 definitions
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
- [Local canonical equations and horizon coordinates](PhyslibElectromagnetism/Curved/Canonical.md): `PhyslibElectromagnetism.Curved.Canonical`, 4 theorems, 4 definitions
- [Closure of the dual Maxwell field in the polar disk](PhyslibElectromagnetism/Curved/CapClosed.md): `PhyslibElectromagnetism.Curved.CapClosed`, 1 theorem, 0 definitions
- [Maxwell flux at the rotation axis](PhyslibElectromagnetism/Curved/CapDensity.md): `PhyslibElectromagnetism.Curved.CapDensity`, 2 theorems, 2 definitions
- [Lowering the dual density on both polar caps](PhyslibElectromagnetism/Curved/CapHodge.md): `PhyslibElectromagnetism.Curved.CapHodge`, 1 theorem, 0 definitions
- [Vacuum Maxwell equations on the whole bifurcation sphere](PhyslibElectromagnetism/Curved/CapMaxwell.md): `PhyslibElectromagnetism.Curved.CapMaxwell`, 2 theorems, 0 definitions
- [Curl of the regular electric potential on the polar disks](PhyslibElectromagnetism/Curved/CapPotential.md): `PhyslibElectromagnetism.Curved.CapPotential`, 1 theorem, 0 definitions
- [Polar components of the two Maxwell profiles](PhyslibElectromagnetism/Curved/CapProfiles.md): `PhyslibElectromagnetism.Curved.CapProfiles`, 0 theorems, 6 definitions
- [Unitary Maxwell scattering on the sum of angular channels](PhyslibElectromagnetism/Curved/ChannelSpace.md): `PhyslibElectromagnetism.Curved.ChannelSpace`, 6 theorems, 11 definitions
- [A charged test particle from the minimally coupled Lagrangian](PhyslibElectromagnetism/Curved/Charged.md): `PhyslibElectromagnetism.Curved.Charged`, 9 theorems, 11 definitions
- [First derivatives in the cosine chart](PhyslibElectromagnetism/Curved/ChartJet.md): `PhyslibElectromagnetism.Curved.ChartJet`, 24 theorems, 16 definitions
- [Convergence of Legendre reconstruction at the pole](PhyslibElectromagnetism/Curved/ChordLimit.md): `PhyslibElectromagnetism.Curved.ChordLimit`, 1 theorem, 0 definitions
- [The angular modes of a chordal pole](PhyslibElectromagnetism/Curved/ChordModes.md): `PhyslibElectromagnetism.Curved.ChordModes`, 7 theorems, 3 definitions
- [Differentiating an action on a compact test region](PhyslibElectromagnetism/Curved/CompactVariation.md): `PhyslibElectromagnetism.Curved.CompactVariation`, 12 theorems, 1 definition
- [Kerr–Newman connection in the cosine chart](PhyslibElectromagnetism/Curved/Connection.md): `PhyslibElectromagnetism.Curved.Connection`, 7 theorems, 2 definitions
- [Palatini variation at an arbitrary affine connection](PhyslibElectromagnetism/Curved/ConnectionAction.md): `PhyslibElectromagnetism.Curved.ConnectionAction`, 7 theorems, 5 definitions
- [The Copson electrostatic kernel in Schwarzschild spacetime](PhyslibElectromagnetism/Curved/Copson.md): `PhyslibElectromagnetism.Curved.Copson`, 12 theorems, 7 definitions
- [The Gauss charges of the Copson field](PhyslibElectromagnetism/Curved/CopsonCharge.md): `PhyslibElectromagnetism.Curved.CopsonCharge`, 7 theorems, 1 definition
- [The off-centre static Maxwell solution](PhyslibElectromagnetism/Curved/CopsonMaxwell.md): `PhyslibElectromagnetism.Curved.CopsonMaxwell`, 5 theorems, 2 definitions
- [A convergent angular mode sum for the static self-force](PhyslibElectromagnetism/Curved/CopsonModes.md): `PhyslibElectromagnetism.Curved.CopsonModes`, 4 theorems, 1 definition
- [Einstein–Maxwell stationarity for compact tests](PhyslibElectromagnetism/Curved/CoupledAction.md): `PhyslibElectromagnetism.Curved.CoupledAction`, 4 theorems, 3 definitions
- [Local exchange of energy and momentum on a curved chart](PhyslibElectromagnetism/Curved/Coupling.md): `PhyslibElectromagnetism.Curved.Coupling`, 3 theorems, 4 definitions
- [Pullbacks to the bifurcation chart](PhyslibElectromagnetism/Curved/Crossing.md): `PhyslibElectromagnetism.Curved.Crossing`, 3 theorems, 1 definition
- [Continuing canonical identities across coordinate poles](PhyslibElectromagnetism/Curved/DenseOrbit.md): `PhyslibElectromagnetism.Curved.DenseOrbit`, 5 theorems, 4 definitions
- [Hodge dual and the sourced Maxwell equation](PhyslibElectromagnetism/Curved/Dual.md): `PhyslibElectromagnetism.Curved.Dual`, 2 theorems, 3 definitions
- [First variation of Einstein–Hilbert gravity with a Maxwell field](PhyslibElectromagnetism/Curved/EinsteinHilbert.md): `PhyslibElectromagnetism.Curved.EinsteinHilbert`, 3 theorems, 7 definitions
- [Reissner–Nordström solves Einstein–Maxwell](PhyslibElectromagnetism/Curved/EinsteinMaxwell.md): `PhyslibElectromagnetism.Curved.EinsteinMaxwell`, 5 theorems, 1 definition
- [Uniqueness of the Schwarzschild electrostatic potential](PhyslibElectromagnetism/Curved/ElectrostaticUniqueness.md): `PhyslibElectromagnetism.Curved.ElectrostaticUniqueness`, 5 theorems, 3 definitions
- [Continuation and escape in the charged spherical tower](PhyslibElectromagnetism/Curved/Escape.md): `PhyslibElectromagnetism.Curved.Escape`, 10 theorems, 5 definitions
- [Maxwell evolution on spatial slices](PhyslibElectromagnetism/Curved/Evolution.md): `PhyslibElectromagnetism.Curved.Evolution`, 13 theorems, 11 definitions
- [Topology of the horizon extension](PhyslibElectromagnetism/Curved/ExtensionAtlas.md): `PhyslibElectromagnetism.Curved.ExtensionAtlas`, 6 theorems, 3 definitions
- [Paths through the rotating extension](PhyslibElectromagnetism/Curved/ExtensionPaths.md): `PhyslibElectromagnetism.Curved.ExtensionPaths`, 4 theorems, 1 definition
- [Spherical atlas for the double root](PhyslibElectromagnetism/Curved/ExtremeAtlas.md): `PhyslibElectromagnetism.Curved.ExtremeAtlas`, 5 theorems, 4 definitions
- [Agreement of the two extremal regular gauges](PhyslibElectromagnetism/Curved/ExtremeOverlap.md): `PhyslibElectromagnetism.Curved.ExtremeOverlap`, 5 theorems, 0 definitions
- [Connectivity through the double horizons](PhyslibElectromagnetism/Curved/ExtremePaths.md): `PhyslibElectromagnetism.Curved.ExtremePaths`, 3 theorems, 1 definition
- [Extremal Kerr–Newman horizon shifts](PhyslibElectromagnetism/Curved/ExtremeShift.md): `PhyslibElectromagnetism.Curved.ExtremeShift`, 5 theorems, 6 definitions
- [Angular transition for the extremal extension](PhyslibElectromagnetism/Curved/ExtremeSphere.md): `PhyslibElectromagnetism.Curved.ExtremeSphere`, 4 theorems, 2 definitions
- [The alternating extension of extremal Kerr–Newman](PhyslibElectromagnetism/Curved/ExtremeTower.md): `PhyslibElectromagnetism.Curved.ExtremeTower`, 9 theorems, 6 definitions
- [Superradiant amplification at infinity](PhyslibElectromagnetism/Curved/FarAmplification.md): `PhyslibElectromagnetism.Curved.FarAmplification`, 4 theorems, 4 definitions
- [Differentiating the magnetic stress currents](PhyslibElectromagnetism/Curved/FastBalance.md): `PhyslibElectromagnetism.Curved.FastBalance`, 4 theorems, 8 definitions
- [Sharp obstruction at first characteristic crossing](PhyslibElectromagnetism/Curved/FastBreaking.md): `PhyslibElectromagnetism.Curved.FastBreaking`, 4 theorems, 3 definitions
- [Classical data on a time strip](PhyslibElectromagnetism/Curved/FastClassical.md): `PhyslibElectromagnetism.Curved.FastClassical`, 2 theorems, 9 definitions
- [Integrating energy inequalities on causal cones](PhyslibElectromagnetism/Curved/FastCone.md): `PhyslibElectromagnetism.Curved.FastCone`, 3 theorems, 1 definition
- [Relative energy for the two nonlinear families](PhyslibElectromagnetism/Curved/FastEnergy.md): `PhyslibElectromagnetism.Curved.FastEnergy`, 6 theorems, 3 definitions
- [Exact H² propagation along nonlinear characteristics](PhyslibElectromagnetism/Curved/FastEstimate.md): `PhyslibElectromagnetism.Curved.FastEstimate`, 6 theorems, 1 definition
- [Nonlinear characteristic coordinates up to crossing](PhyslibElectromagnetism/Curved/FastRays.md): `PhyslibElectromagnetism.Curved.FastRays`, 9 theorems, 5 definitions
- [Nonlinear simple waves in the full transverse current equations](PhyslibElectromagnetism/Curved/FastSimple.md): `PhyslibElectromagnetism.Curved.FastSimple`, 12 theorems, 6 definitions
- [A lifespan controlled by uniformly local Sobolev norms](PhyslibElectromagnetism/Curved/FastSobolev.md): `PhyslibElectromagnetism.Curved.FastSobolev`, 3 theorems, 3 definitions
- [Strict hyperbolicity and causal characteristic speeds](PhyslibElectromagnetism/Curved/FastSpeeds.md): `PhyslibElectromagnetism.Curved.FastSpeeds`, 12 theorems, 4 definitions
- [Smooth transverse relativistic magnetofluids](PhyslibElectromagnetism/Curved/FastState.md): `PhyslibElectromagnetism.Curved.FastState`, 5 theorems, 7 definitions
- [Causal uniqueness and well-posedness for smooth transverse waves](PhyslibElectromagnetism/Curved/FastUniqueness.md): `PhyslibElectromagnetism.Curved.FastUniqueness`, 6 theorems, 2 definitions
- [Faraday tensor on the overlaps of a bifurcation chart](PhyslibElectromagnetism/Curved/FieldMatching.md): `PhyslibElectromagnetism.Curved.FieldMatching`, 2 theorems, 0 definitions
- [Finite part of a retarded world-tube flux](PhyslibElectromagnetism/Curved/FinitePart.md): `PhyslibElectromagnetism.Curved.FinitePart`, 7 theorems, 2 definitions
- [Ideal magnetofluid stress and energy exchange](PhyslibElectromagnetism/Curved/Fluid.md): `PhyslibElectromagnetism.Curved.Fluid`, 3 theorems, 5 definitions
- [Frequency dependence of the radial evolution](PhyslibElectromagnetism/Curved/FrequencyFlow.md): `PhyslibElectromagnetism.Curved.FrequencyFlow`, 2 theorems, 2 definitions
- [Continuous scattering matrix on the positive frequency axis](PhyslibElectromagnetism/Curved/FrequencyMatrix.md): `PhyslibElectromagnetism.Curved.FrequencyMatrix`, 6 theorems, 3 definitions
- [Unitary scattering for continuous frequency spectra](PhyslibElectromagnetism/Curved/FrequencySpace.md): `PhyslibElectromagnetism.Curved.FrequencySpace`, 5 theorems, 8 definitions
- [Geometric optics from the vacuum Maxwell residual](PhyslibElectromagnetism/Curved/GeometricOptics.md): `PhyslibElectromagnetism.Curved.GeometricOptics`, 10 theorems, 21 definitions
- [Radial data on the entire spherical tower](PhyslibElectromagnetism/Curved/GlobalRadius.md): `PhyslibElectromagnetism.Curved.GlobalRadius`, 9 theorems, 2 definitions
- [Real harmonic electromagnetic fields on the Schwarzschild exterior](PhyslibElectromagnetism/Curved/HarmonicWave.md): `PhyslibElectromagnetism.Curved.HarmonicWave`, 2 theorems, 1 definition
- [Integrated angular momentum and Killing-energy flux](PhyslibElectromagnetism/Curved/HelicalBalance.md): `PhyslibElectromagnetism.Curved.HelicalBalance`, 4 theorems, 5 definitions
- [Source-free stress transport in a rotating exterior](PhyslibElectromagnetism/Curved/HelicalCurrent.md): `PhyslibElectromagnetism.Curved.HelicalCurrent`, 4 theorems, 1 definition
- [Metric variation of the field action](PhyslibElectromagnetism/Curved/Hilbert.md): `PhyslibElectromagnetism.Curved.Hilbert`, 1 theorem, 3 definitions
- [Electric and magnetic sectors on a static spherical metric](PhyslibElectromagnetism/Curved/HodgeSphere.md): `PhyslibElectromagnetism.Curved.HodgeSphere`, 6 theorems, 2 definitions
- [Kerr–Newman electrovacuum across the horizons](PhyslibElectromagnetism/Curved/Horizon.md): `PhyslibElectromagnetism.Curved.Horizon`, 10 theorems, 0 definitions
- [Inverse metric and complementary density at the horizon](PhyslibElectromagnetism/Curved/HorizonDensity.md): `PhyslibElectromagnetism.Curved.HorizonDensity`, 3 theorems, 2 definitions
- [Electromagnetic flux on a rotating Kerr–Newman horizon](PhyslibElectromagnetism/Curved/HorizonFlux.md): `PhyslibElectromagnetism.Curved.HorizonFlux`, 5 theorems, 5 definitions
- [Kerr–Newman horizon geometry and the first law](PhyslibElectromagnetism/Curved/HorizonGeometry.md): `PhyslibElectromagnetism.Curved.HorizonGeometry`, 6 theorems, 2 definitions
- [Maxwell and dual profiles in a simple horizon chart](PhyslibElectromagnetism/Curved/HorizonHodge.md): `PhyslibElectromagnetism.Curved.HorizonHodge`, 2 theorems, 3 definitions
- [Both Maxwell laws through the bifurcation surface](PhyslibElectromagnetism/Curved/HorizonMaxwell.md): `PhyslibElectromagnetism.Curved.HorizonMaxwell`, 2 theorems, 1 definition
- [Horizon constraint of a helical Maxwell mode](PhyslibElectromagnetism/Curved/HorizonMode.md): `PhyslibElectromagnetism.Curved.HorizonMode`, 3 theorems, 4 definitions
- [Two local potentials at a simple Kerr–Newman horizon](PhyslibElectromagnetism/Curved/HorizonPotentials.md): `PhyslibElectromagnetism.Curved.HorizonPotentials`, 2 theorems, 1 definition
- [Estimates for a pair of horizon coordinates](PhyslibElectromagnetism/Curved/HorizonRates.md): `PhyslibElectromagnetism.Curved.HorizonRates`, 2 theorems, 3 definitions
- [Transition between neighbouring Kerr–Newman regions](PhyslibElectromagnetism/Curved/HorizonStrip.md): `PhyslibElectromagnetism.Curved.HorizonStrip`, 15 theorems, 7 definitions
- [Infinite Schwarzschild Maxwell packets](PhyslibElectromagnetism/Curved/InfiniteWaves.md): `PhyslibElectromagnetism.Curved.InfiniteWaves`, 2 theorems, 2 definitions
- [A chart through the Kerr–Newman horizons](PhyslibElectromagnetism/Curved/Ingoing.md): `PhyslibElectromagnetism.Curved.Ingoing`, 9 theorems, 6 definitions
- [Ricci and Einstein tensors through the Kerr–Newman horizons](PhyslibElectromagnetism/Curved/IngoingConnection.md): `PhyslibElectromagnetism.Curved.IngoingConnection`, 3 theorems, 0 definitions
- [Kerr–Newman connection in the advanced chart](PhyslibElectromagnetism/Curved/IngoingGamma.md): `PhyslibElectromagnetism.Curved.IngoingGamma`, 3 theorems, 2 definitions
- [Electromagnetic source in advanced coordinates](PhyslibElectromagnetism/Curved/IngoingStress.md): `PhyslibElectromagnetism.Curved.IngoingStress`, 3 theorems, 0 definitions
- [Regular Schwarzschild scattering equations on a compact interval](PhyslibElectromagnetism/Curved/Interaction.md): `PhyslibElectromagnetism.Curved.Interaction`, 3 theorems, 9 definitions
- [Kerr–Newman solves Einstein–Maxwell](PhyslibElectromagnetism/Curved/KerrNewman.md): `PhyslibElectromagnetism.Curved.KerrNewman`, 10 theorems, 0 definitions
- [Polar orthogonality at every azimuthal order](PhyslibElectromagnetism/Curved/LegendreOrthogonal.md): `PhyslibElectromagnetism.Curved.LegendreOrthogonal`, 6 theorems, 1 definition
- [Polynomial factors of the associated Legendre modes](PhyslibElectromagnetism/Curved/LegendreSlopes.md): `PhyslibElectromagnetism.Curved.LegendreSlopes`, 7 theorems, 1 definition
- [Completeness of the polynomial factors](PhyslibElectromagnetism/Curved/LegendreSpan.md): `PhyslibElectromagnetism.Curved.LegendreSpan`, 2 theorems, 3 definitions
- [Fixing the regular field of a static charge](PhyslibElectromagnetism/Curved/LinetUniqueness.md): `PhyslibElectromagnetism.Curved.LinetUniqueness`, 4 theorems, 0 definitions
- [Causality of the three-dimensional principal system](PhyslibElectromagnetism/Curved/MHDCausal.md): `PhyslibElectromagnetism.Curved.MHDCausal`, 3 theorems, 0 definitions
- [Characteristics of the frozen Einstein–ideal-magnetofluid blocks](PhyslibElectromagnetism/Curved/MHDCoupled.md): `PhyslibElectromagnetism.Curved.MHDCoupled`, 8 theorems, 3 definitions
- [Relativistic fluid momentum and spatial stress in a local frame](PhyslibElectromagnetism/Curved/MHDFrame.md): `PhyslibElectromagnetism.Curved.MHDFrame`, 7 theorems, 8 definitions
- [The gravitational principal block in harmonic gauge](PhyslibElectromagnetism/Curved/MHDHarmonic.md): `PhyslibElectromagnetism.Curved.MHDHarmonic`, 3 theorems, 7 definitions
- [Global plane propagation for the linearised system](PhyslibElectromagnetism/Curved/MHDPropagation.md): `PhyslibElectromagnetism.Curved.MHDPropagation`, 1 theorem, 2 definitions
- [Complete real characteristic basis in three spatial dimensions](PhyslibElectromagnetism/Curved/MHDSpectrum.md): `PhyslibElectromagnetism.Curved.MHDSpectrum`, 3 theorems, 2 definitions
- [Symmetrising the three-dimensional ideal magnetofluid symbol](PhyslibElectromagnetism/Curved/MHDSymbol.md): `PhyslibElectromagnetism.Curved.MHDSymbol`, 5 theorems, 7 definitions
- [Equivalence of the symmetrised principal equations](PhyslibElectromagnetism/Curved/MHDSymmetry.md): `PhyslibElectromagnetism.Curved.MHDSymmetry`, 6 theorems, 2 definitions
- [First variations of the physical ideal magnetofluid currents](PhyslibElectromagnetism/Curved/MHDVariation.md): `PhyslibElectromagnetism.Curved.MHDVariation`, 4 theorems, 3 definitions
- [Perpendicular relativistic magnetofluid shocks](PhyslibElectromagnetism/Curved/MagneticShock.md): `PhyslibElectromagnetism.Curved.MagneticShock`, 8 theorems, 14 definitions
- [Energy and Euler equations for an ideal magnetofluid on a curved chart](PhyslibElectromagnetism/Curved/Magnetofluid.md): `PhyslibElectromagnetism.Curved.Magnetofluid`, 8 theorems, 7 definitions
- [A maximality criterion for Kerr–Newman](PhyslibElectromagnetism/Curved/Maximality.md): `PhyslibElectromagnetism.Curved.Maximality`, 3 theorems, 2 definitions
- [Metric formulation of the coupled variation](PhyslibElectromagnetism/Curved/MetricAction.md): `PhyslibElectromagnetism.Curved.MetricAction`, 2 theorems, 0 definitions
- [Variation and compatibility of the metric density](PhyslibElectromagnetism/Curved/MetricDensity.md): `PhyslibElectromagnetism.Curved.MetricDensity`, 13 theorems, 3 definitions
- [Varying the Levi-Civita connection along a metric family](PhyslibElectromagnetism/Curved/MetricFamily.md): `PhyslibElectromagnetism.Curved.MetricFamily`, 4 theorems, 2 definitions
- [Coordinate work of the metric from variation](PhyslibElectromagnetism/Curved/MetricWork.md): `PhyslibElectromagnetism.Curved.MetricWork`, 5 theorems, 2 definitions
- [Azimuthal current and the moving axial dipole](PhyslibElectromagnetism/Curved/MovingAxial.md): `PhyslibElectromagnetism.Curved.MovingAxial`, 4 theorems, 4 definitions
- [Moving radial multipole sources in Schwarzschild](PhyslibElectromagnetism/Curved/MovingMultipole.md): `PhyslibElectromagnetism.Curved.MovingMultipole`, 5 theorems, 4 definitions
- [A nonzero history contribution at a moving particle](PhyslibElectromagnetism/Curved/MovingTail.md): `PhyslibElectromagnetism.Curved.MovingTail`, 3 theorems, 0 definitions
- [Axial electromagnetic waves of every positive degree](PhyslibElectromagnetism/Curved/Multipole.md): `PhyslibElectromagnetism.Curved.Multipole`, 10 theorems, 4 definitions
- [No finite regular escape for the separated equations](PhyslibElectromagnetism/Curved/NoEscape.md): `PhyslibElectromagnetism.Curved.NoEscape`, 5 theorems, 4 definitions
- [The axial electromagnetic impulse in a Schwarzschild null chart](PhyslibElectromagnetism/Curved/NullMaxwell.md): `PhyslibElectromagnetism.Curved.NullMaxwell`, 4 theorems, 3 definitions
- [Exterior Schwarzschild metric in the null coordinates of the impulse](PhyslibElectromagnetism/Curved/NullMetric.md): `PhyslibElectromagnetism.Curved.NullMetric`, 5 theorems, 8 definitions
- [Joint regularity of the null wave amplitude](PhyslibElectromagnetism/Curved/NullRegularity.md): `PhyslibElectromagnetism.Curved.NullRegularity`, 4 theorems, 0 definitions
- [The radial Riemann function solves the characteristic problem](PhyslibElectromagnetism/Curved/NullRiemann.md): `PhyslibElectromagnetism.Curved.NullRiemann`, 8 theorems, 3 definitions
- [Volterra series on null rectangles](PhyslibElectromagnetism/Curved/NullSeries.md): `PhyslibElectromagnetism.Curved.NullSeries`, 10 theorems, 6 definitions
- [The retarded fundamental solution of a radial wave equation](PhyslibElectromagnetism/Curved/NullSource.md): `PhyslibElectromagnetism.Curved.NullSource`, 3 theorems, 2 definitions
- [Varying the observation point and the retarded endpoint](PhyslibElectromagnetism/Curved/NullVariation.md): `PhyslibElectromagnetism.Curved.NullVariation`, 3 theorems, 0 definitions
- [A moving source in the reduced wave equation](PhyslibElectromagnetism/Curved/NullWorldline.md): `PhyslibElectromagnetism.Curved.NullWorldline`, 8 theorems, 7 definitions
- [Weighted staggered evolution on static diagonal metrics](PhyslibElectromagnetism/Curved/Numerics.md): `PhyslibElectromagnetism.Curved.Numerics`, 14 theorems, 12 definitions
- [Charged test particles in Kerr–Newman](PhyslibElectromagnetism/Curved/Orbits.md): `PhyslibElectromagnetism.Curved.Orbits`, 5 theorems, 6 definitions
- [Overlap and null generators of the advanced Kerr–Newman chart](PhyslibElectromagnetism/Curved/Overlap.md): `PhyslibElectromagnetism.Curved.Overlap`, 7 theorems, 4 definitions
- [Approximation in radial power](PhyslibElectromagnetism/Curved/PacketDensity.md): `PhyslibElectromagnetism.Curved.PacketDensity`, 3 theorems, 0 definitions
- [Ricci variation at the Levi-Civita connection](PhyslibElectromagnetism/Curved/Palatini.md): `PhyslibElectromagnetism.Curved.Palatini`, 4 theorems, 4 definitions
- [Force-free fields and ideal induction](PhyslibElectromagnetism/Curved/Plasma.md): `PhyslibElectromagnetism.Curved.Plasma`, 9 theorems, 6 definitions
- [Complete associated Legendre basis in L²(dx)](PhyslibElectromagnetism/Curved/PolarBasis.md): `PhyslibElectromagnetism.Curved.PolarBasis`, 4 theorems, 1 definition
- [Polar Hilbert space and normalised harmonics](PhyslibElectromagnetism/Curved/PolarSpace.md): `PhyslibElectromagnetism.Curved.PolarSpace`, 5 theorems, 7 definitions
- [Two-sided scattering of both Maxwell parities for any azimuthal order](PhyslibElectromagnetism/Curved/PolarisedScattering.md): `PhyslibElectromagnetism.Curved.PolarisedScattering`, 5 theorems, 3 definitions
- [Global continuation of the ingoing principal congruence](PhyslibElectromagnetism/Curved/Principal.md): `PhyslibElectromagnetism.Curved.Principal`, 7 theorems, 3 definitions
- [Passing from the azimuth cover to the angular sphere](PhyslibElectromagnetism/Curved/Projection.md): `PhyslibElectromagnetism.Curved.Projection`, 5 theorems, 3 definitions
- [Algebraic kernel of the Palatini connection variation](PhyslibElectromagnetism/Curved/Projective.md): `PhyslibElectromagnetism.Curved.Projective`, 5 theorems, 4 definitions
- [The projective freedom of Einstein–Maxwell gravity](PhyslibElectromagnetism/Curved/ProjectiveAction.md): `PhyslibElectromagnetism.Curved.ProjectiveAction`, 13 theorems, 5 definitions
- [A Coulomb field on a curved spherical chart](PhyslibElectromagnetism/Curved/Radial.md): `PhyslibElectromagnetism.Curved.Radial`, 6 theorems, 3 definitions
- [Affine bounds from the Kerr–Newman mass shell](PhyslibElectromagnetism/Curved/RadialEnd.md): `PhyslibElectromagnetism.Curved.RadialEnd`, 8 theorems, 5 definitions
- [Global propagation across a compact radial interval](PhyslibElectromagnetism/Curved/RadialFlow.md): `PhyslibElectromagnetism.Curved.RadialFlow`, 1 theorem, 0 definitions
- [From minimal coupling to the radial continuation equations](PhyslibElectromagnetism/Curved/RadialHamilton.md): `PhyslibElectromagnetism.Curved.RadialHamilton`, 8 theorems, 1 definition
- [Radiation and the local Lorentz–Abraham–Dirac balance](PhyslibElectromagnetism/Curved/RadiationReaction.md): `PhyslibElectromagnetism.Curved.RadiationReaction`, 14 theorems, 11 definitions
- [Control of the two signed horizon coordinates](PhyslibElectromagnetism/Curved/RateControl.md): `PhyslibElectromagnetism.Curved.RateControl`, 2 theorems, 0 definitions
- [Cancellation in the signed exponential coordinates](PhyslibElectromagnetism/Curved/RateSplit.md): `PhyslibElectromagnetism.Curved.RateSplit`, 5 theorems, 4 definitions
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
- [The retarded spin-one multipole kernel on Schwarzschild](PhyslibElectromagnetism/Curved/SchwarzschildGreen.md): `PhyslibElectromagnetism.Curved.SchwarzschildGreen`, 9 theorems, 3 definitions
- [Schwarzschild scattering as a Maxwell boundary-value problem](PhyslibElectromagnetism/Curved/SchwarzschildWaves.md): `PhyslibElectromagnetism.Curved.SchwarzschildWaves`, 7 theorems, 0 definitions
- [Local and history terms of electromagnetic reaction](PhyslibElectromagnetism/Curved/SelfForce.md): `PhyslibElectromagnetism.Curved.SelfForce`, 5 theorems, 6 definitions
- [Flux conservation from the rotating horizon to exterior spheres](PhyslibElectromagnetism/Curved/ShellTransport.md): `PhyslibElectromagnetism.Curved.ShellTransport`, 3 theorems, 2 definitions
- [Weak balance at a planar discontinuity](PhyslibElectromagnetism/Curved/Shock.md): `PhyslibElectromagnetism.Curved.Shock`, 3 theorems, 6 definitions
- [A family of compressive magnetised shocks](PhyslibElectromagnetism/Curved/ShockFamily.md): `PhyslibElectromagnetism.Curved.ShockFamily`, 6 theorems, 3 definitions
- [Two signed copies of advanced Kerr–Newman](PhyslibElectromagnetism/Curved/SignedCharts.md): `PhyslibElectromagnetism.Curved.SignedCharts`, 14 theorems, 4 definitions
- [The Smith–Will electrostatic self-force](PhyslibElectromagnetism/Curved/SmithWill.md): `PhyslibElectromagnetism.Curved.SmithWill`, 7 theorems, 3 definitions
- [The variational source of Reissner–Nordström curvature](PhyslibElectromagnetism/Curved/Source.md): `PhyslibElectromagnetism.Curved.Source`, 2 theorems, 0 definitions
- [Reconstructing a Maxwell field from Schwarzschild scattering states](PhyslibElectromagnetism/Curved/SpectralField.md): `PhyslibElectromagnetism.Curved.SpectralField`, 5 theorems, 1 definition
- [Strong radial asymptotics of finite-power spectra](PhyslibElectromagnetism/Curved/SpectralLimit.md): `PhyslibElectromagnetism.Curved.SpectralLimit`, 3 theorems, 3 definitions
- [Continuous-frequency realisation by exterior Maxwell modes](PhyslibElectromagnetism/Curved/SpectralProfiles.md): `PhyslibElectromagnetism.Curved.SpectralProfiles`, 10 theorems, 4 definitions
- [Spherical horizon coordinates](PhyslibElectromagnetism/Curved/Spherical.md): `PhyslibElectromagnetism.Curved.Spherical`, 11 theorems, 5 definitions
- [Four-dimensional charts on the physical extension](PhyslibElectromagnetism/Curved/SphericalAtlas.md): `PhyslibElectromagnetism.Curved.SphericalAtlas`, 5 theorems, 4 definitions
- [Completeness and Parseval on the sphere](PhyslibElectromagnetism/Curved/SphericalBasis.md): `PhyslibElectromagnetism.Curved.SphericalBasis`, 8 theorems, 7 definitions
- [Magnetic vector spherical harmonics as Maxwell potentials](PhyslibElectromagnetism/Curved/SphericalField.md): `PhyslibElectromagnetism.Curved.SphericalField`, 5 theorems, 4 definitions
- [Connectivity with the axes included](PhyslibElectromagnetism/Curved/SphericalPaths.md): `PhyslibElectromagnetism.Curved.SphericalPaths`, 3 theorems, 2 definitions
- [Kerr–Newman tower with physical angular spheres](PhyslibElectromagnetism/Curved/SphericalTower.md): `PhyslibElectromagnetism.Curved.SphericalTower`, 11 theorems, 8 definitions
- [Static vacuum history and electrostatic point splitting](PhyslibElectromagnetism/Curved/StaticHistory.md): `PhyslibElectromagnetism.Curved.StaticHistory`, 1 theorem, 0 definitions
- [Static Schwarzschild self-force and the required history contribution](PhyslibElectromagnetism/Curved/StaticTail.md): `PhyslibElectromagnetism.Curved.StaticTail`, 9 theorems, 5 definitions
- [Superposition of polarised spherical waves](PhyslibElectromagnetism/Curved/Superposition.md): `PhyslibElectromagnetism.Curved.Superposition`, 5 theorems, 1 definition
- [The electromagnetic superradiance condition](PhyslibElectromagnetism/Curved/Superradiance.md): `PhyslibElectromagnetism.Curved.Superradiance`, 8 theorems, 2 definitions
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

- [Electrostatic Dirichlet data](PhyslibElectromagnetism/Models/Dirichlet.md): `PhyslibElectromagnetism.Models.Dirichlet`, 4 theorems, 1 definition
- [Continuum balances for one-dimensional dispersive propagation](PhyslibElectromagnetism/Models/FDTD.md): `PhyslibElectromagnetism.Models.FDTD`, 3 theorems, 1 definition
- [Reciprocal inductive circuits](PhyslibElectromagnetism/Models/Induction.md): `PhyslibElectromagnetism.Models.Induction`, 3 theorems, 1 definition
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
