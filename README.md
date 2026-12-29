# physlib_Electromagnetism

Classical electromagnetism in Lean 4. The library covers Maxwell fields, waves,
material response and radiation. It uses the same
[Physlib revision](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3)
as the other `physlib_*` libraries.

## Find a result

| I want to… | Start here |
| --- | --- |
| Check the exact statement of a theorem | [Module index](docs/README.md) · [searchable declaration list](docs/declarations.tsv) · [root imports](PhyslibElectromagnetism.lean) |
| Follow a calculation from geometry to a detector | [Three-dimensional fields](#three-dimensional-fields) · [periodic waves](#metamaterials-and-periodic-waves) · [complex amplitudes](#complex-waves) |
| Find a material or propagation law | [Field models](#six-field-and-material-models) · [nonlinear optics and magnetism](#nonlinear-optics-dielectrics-and-magnetism) |
| Check conservation, units or signs | [Local laws](#what-this-library-proves) · [box flux](#flux-through-a-box) · [vacuum impedance](#vacuum-impedance) |
| Connect a point charge or current to an external proof | [Electrostatics](#electrostatics) · [charge conservation](#charge-conservation) · [proof catalogue](interop/README.md) |
| Import a single module | [Build and use](#build-and-use) |
| Add a file or check the reference | [Source and generated files](#source-and-generated-files) · [axiom checker](scripts/CheckAxioms.lean) |

**[Read the survey](scout/README.md)** or search the [481 declarations in Physlib and PhyslibAlpha](scout/physlib.tsv).
The [field guide](scout/physlib.md) explains the assumptions behind Maxwell's equations, gauge transformations,
waves and singular sources. It distinguishes results at the pin from newer upstream work.

**[Search the theorem catalogue](interop/README.md)** for external proofs and their uses in
the six physics libraries. Try `python3 -B interop/catalogue.py search Doppler`.
A [separate Lake project](interop/README.md#use-all-six-libraries-together) combines the
beam, phasor, scattering, boost and oscillator results. The
[programme tracker](https://github.com/TonyXTYan/physlib_Electromagnetism/issues/2)
links the six pull requests.

## What this library proves

The [generated reference](docs/README.md) lists the hypotheses and conclusions of each
theorem. The examples below use right-handed Cartesian axes and SI units.
For phasors take the real part with exp(+iωt), except for the optical envelopes below.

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

### Optical cavities, interferometers and laser dynamics

| Model | What follows from the assumptions |
| --- | --- |
| [Two mirrors](docs/PhyslibElectromagnetism/Optics/Etalon.md) | At normal incidence, real mirror amplitude reflectivities a and b and one-way power survival p give round-trip field retention g = abp. For 0 ≤ g < 1 the Airy denominator stays positive. The reflected phasor gives critical coupling at a = bp. Transmission, reflection and absorption exhaust the incident power. The half-power and ring-down results distinguish linewidth from energy lifetime. |
| [Paraxial beam](docs/PhyslibElectromagnetism/Optics/Etalon.md) | For finite nonzero radii, the two-mirror ABCD product has determinant one. Strict stability requires 0 < (1−L/R₁)(1−L/R₂) < 1. The inverse Gaussian beam parameter is a fixed point of the unimodular round trip. For instance L = 0.1 m and radii 0.3 and 0.2 m satisfy the test. |
| [Interference](docs/PhyslibElectromagnetism/Optics/Interference.md) | Two incident field magnitudes in √W, a phase in radians and coherence magnitude in [0,1] give complementary output powers at a balanced combiner. Equal nonzero inputs attain the coherence bound on visibility. The results cover the Michelson quarter-wave swap, a circular vacuum Sagnac loop in lab time and the rectangular average of a heterodyne beat. |
| [Class-B laser](docs/PhyslibElectromagnetism/Optics/Laser.md) | For a uniform, unit-loss mode without spontaneous input the positive steady intensity is pump minus one in threshold units. The linearised equations give a damped oscillator. Two positive powers sampling the same gain have logarithmic ratio slope equal to their loss difference divided by photon lifetime. With distinct profiles, the two-bin saturation equations quantify how different losses permit coexistence. |

The [QMKit two-mirror proofs](https://github.com/TonyXTYan/QMKit/blob/d059297cb4d51ea6bba5e375e7087ea647de64d8/lean/QMKitChecks/Laser.lean)
are adapted under the [MIT licence](LICENSE-QMKit). This keeps the
ABCD calculation usable without importing the teaching kit. The pinned
Physlib inventory and interoperability catalogue supply no corresponding
end-to-end result for these cavity, combiner and spatial competition
models. The theorems describe ideal fields and deterministic rate
equations. They give no numerical integration or roundoff guarantee.

### Starting assumptions for the optical models

The [EMKit optical bench](https://github.com/TonyXTYan/EMKit/pull/25)
checks the conventions numerically. The following results use exact arithmetic.

**Three-dimensional fields and interfaces.**
[Maxwell3D](docs/PhyslibElectromagnetism/Optics/Maxwell3D.md) uses Physlib's
spatial divergence and curl. In vacuum, smooth four-potential extremality
with smooth prescribed current gives both sourced Gauss laws, both curl
laws and local energy balance with source work. The optical reduction
assumes vanishing local sources. In material regions the positive scalar
permittivity and permeability are constitutive inputs.

For real fields with time convention exp(−iωt), ω ≠ 0, differentiability
and translation symmetry parallel to the faces, both polarisations are
transverse and obey the slab equations. The integral curl laws on shrinking
loops give the jump from the sheet contribution. With continuous one-sided
extensions and no sheets, tangential E and H match. Combining these results
with the incident and outgoing characteristics gives Airy reflection.
A smooth vacuum potential alone would give no law across a material jump.

**A lossless slab.** [MaxwellSlab](docs/PhyslibElectromagnetism/Optics/MaxwellSlab.md)
starts from a one-dimensional harmonic field in a linear homogeneous
medium with positive absolute ε and μ. The loop equation uses the two
quadratures of exp(−iωt). The exterior is the same on both sides, with
unit incident field, no wave incident from the right and no sheet sources.

1. `loop` turns a time derivative of harmonic flux into an integrated curl
   equation. `dispersion` recovers the signed admittance and dispersion
   relation for a running exterior wave. `cycle_flux` averages the real
   Poynting flux over one period.
2. `airy_from_integrals` constructs differentiable fields from continuous
   profiles satisfying the integral equations. `propagate` solves the
   two characteristic equations for H ± YE by integrating factors, with
   Y = √(ε/μ). The travelling waves inside the slab are a consequence.
3. `reflection` eliminates the unknown exit field and proves that the
   feedback denominator is nonzero. The phasor theorem in Etalon gives
   the power law. `existence` constructs a solution for arbitrary positive
   material parameters, including nonzero index contrast.

**Paraxial propagation.**
[Paraxial](docs/PhyslibElectromagnetism/Optics/Paraxial.md) takes
local plane-wave derivatives for arbitrary propagation directions.
The 3D laws force the dispersion relation at a nonzero electric quadrature.
[PlaneWave](docs/PhyslibElectromagnetism/Optics/PlaneWave.md) constructs a
family of oblique waves satisfying all four equations everywhere. With
unit material coefficients, K = (3,0,4) and ω = 5 give a concrete example.

For forward modes with squared transverse wave number p and bulk wave
number k > 0, the complex phase factor at L metres differs from that
using k − p/(2k) by at most Lp²/(2k³). For p ≤ P on every occupied
propagating bin, Parseval bounds the sampled error norm by LP²/(2k³)
times the input norm. The estimate excludes evanescent tails and sampling error.

[Gaussian](docs/PhyslibElectromagnetism/Optics/Gaussian.md) factors the
forward carrier out of the scalar Helmholtz residual. Dropping the second
axial derivative leaves Δ⊥u + 2ik ∂zu = 0. For a transverse Laplacian
eigenvalue −p, this equation gives the approximate phase factor above.
The circular Gaussian with complex width b + iz solves the envelope
equation for Rayleigh range b > 0, with 1/e² intensity radius squared
2(b²+z²)/(kb). Its reciprocal beam parameter obeys the free-space ABCD
map used by the QMKit cavity. A continuous Gaussian has no strict
spectral cutoff. The finite-band estimate applies after band limiting.

**Interference.** [Coherence](docs/PhyslibElectromagnetism/Optics/Coherence.md)
uses linear superposition and square-law detection in a complex inner
product space. The inner product is conjugate-linear in the first input.
The norm squared is power in watts. `balanced_interface` derives a
sum-and-difference combiner for admittance ratio (1+√2)² from tangential
continuity. For a general balanced combiner, `splitting` fixes the
normalisation from energy conservation. `contrast_bounds` and
`from_fields` recover the scalar port equations from field overlap,
including the phase offset and zero cross term for orthogonal fields.
A dark port caused by destructive interference differs from absence of
both inputs, where normalised fringe visibility is undefined.

**Quantum detection.** [Detection](docs/PhyslibElectromagnetism/Optics/Detection.md)
assumes number-basis ladder elements, the Born rule and a resonant
single-mode Jaynes–Cummings Hamiltonian. Its infinite system splits into
doublets and a dark vacuum state. The normalised annihilation eigenstate
has photon number mean and variance |α|². For linear filtering at a
balanced port, both equal the fringe power times ηT/(ℏω) for efficiency η
and gate duration T. A binary atomic probe has a separate short-time
law. Its absorption and emission probabilities divided by t² tend to
g²|α|² and g²(|α|²+1), respectively, with a quartic error bound on the
probabilities. The vacuum term describes single-mode emission. Irreversible
decay into a continuum and electronic response remain outside this model.

**Microscopic coupling.**
[DipoleDrive](docs/PhyslibElectromagnetism/Optics/DipoleDrive.md) couples a
stationary test atom to a prescribed planar Maxwell field. A time origin
with zero sine projection gives b = d·E₀/(2ℏ) from the tangential field.
[Microscopic](docs/PhyslibElectromagnetism/Optics/Microscopic.md) starts
from the lab-frame Schrödinger equation. For a closed resonant pair,
initially excited, with constant drive amplitude and ω > 0, the excitation
probability at T seconds differs from cos²(bT) by at most
(4|b| + 6b²T)/ω. A phase choice relates the rotating equations to a
Jaynes–Cummings doublet at b = g√N. This comparison does not quantise
the prescribed field.

For the open system, one rotation and three fresh two-state environments
give a trace-preserving step for exposures ut, dt and ht/2 in [0,4].
Its derivative at zero is the resonant generator below. The bath rates
and reset assumption are inputs. The result concerns the infinitesimal
generator and leaves finite-time convergence of repeated steps open.

**Resonant gain.** [Medium](docs/PhyslibElectromagnetism/Optics/Medium.md)
takes a rotating-wave, Markovian two-level generator and a single
semiclassical cavity envelope. With the excited level first, D is
population difference and P is twice the real coherence. The model
restricts the drive and coherence to the resonant real sector.

1. `bloch` evaluates the Hamiltonian commutator and the pump, decay and
   dephasing jumps. `physical` proves D²+P² ≤ 1 is preserved throughout
   any differentiable solution with nonnegative rates.
2. For pump u, decay d, dephasing h and amplitude loss l, write
   Γ = (u+d)/2+h, A = 1/(u+d), B = gk/(Γl), J = Ag²/Γ. The field obeys
   E′ = kP−lE. The normalised variables are x = BD, s = JE² and
   r = AB(u−d). Compare with EMKit for u ≥ d, positive g,k,l and u+d > 0.
3. `reduction` gives the exact residual. The right sides of the class-B
   equations for Ax′ and s′/(2l) acquire opposite corrections of magnitude
   |ABgE P′/Γ|. `stationary` removes them at equilibrium. `bright_example`
   checks a nonzero physical steady state, with r = 3 and s = 2.
4. With F = gED and |F′| ≤ M, `tracking` bounds |P′(T)| by
   exp(−ΓT)|P′(0)| + (1−exp(−ΓT))M/Γ.

**Trajectory error.** [Elimination](docs/PhyslibElectromagnetism/Optics/Elimination.md)
compares X = (BD, JE²) with a class-B solution Y on [0,T].
The proof assumes differentiable solutions on that interval, the
single-mode field equation and nonnegative initial components of Y.
For physical initial data, nonnegative rates and pump, u+d > 0 and l > 0,
`trajectory` derives the drive and state bounds from the parameters,
initial values and U = max(|E(0)|, |k|/l). The proof adds the remaining
area of the fast transient to the distance before applying Grönwall.

With a = u+d, b = 2l, |ABgE| ≤ C and R bounding |X₁| and |Y₂|, the
sup norm error through T is at most

    (‖X(0)−Y(0)‖ + (a+b)C(MT + |F(0)−ΓP(0)|)/Γ²) exp((a+b)(1+2R)T).

`fast_limit` proves uniform convergence on fixed finite intervals for
matched slow data, fixed slow rates and pump, uniform C and R, and bounded
F′/Γ and F(0)/Γ − P(0). These scaling conditions matter when varying the
microscopic rates. The result allows an initial polarisation transient.

**Reuse.** The proof of the rotating-wave bound adapts the oscillatory
correction in [BraggLadder](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/0a8ab3b255aa80e5a903c537ac2361b8b567e0e2/PhyslibQuantumMechanics/Dynamics/BraggLadder.lean).
The photon calculation adapts [QMKit's doublet](https://github.com/TonyXTYan/QMKit/blob/adba4ab1d2e9a4741fa63ff2a57715703d11b267/lean/QMKitChecks/Cavity.lean)
and uses the independent-loss convention of [DetectorEfficiency](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/c905fd1873f514270a8358690cbd97b1ae4a8771/PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.lean).
As in [QMKit's Sturm comparison](https://github.com/TonyXTYan/QMKit/blob/adba4ab1d2e9a4741fa63ff2a57715703d11b267/lean/QMKitChecks/Sturm.lean),
Mathlib supplies Grönwall. The sibling projects have separate Lake roots.
The existing [MIT notice](LICENSE-QMKit) covers the QMKit adaptations.

### Three-dimensional fields

Read the following in calculation order. Each link opens the exact declarations,
including the hypotheses. Take E and impedance-scaled H in V/m. The staggered
update uses real fields and the radiation formula uses complex peak amplitudes.

| Question | Result and scope |
| --- | --- |
| How do samples represent a physical cell? | [Geometry](docs/PhyslibElectromagnetism/Volume/Geometry.md) gives exact midpoint voltage for an affine component and flux for a bilinear normal field. The dielectric energy average assumes a common tangential field. |
| What is the geometric reference for a resonator? | [UnitCells](docs/PhyslibElectromagnetism/Volume/UnitCells.md) gives the moment of a prescribed thin arc current with a straight return across the gap, the fraction occupied by a cylindrical wire and the volume partition of two perforated films. |
| What controls the field energy? | [Yee](docs/PhyslibElectromagnetism/Volume/Yee.md) requires paired adjoint couplings on real inner-product spaces. Signed work determines the change in staggered energy. A coupling bound strictly below two gives positivity. A three-dimensional Fourier symbol bound and a Bloch rotation identity are separate results. |
| Is a measured scattering pair passive? | [Ports](docs/PhyslibElectromagnetism/Volume/Ports.md) separates flux for a real admittance and preserves power under lossless reference shifts. For power-normalised symmetric reciprocal ports, test both coherent combinations with `Ports.passive_iff`. |
| What is the polarisation at infinity? | [NearFar](docs/PhyslibElectromagnetism/Volume/NearFar.md) assumes the equivalent-current formula in a homogeneous lossless exterior. A unit ray gives a transverse field and outward flux. A matched Huygens pair cancels backwards. |
| How does a material change affect a trace? | [Adjoint](docs/PhyslibElectromagnetism/Volume/Adjoint.md) pairs any finite linearised trajectory with its reverse recurrence. Initial variations and terminal costates vanish. Sources and the time grid are fixed. A differentiable nonzero relative permittivity gives the local reciprocal derivative. |

For example, take real reflection and transmission amplitudes r = t = 3/5.
A single incident wave returns only 18/25 of its power, yet equal coherent
inputs each acquire an amplitude factor of 6/5. This fails the even-channel
bound in `Ports.passive_iff`. The choice r = 0, t = 1 satisfies both bounds.
For the adjoint identity, a single free electric component, zero curls and a
constant applied impulse divided by a positive permittivity give a scalar case.

These statements leave the derivation of an effective index from a particular
structure, time-window error, mesh convergence and floating-point roundoff
to separate analysis. In particular, the solver must justify its own boundary
stencil before applying the discrete work theorem.

### Metamaterials and periodic waves

Use right-handed axes, SI units and peak phasors with exp(+iωt).
The material laws are hypotheses. The results concern their exact
consequences, including finite spectral systems where indicated.

| Model | What follows and when |
| --- | --- |
| [Effective media](docs/PhyslibElectromagnetism/Metamaterials/Effective.md) | For spherical quasistatic inclusions with nonzero denominators, the Maxwell–Garnett and Bruggeman closures reduce to explicit algebraic equations. The RLC ring has nonpositive imaginary permeability at positive frequency with nonnegative filling and damping away from poles. At k₀,d > 0, shifting a retrieved index by 2πm/(k₀d) leaves the propagation factor unchanged. |
| [Uniaxial tensors](docs/PhyslibElectromagnetism/Metamaterials/Tensors.md) | Rotation in xz preserves the principal determinant. Elimination uses a nonzero normal coefficient. With εₓ > 0, ε_z < 0 and μ > 0, the lossless local TM model admits positive normal power for every real transverse wavenumber and opposite lateral power for nonzero transverse wavenumber. At normal incidence ε,q → 0 and μ → m give slab transmission 4/(4+(m k₀ d)²) in vacuum. |
| [Sheet transitions](docs/PhyslibElectromagnetism/Metamaterials/Sheets.md) | Tangential jumps paired with mean fields account for missing power for coherent incidence from both sides. Positive real port admittances and a passive response give contraction. With a purely electric sheet and identical surroundings, one-sided absorption is at most one half. |
| [Dielectric crystals](docs/PhyslibElectromagnetism/Metamaterials/Photonic.md) | For a real periodic cell with unit permeability, opposite Fourier coefficients are conjugate. Reversing the wavevector and conjugating the coefficients preserves the TE or TM eigenvalue on an inversion-closed basis. Positive material forms and a nonzero mode give nonnegative squared frequency. |
| [Diffraction gratings](docs/PhyslibElectromagnetism/Metamaterials/Grating.md) | For differentiable Fourier fields in a source-free layer, Hermitian coupling matrices give zero derivative of period-averaged normal power. A single outgoing order with purely imaginary or zero admittance carries zero normal power. This conservation law also holds at finite truncation. |
| [Transformation optics](docs/PhyslibElectromagnetism/Metamaterials/Transformation.md) | An orientation-preserving Jacobian from virtual to physical space transports constitutive tensors, phase, field energy and Poynting flux. A cylindrical cloak uses the nonsingular annulus. Uniform spherical compression by 0 < s < 1 increases positive flux density by 1/s² with unchanged integrated power. |
| [Time modulation](docs/PhyslibElectromagnetism/Metamaterials/Modulation.md) | A finite Hermitian sideband drive gives a photon balance for the normalised resonator equations. Reversing a two-path bias changes interference by a signed cross term. A particular dimensionless Kerr equilibrium factors into three real branches. |

For instance, equal positive host and inclusion permittivities satisfy
both closures at their common value. A local tensor with principal
values (2,2,−1) and μ = 1 supports the hyperbolic branch. A transparent
sheet between identical ports has zero jumps. Vacuum gives identity
material forms in the crystal and real diagonal coupling matrices in the
grating. An identity map preserves the fields and a compression s = 1/2
quadruples the core flux density. Zero modulation is a diagonal Hermitian
drive. Photon balance allows power exchange with a modulation source
when sidebands have different positive frequencies.

### Nonlinear optics, dielectrics and magnetism

For forward optical carriers use exp(i(kz − ωt)), with length in metres
and power-normalised envelopes in √W unless explicitly scaled. The
crystal exchange equations hold inside each smooth, lossless domain.
The frequencies are positive. Phase mismatch and reversal of a domain
can enter through a complex coupling. These results take the material
coefficients and evolution equations as inputs.

| Model | Results and hypotheses |
| --- | --- |
| [Three-wave mixing](docs/PhyslibElectromagnetism/Nonlinear/ThreeWave.md) | For two lower modes with frequency fractions w and 1−w of the sum mode, the depleted equations give both Manley–Rowe balances and constant total power. At perfect matching with an undepleted pump the gain is cosh²(gz). With signal power feedback 0 < R < 1 and no returning idler, growth requires and is implied by \|gz\| > arsinh √((1−R)/R). |
| [Optical Kerr effect](docs/PhyslibElectromagnetism/Nonlinear/Kerr.md) | For real phase rates the exact self- and cross-phase flow preserves amplitude. Four differentiable modes with equal incoming and outgoing frequency sums exchange power at a common photon rate. When two pump photons feed a pair, the pump contribution has multiplicity two. |
| [Nonlinear Schrödinger equation](docs/PhyslibElectromagnetism/Nonlinear/NLSE.md) | For normalised anomalous dispersion and focusing Kerr response on the real line, the sech pulse with phase z/2 satisfies both real evolution equations and preserves its intensity profile. |
| [Broadband photon balance](docs/PhyslibElectromagnetism/Nonlinear/PhotonBalance.md) | For N > 0 periodic samples, real diagonal dispersion and a real instantaneous or delayed phase response, the spectral action Σ \|Âₖ\|²/wₖ has zero derivative under the lossless finite spectral equations. Each wₖ must be nonzero. With wₖ = 1 + Ωₖ/ω₀ > 0 this measures photon flux up to a common scale. |
| [Kerr resonator](docs/PhyslibElectromagnetism/Nonlinear/Resonator.md) | With dimensionless detuning δ, unit decay, unit Kerr coefficient and real drive F, a homogeneous steady state exists at intensity I iff F² = I(1+(δ−I)²). The linearised mode with d = δ + Dm²/2 grows iff I²−(2I−d)² > 1. At m = 0 this is the negative-slope branch. |
| [Nonlinear Maxwell response](docs/PhyslibElectromagnetism/Nonlinear/NonlinearMaxwell.md) | In a stationary transverse medium let D/ε₀ = εE + χE³/(1+βE²), ε > 0 and χ, β ≥ 0. The inverse exists uniquely and the scaled displacement residual divided by ε bounds the field error. Energy follows from ∫ E dD. The local curl equations for Eₓ, Hᵧ, impressed Jₓ and constant μ give the Poynting balance along +z. |
| [Magnetic hysteresis](docs/PhyslibElectromagnetism/Nonlinear/Hysteresis.md) | A quasistatic relay of weight w > 0 A/m switches at internal fields l < u in A/m along one axis. Nested excursions restore the previous state. Work splits into stored energy and nonnegative heat, with full-cycle work 2μ₀w(u−l) J/m³. The smooth reversible tanh branch has a separate storage law. |

For example, frequency triples (2,3,5) and quartets (2,5,3,4) in THz
satisfy the respective sum rules. A zero field with zero current solves
the source-free dielectric equations. A periodic monochromatic wave
with its only nonzero coefficient at the carrier has a real nonlinear
phase rate and conserved spectral action. In a ring with δ = 2, F = √2
and D = 1, I = 2 is stable to uniform perturbations but m = 2 grows.
For a symmetric relay with thresholds ±1 A/m, a field cycling between
±2 A/m traverses both switches.

The identities concern exact equations. The [EMKit](https://github.com/TonyXTYan/EMKit)
implementation checks finite steps, spatial and spectral resolution,
material fits and binary64 arithmetic separately.

### Six field and material models

These results use real arithmetic. EMKit checks the discrete schemes and numerical errors separately.

| Model | Hypotheses and result |
| --- | --- |
| [Magnetostatics](docs/PhyslibElectromagnetism/Models/Magnetostatics.md) | At perpendicular distance h > 0 from an oriented straight current, integrate the signed Biot–Savart kernel along the segment, including μI/(4π). Two disjoint C¹ arcs on [0,1] give equal Neumann integrals when exchanged. Sum over segment pairs for closed filaments. Self-inductance requires a separate model. |
| [Materials](docs/PhyslibElectromagnetism/Models/Materials.md) | For γ ≥ 0 the oscillator poles have nonpositive real Laplace part. With positive coupling κ, differentiable P and J = ∂ₜP satisfying the oscillator equation, the loss is γJ²/κ. The smooth impulse branch with damped frequency b > 0 starts at zero with unit slope and solves the homogeneous equation. |
| [Time-domain fields](docs/PhyslibElectromagnetism/Models/FDTD.md) | For Eₓ, Hᵧ and a single oscillator with positive constant ε, μ, κ, the local Maxwell and oscillator derivatives give ∂ₜu + ∂z(EₓHᵧ) = −EₓI − γJ²/κ for impressed current density I. In a source-free nondispersive medium a differentiable profile at t − z/v travels along +z for v > 0 and ε μ v² = 1. |
| [Multilayers](docs/PhyslibElectromagnetism/Models/Multilayer.md) | In the (E, −iH) state, H is the signed impedance-scaled tangential companion. A layer with real phase and nonzero real admittance has determinant one. Real unit-determinant stacks with continuous tangential fields preserve mean normal power in the absence of sheet sources. |
| [Relativity](docs/PhyslibElectromagnetism/Models/Relativity.md) | For an observer moving at +cβ with ‖β‖ < 1, the passive boost preserves E·(cB) and E² − c²B² at one event. For uniform subluminal motion and positive simultaneous separation, the past light cone has exactly one positive travel length. |
| [Modes](docs/PhyslibElectromagnetism/Models/Modes.md) | A real unit-determinant cell gives a trace recurrence. A real Bloch phase exists iff the half trace D lies in [−1,1]. Distinct positive admittances give a quarter-wave gap. In a guide, positive frequency and speed, the separated dispersion law and a real nonzero axial wavenumber imply propagation above cutoff. |

For example, two unit circles in planes z = 0 and z = 1 m satisfy the separation
hypothesis. A stationary charge gives a travel length equal to its distance.
A uniform zero field and zero currents satisfy the coupled equations with any
positive coupling. Taking γ = ω₀ > 0 gives an underdamped oscillator. Quarter-wave
layers with normalised admittances 1 and 2 give D = −5/4.

### Electrostatics

The [Coulomb bridge](docs/PhyslibElectromagnetism/Interop/Coulomb.md) uses
`Space.basis.repr` to identify Physlib's stationary point-charge potential with
TauCeti's translated Newtonian kernel scaled by q/ε₀. For any signed charge q
at a and compactly supported C² test function f on ℝ³ it gives
∫ Δf(x) V(x) dx = −(q/ε₀) f(a). The test may be nonzero at a.
The potential at the pole has no pointwise physical interpretation.

### Charge conservation

The [Maxwell bridge](docs/PhyslibElectromagnetism/Interop/MaxwellBox.md) uses the corrected
1873 equations at rest with μ, k > 0, smooth potentials, charge density and conduction
current. In Physlib's conventions μ₀ = 4πμ and ε₀ = 1/k. The outward current through an
ordered coordinate box equals the negative integral of the time derivative of charge
density. The derivative stays inside the integral. In the example with density exp(t)
and current (−x exp(t), 0, 0), the unit cube has outward current −exp(t).

### Flux through a box

[BoxFlux](docs/PhyslibElectromagnetism/Fields/BoxFlux.md) uses Physlib's
`Space 3` and the divergence theorem from `PhyslibAlpha`. At one time in a
right-handed inertial frame, take an ordered Cartesian box with coordinates
in metres. Each pair contributes the integral on the upper face minus the
one on the lower face, both evaluated in the positive coordinate direction.

- For a C¹ electric field satisfying div E = ρ/ε₀ throughout the box, net
  outward flux in V m equals the enclosed charge in coulombs divided by the
  positive vacuum permittivity in F/m. The Maxwell specialisation derives
  this from a smooth potential and four-current satisfying `IsExtrema`.
- For a C² potential the net magnetic flux in webers is zero. There is
  no hypothesis on the current.
- For F(x) = v + k x each pair contributes k times the box volume. A
  constant field cancels. Taking F as E in V/m with k in V/m² supplies
  the explicit constant density 3kε₀ in C/m³. This example realises the
  divergence equation without assuming an entire Maxwell solution.

The ordered-box identity permits coincident opposite faces. Discontinuous
interfaces and distributional point charges require separate arguments.
See the [original survey](scout/README.md) for the existing upstream results.

### Complex waves

| Topic | Result and assumptions |
| --- | --- |
| [Finite spectra](docs/PhyslibElectromagnetism/Waves/Spectrum.md) | For N > 0 equally spaced complex samples on a periodic interval, the unnormalised negative-exponent DFT scales the squared norm by N. A diagonal transfer with modulus ≤ 1 is contractive. Pure phase preserves the norm. With amplitudes in √W and time step in seconds, the weighted sum gives energy in joules. |
| [Negative refraction](docs/PhyslibElectromagnetism/Waves/Slab.md) | In vacuum around an isotropic εᵣ = μᵣ = −1 layer at one frequency, the dispersion relations and positive normal power select opposite longitudinal wave numbers and matched TE/TM admittances for propagating modes. With source at z = 0, entrance at a and thickness d in metres, 0 < a < d gives ray crossings at 2a and 2d. Spectral reconstruction assumes opposite propagation exponents. |
| [Metasurfaces](docs/PhyslibElectromagnetism/Waves/Metasurface.md) | A real scalar aperture at normal incidence gives equal powers at opposite transverse wave numbers in rad/m. Separate TE work identities use unit incident tangential E along +y towards the sheet from z > 0 and normalised H along +x in a lossless medium. Purely reactive admittance absorbs zero time-averaged power. |
| [Second harmonic](docs/PhyslibElectromagnetism/Waves/Poling.md) | For forward carriers exp(i(kz − ωt)), differentiable collinear amplitudes normalised to intensity fractions and the lossless quadratic source equations give zero derivative of total power inside a domain. A real constant coupling in m⁻¹ with no mismatch or transport gives a sech pump and tanh harmonic from unit pump input. |

For concrete cases take a unit spectral transfer, a normally incident mode with
longitudinal components +1 and −1 in vacuum wave number units, a real binary
mask, or the phase-matched solution starting at z = 0. The norm of a spatial
spectrum alone does not measure normal power. In particular, the contraction
hypothesis may fail for evanescent transmission.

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

Lean and Mathlib are both pinned to v4.36.0. TauCeti uses the same revision as
the Quantum Optics library. MaxwellLean uses our direct Physlib dependency.
See the [licence and compatibility checks](interop/README.md). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/AgentDocs.lean --check
```

The last two commands audit imports and axioms, then compare the compiled
reference with the tracked files. Both leave the working tree untouched.

In another Lake project with the same toolchain, add the following dependency
and run `lake update PhyslibElectromagnetism`. This revision contains both
the Coulomb bridge and the scattering theorem below. Use the commit you
checked when working from a different revision.

```toml
[[require]]
name = "PhyslibElectromagnetism"
git = "https://github.com/TonyXTYan/physlib_Electromagnetism"
rev = "9c1a9d4940c6aeb9a8cbfc46aa7d07e1a2a0aa3a"
```

```lean
import PhyslibElectromagnetism

#check @PhyslibElectromagnetism.vacuumImpedance_sq
#check @PhyslibElectromagnetism.pointParticle_scalarPotential_eq_coulombPotential
#check @PhyslibElectromagnetism.integral_laplacian_mul_coulombPotential
```

To inspect only the scattering result, save the following as a Lean file
in the project and run `lake env lean` with its path.

```lean
import PhyslibElectromagnetism.Volume.Ports

#check PhyslibElectromagnetism.Ports.passive_iff
#print axioms PhyslibElectromagnetism.Ports.passive_iff
```

### Source and generated files

| Path | What belongs here |
| --- | --- |
| `PhyslibElectromagnetism/` | Declarations, proofs and their docstrings. Import every module directly in the [library root](PhyslibElectromagnetism.lean). |
| [docs/](docs/README.md) | Generated statements and declaration index. The [generator](scripts/AgentDocs.lean) reads the compiled library. |
| [scout/](scout/README.md) | Survey of upstream work at the shared pin. Its inventory is independent of the local reference. |
| [interop/](interop/README.md) | External proof catalogue, compatibility checks and optional combined project. |
| `scripts/` | Axiom audit, reference generator and [website tools](scripts/docs_site.py). |

After editing statements, docstrings or imports, run `lake build` and
`lake env lean --run scripts/AgentDocs.lean` without `--check`. Review
`git status --short docs/` for new, modified and removed pages, then commit the
generated changes with their Lean sources. The axiom audit includes private
helpers, so its count can exceed the number of public entries in the index.

The [build](.github/workflows/build.yml) checks the library, axioms, external proof catalogue,
TauCeti and MaxwellLean imports, and generated reference.
The [website workflow](.github/workflows/docs-site.yml) builds the HTML documentation and
deploys from `main` when GitHub Pages is enabled with GitHub Actions as its source.

## Related projects

[EMKit](https://github.com/TonyXTYan/EMKit) is the companion teaching and simulation project.
The [related libraries survey](scout/other-libraries.md) covers relativity, quantum optics,
quantum mechanics, cold atoms, statistical mechanics and independent formal work.

See [AGENTS.md](AGENTS.md) for development and [LICENSE](LICENSE) for Apache 2.0.
