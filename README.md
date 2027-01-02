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
| Trace the Einstein–Maxwell proof | [Electromagnetism in curved spacetime](#electromagnetism-in-curved-spacetime) |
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
theorem. The examples in the first table use right-handed Cartesian axes and SI units.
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

### Boundary values and induction

* [Dirichlet data](docs/PhyslibElectromagnetism/Models/Dirichlet.md) determine
  the initial displacement of a planar dielectric stack with prescribed
  interface charges. For the square-grid Poisson stencil, a positive
  comparison function converts an absolute residual bound δ in volts to
  an error bound δ(1 + x(N−x)/2) at column x between 0 and N. The same
  argument gives uniqueness at zero residual. Existence is separate.
* [Coupled coils](docs/PhyslibElectromagnetism/Models/Induction.md) use the
  negative rate of flux linkage, positive self-inductances and signed
  reciprocal mutual inductance. Strictly subcritical coupling gives
  positive magnetic energy. The midpoint circuit equations split work
  exactly between Joule heat and change in magnetic energy.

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

### Electromagnetism in curved spacetime

Start with [Kerr–Newman in advanced coordinates](docs/PhyslibElectromagnetism/Curved/Horizon.md) for a
chart through the horizons, or [Boyer–Lindquist coordinates](docs/PhyslibElectromagnetism/Curved/KerrNewman.md)
for the exterior and the regions between and inside the horizons.
For any mass M, rotation parameter a and charge Q, Lean verifies both
source-free Maxwell equations and all sixteen components of G = 8πT(dA).
The same solution makes the first variations in the potential, inverse
metric and connection vanish. The Boyer–Lindquist chart is (t,r,u,φ) with
u = cos θ. Write Σ = r² + a²u² and Δ = r² + a² − 2Mr + Q². Then

```text
A = −Qr/Σ (dt − a(1−u²)dφ).
```

The Boyer–Lindquist calculation requires Σ ≠ 0, Δ ≠ 0 and 1−u² ≠ 0. Physically −1 < u < 1.
Neither the sign of Δ nor subextremality is prescribed. The proof
exhibits a regular point for every parameter triple. As a check between
horizons, M = 2, a = Q = 1, r = 2, u = 0 gives Gₜφ = 8πTₜφ = −3/64.

The [advanced chart](docs/PhyslibElectromagnetism/Curved/Ingoing.md) uses (v,r,u,ψ) and requires only Σ ≠ 0
and 1−u² ≠ 0. Replace dt and dφ in A by dv and dψ. On the overlap,
dv = dt + (r²+a²)dr/Δ and dψ = dφ + a dr/Δ. The [pullback](docs/PhyslibElectromagnetism/Curved/Overlap.md)
recovers the original metric and two-form, with an extra −Qr dr/Δ in A.
The [integrated coordinate shifts](docs/PhyslibElectromagnetism/Curved/AdvancedCoordinates.md)
have the required Jacobian and give a gauge primitive on each overlap interval.
The radial shifts agree with [GRKit](https://github.com/TonyXTYan/GRKit/blob/0a15a86/crates/grkit-metric/src/kerr_schild.rs)
after adding r to Kerr–Schild time. At M = 3, a = Q = 2, r = 4, u = 0,
Δ vanishes and Gᵣψ = 8πTᵣψ = 1/32. Both charts exclude Σ = 0 and
the axes. The extension below treats the horizons and axes separately. A
distributional source at the singularity remains open.

We use G = c = 1, Gaussian charge, signature (−,+,+,+), orientation
(t,x¹,x²,x³) and Fᵢ₀ = Eᵢ in a local inertial frame. With w = √(−det g),
the electrovacuum action density is w(R − 2Λ − FᵢⱼFⁱʲ)/(16π).
The coordinate conventions and sparse calculation follow
[EMKit’s field](https://github.com/TonyXTYan/EMKit/blob/69ef03b/js/maxwell.js),
[GRKit’s curvature check](https://github.com/TonyXTYan/GRKit/blob/0a15a86/oracle/cas/checks/curvature.py)
and [GRKit’s geodesics](https://github.com/TonyXTYan/GRKit/blob/0a15a86/lean/GRKitChecks/Kerr.lean).
We import Physlib’s [coordinate metric](https://github.com/TonyXTYan/physlib/tree/9e41c325/PhyslibAlpha/Relativity/General/CoordinateMetric)
and [spherical curvature](https://github.com/TonyXTYan/physlib/blob/9e41c325/PhyslibAlpha/Relativity/General/Metrics/Spherical/ReissnerNordstromDeSitter.lean)
directly. The continuum theorems concern real-valued fields. The kits have
separate numerical tests.

#### From the action to the field equations

1. [Fields](docs/PhyslibElectromagnetism/Curved/Basic.md) and [variation](docs/PhyslibElectromagnetism/Curved/Variation.md) give gauge invariance and d²A = 0 for C² potentials. Including a source wJⁱAᵢ, [stationarity](docs/PhyslibElectromagnetism/Curved/Action.md) under smooth component tests of compact support in an open chart is equivalent to ∂ᵢ(wFⁱʲ) = −4πwJʲ. This uses continuous w, inverse metric and weighted current, C¹ field density and the stated symmetries. The [dual](docs/PhyslibElectromagnetism/Curved/Dual.md) gives d⋆F.
2. [Hilbert stress](docs/PhyslibElectromagnetism/Curved/Hilbert.md) follows by differentiating the source-free Maxwell density along v ⊗ v. [Metric work](docs/PhyslibElectromagnetism/Curved/MetricWork.md) extends this to every symmetric direction by polarisation. [Metric density](docs/PhyslibElectromagnetism/Curved/MetricDensity.md) computes the full determinant derivative and the compatibility identity for wgⁱʲ.
3. [Palatini variation](docs/PhyslibElectromagnetism/Curved/Palatini.md) differentiates Ricci and gives a total divergence at a Levi-Civita background. [Einstein–Hilbert variation](docs/PhyslibElectromagnetism/Curved/EinsteinHilbert.md) gives the volume, curvature and cosmological terms. [Compact differentiation](docs/PhyslibElectromagnetism/Curved/CompactVariation.md) and [chart regularity](docs/PhyslibElectromagnetism/Curved/ActionRegularity.md) justify differentiating under the integral and integrate the divergence to zero.
4. [The coupled action](docs/PhyslibElectromagnetism/Curved/CoupledAction.md) is stationary under compactly supported smooth inverse-metric tests and C¹ connection perturbations **iff G + Λg = 8πT**. This first-order formulation fixes the two-form and evaluates the derivative at the Levi-Civita connection. It requires an open patch, C² metric, negative inverse determinant and continuous skew field.
5. For an [actual family of metrics](docs/PhyslibElectromagnetism/Curved/MetricFamily.md), the induced Levi-Civita variation follows from joint C² regularity of the connection. Jointly C³ metric and C² inverse components suffice. The [metric action](docs/PhyslibElectromagnetism/Curved/MetricAction.md) gives the full first variation and stationarity at a solution for compactly supported C¹ induced connection changes, with the stated common domain and continuity hypotheses for differentiating the integral.
6. [Independent connection variations](docs/PhyslibElectromagnetism/Curved/ConnectionAction.md) also work
   at a general C¹ connection. The
   [algebraic equations](docs/PhyslibElectromagnetism/Curved/Projective.md) and
   [joint stationarity theorem](docs/PhyslibElectromagnetism/Curved/ProjectiveAction.md) give exactly
   Einstein’s equation and Γᵏᵢⱼ = {ᵏᵢⱼ} + δᵏⱼ Vᵢ, where the braces denote Levi-Civita. The one-form V adds
   dV to Ricci and leaves the action invariant. A concrete shift changes Ricci. Torsion-free connections
   with torsion-free tests give uniqueness. Under unrestricted tests either metric compatibility or zero
   torsion trace also selects Levi-Civita.

#### Exact solutions

- In [Kerr–Newman](docs/PhyslibElectromagnetism/Curved/Rotating.md), differentiating the potential gives the field and both Maxwell equations. [Rotating stress](docs/PhyslibElectromagnetism/Curved/RotatingStress.md) computes the metric inverse, trace and source. The [connection and Ricci calculation](docs/PhyslibElectromagnetism/Curved/Connection.md) independently differentiates the metric and checks the 64 Christoffel coefficients. The [combined theorem](docs/PhyslibElectromagnetism/Curved/KerrNewman.md) proves both stationarity results at Λ = 0 and includes Ricci-flat Kerr at Q = 0.
- In the advanced chart the [first-derivative rules](docs/PhyslibElectromagnetism/Curved/ChartJet.md) also
  check the [connection](docs/PhyslibElectromagnetism/Curved/IngoingGamma.md) and
  [curvature](docs/PhyslibElectromagnetism/Curved/IngoingConnection.md) directly at Δ = 0. The
  [Maxwell calculation](docs/PhyslibElectromagnetism/Curved/IngoingStress.md) proves equality of the flux
  densities on a neighbourhood with a regular reference field.
  [Horizon results](docs/PhyslibElectromagnetism/Curved/Horizon.md) include both stationary actions, the
  connection classification and the field equations on the horizon.
  [Horizon geometry](docs/PhyslibElectromagnetism/Curved/HorizonGeometry.md) gives the signed surface
  gravity (r−M)/(r²+a²) of ∂ᵥ + a/(r²+a²) ∂ψ at a root, including double roots. For a nonzero horizon
  radius the metric area integral over one azimuthal period gives 4π(r²+a²). The Smarr relation and first
  law with J = Ma hold within this family, with differentiable parameter paths for the first law.
- In [Reissner–Nordström](docs/PhyslibElectromagnetism/Curved/EinsteinMaxwell.md), A = −Q/r dt and f = 1 − 2M/r + Q²/r² − Λr²/3 solve both Maxwell equations and G + Λg = 8πT for arbitrary Λ. This spherical chart requires r ≠ 0, f ≠ 0 and sin θ ≠ 0. [Radial fields](docs/PhyslibElectromagnetism/Curved/Radial.md) derive Fᵣₜ = Q/r² and the volume. [Source](docs/PhyslibElectromagnetism/Curved/Source.md) identifies the metric derivative with the Einstein tensor at Λ = 0.

#### Extending the rotating solution

For M > 0 and 0 < a² + Q² < M², the two positive roots are simple. At either root h use
r = h + UV and a co-rotating angle. On V ≠ 0 the advanced time is
(h² + a²) log|V|/(h−M). The [signed maps](docs/PhyslibElectromagnetism/Curved/SignedCharts.md)
are analytic on both components. Their [Jacobians](docs/PhyslibElectromagnetism/Curved/Crossing.md)
recover the advanced metric and potential after adding d(Qh log|V|/(h−M)) to the pulled-back
potential. The [bifurcation metric](docs/PhyslibElectromagnetism/Curved/Bifurcation.md)
has determinant −((h²+a²)/(h−M))²Σ² even at U = V = 0, away from the axes and ring.

**Fields on the bifurcation sphere.** Both [vacuum Maxwell equations](docs/PhyslibElectromagnetism/Curved/HorizonMaxwell.md)
hold in (V,U,u,φ), including U = V = 0, for Σ(1−u²) ≠ 0. The proof differentiates a second
local potential, lowers its complementary density with the extended metric and recovers the flux
using the inverse matrix and positive volume. The Jacobian changes sign between the two roots.

The [angular transition](docs/PhyslibElectromagnetism/Curved/AxisTransition.md) uses
X + iY = √(1−u²) exp(iφ) in either open hemisphere. The [metric and potential](docs/PhyslibElectromagnetism/Curved/AxisOverlap.md)
agree on all tangent vectors. The [disk determinant](docs/PhyslibElectromagnetism/Curved/AxisDeterminant.md)
is the above determinant divided by u². The [Faraday tensors](docs/PhyslibElectromagnetism/Curved/FieldMatching.md)
agree under the actual advanced and angular Jacobians. The [polar equations](docs/PhyslibElectromagnetism/Curved/CapMaxwell.md)
cover both disk centres for Σ ≠ 0. At each pole of the bifurcation sphere,
F(V,U) = −Q(h²−a²)/((h−M)(h²+a²)) in the order V,U. Direct verification of Einstein's equation
in the bifurcation and polar coordinates remains open.

**The two simple horizons.** The [gluing](docs/PhyslibElectromagnetism/Curved/Tower.md) identifies the strip between the
roots at the same integer level for V > 0 and at the next for V < 0. The
[periodic projection](docs/PhyslibElectromagnetism/Curved/Projection.md) descends to the
[spherical quotient](docs/PhyslibElectromagnetism/Curved/SphericalTower.md), which is Hausdorff,
second countable and [locally four-dimensional](docs/PhyslibElectromagnetism/Curved/SphericalAtlas.md).
For a ≠ 0 it is [path connected](docs/PhyslibElectromagnetism/Curved/SphericalPaths.md).
The off-equatorial [principal null rays](docs/PhyslibElectromagnetism/Curved/Principal.md)
with 0 < |u| < 1 run through both horizons and r = 0 for every real affine parameter r.

For Q ≠ 0 the [Ricci contraction](docs/PhyslibElectromagnetism/Curved/RingSingularity.md)
RᵢⱼRⁱʲ = 4Q⁴/Σ⁴ diverges at the ring. With a finite limiting value of the continued scalar,
a new endpoint in any Hausdorff extension must [escape](docs/PhyslibElectromagnetism/Curved/Escape.md)
every bound on the level and |U|, |V| in the chart of the nearer root.
The [radial estimates](docs/PhyslibElectromagnetism/Curved/RadialEnd.md) and
[horizon rate bounds](docs/PhyslibElectromagnetism/Curved/RateControl.md) rule out
[such escape](docs/PhyslibElectromagnetism/Curved/NoEscape.md) at finite affine time for
the specified timelike trajectories, including critical horizon momenta.

[Canonical continuation](docs/PhyslibElectromagnetism/Curved/DenseOrbit.md) requires the
relevant Hamilton equations on a dense set of ordinary chart times near the endpoint.
The radius, radial momentum, Carter quantity and signed coordinates must extend with continuous
first derivatives as specified there. The clock 1/Σ is continuous and the signed coordinates
obey the integrated time relation. The [maximality criterion](docs/PhyslibElectromagnetism/Curved/Maximality.md)
makes an open embedding into a connected Hausdorff target surjective if the Ricci contraction
extends continuously and nearby points can be joined in two legs whose
interior lifts satisfy those conditions with positive mass-shell parameter. Deriving this
compatibility for arbitrary C² isometric extensions remains open.

**The double horizon.** For M > 0 and M² = a² + Q² the
[extremal shifts](docs/PhyslibElectromagnetism/Curved/ExtremeShift.md) include
r∗ = r + 2M log|r−M| − (M²+a²)/(r−M). Time and azimuth reversal uses the opposite
charge label in the second chart. On r ≠ M away from the axes and ring,
[the metric and two-form agree](docs/PhyslibElectromagnetism/Curved/ExtremeOverlap.md)
and the potentials differ by an exact form. The [spherical tower](docs/PhyslibElectromagnetism/Curved/ExtremeTower.md)
has disjoint future and past horizon copies, is Hausdorff and second countable and has
[four-dimensional topological charts](docs/PhyslibElectromagnetism/Curved/ExtremeAtlas.md).
For a ≠ 0 it is [path connected](docs/PhyslibElectromagnetism/Curved/ExtremePaths.md).
Smooth global tensor descent and extremal maximality remain open.

#### Charged matter, waves and plasma

| Question | Proof and assumptions |
| --- | --- |
| How does a charged particle move? | [Minimal coupling](docs/PhyslibElectromagnetism/Curved/Charged.md) gives the Lorentz equation, constant norm, cyclic momenta and Hamiltonian for a test particle. [Separation](docs/PhyslibElectromagnetism/Curved/Orbits.md) gives the charged radial shift −qQr and Carter conservation along Kerr–Newman Hamiltonian flow. |
| How does radiation affect the particle? | In flat spacetime [retarded fields](docs/PhyslibElectromagnetism/Curved/Retarded.md) give a locally unique differentiable retarded time for a C¹ worldline at positive null radius in the instantaneous rest frame. Differentiating the Liénard–Wiechert potential with the given velocity and acceleration data yields the fields, Larmor flux and laboratory power. [Radiation reaction](docs/PhyslibElectromagnetism/Curved/RadiationReaction.md) assumes the outgoing four-momentum rate and dressed momentum mu − χa. At nonzero acceleration, balance fixes χ = 2q²/3. With this coefficient balance is equivalent to the Lorentz–Abraham–Dirac equation. The side-flux limit below gives a separate route to this equation. |
| How does a wave become a ray? | [Geometric optics](docs/PhyslibElectromagnetism/Curved/GeometricOptics.md) expands the exact Maxwell residual for a smooth oscillating potential. A nonzero leading field and vanishing high-frequency residual at every phase give a transverse null wave. On such a neighbourhood with smooth metric and inverse the rays obey Hamilton’s equations, polarisation transports modulo longitudinal gauge and photon current is conserved. |
| How much power does a black hole absorb? | The [dipole](docs/PhyslibElectromagnetism/Curved/Scattering.md), [Legendre recurrence](docs/PhyslibElectromagnetism/Curved/Angular.md) and [multipoles](docs/PhyslibElectromagnetism/Curved/Multipole.md) give the radial spin-one equation for all positive degrees of odd axisymmetric modes. With positive Schwarzschild mass and frequency and non-node Maxwell samples at each exterior radius, [power limits](docs/PhyslibElectromagnetism/Curved/WaveLimits.md) exist at infinity. Zero outward horizon power gives transmitted power I − R, strictly positive for a nontrivial solution. The scattering construction below supplies solutions directly from the incident amplitudes. |
| What evolves on a spatial slice? | [Evolution](docs/PhyslibElectromagnetism/Curved/Evolution.md) derives the 3+1 equations and propagates both constraints under smoothness and continuity. [Plasma](docs/PhyslibElectromagnetism/Curved/Plasma.md) treats force-free currents, magnetic dominance, ideal conductivity and induction. [Ideal fluid stress](docs/PhyslibElectromagnetism/Curved/Fluid.md) gives magnetic pressure and tension in a comoving orthonormal frame. |
| How does the electromagnetic field drive the fluid? | [Balance](docs/PhyslibElectromagnetism/Curved/Balance.md) and [coupling](docs/PhyslibElectromagnetism/Curved/Coupling.md) express local stress exchange in all four coordinates, including metric derivatives. For a regular metric, stationary Maxwell action, C² potential, unit timelike fluid velocity and ideal conductivity, [magnetofluid dynamics](docs/PhyslibElectromagnetism/Curved/Magnetofluid.md) relates total stress conservation to the comoving energy and forced Euler equations. With independently conserved baryon number, a gamma-law equation of state and positive p and n, [adiabatic evolution](docs/PhyslibElectromagnetism/Curved/Adiabatic.md) gives pressure evolution and transports log p − γ log n. A perfect fluid stress law and total conservation are physical inputs. The weak results below treat a separate class of shocks. |
| When does the discretisation converge? | [Numerics](docs/PhyslibElectromagnetism/Curved/Numerics.md) links static diagonal metric samples to a weighted staggered scheme using [Yee energy](docs/PhyslibElectromagnetism/Volume/Yee.md). Under adjoint curls, a uniform strict Courant bound, bounded times, initial order p > 0 and local increment order p+1, both weighted field errors vanish on refining grids. A single mode has a proved second-order time error. The general estimate requires spatial consistency as an input. |

#### Singular limits and weak solutions

**Charged particles.** [World-tube flux](docs/PhyslibElectromagnetism/Curved/WorldTube.md) integrates the
retarded Maxwell stress in a rest basis across the side of a tube of retarded radius R. The Coulomb
exterior energy q²/(2R) supplies the mass subtraction. For proper-time motion with continuous acceleration
nearby and jerk at τ, take cuts τ+LR and τ+UR with L < U. The
[finite force](docs/PhyslibElectromagnetism/Curved/FinitePart.md) is −q²(L+U)ȧ/4 − (2q²/3)(a·a)u. For
nonzero charge and acceleration, orthogonality fixes L+U = −8/3. This yields Lorentz–Abraham–Dirac
dynamics for that prescription. It assumes the Liénard–Wiechert potential, omits end caps and excludes
curved-spacetime tails. In [rectilinear motion](docs/PhyslibElectromagnetism/Curved/Runaway.md), positive
mass and nonzero charge admit a zero-field runaway. For positive charge and a prescribed continuous pulse
max(0,τ(T−τ)), T > 0, future boundedness forces acceleration before the pulse.

**Static charge in Schwarzschild.** For M > 0 and a point charge q at b > 2M, the
[Copson field](docs/PhyslibElectromagnetism/Curved/CopsonMaxwell.md) satisfies both vacuum Maxwell
laws off the source on the regular chart. The [flux integral](docs/PhyslibElectromagnetism/Curved/CopsonCharge.md)
and zero enclosed charge on one sphere between the horizon and b fix the Linet correction.
A [Green identity](docs/PhyslibElectromagnetism/Curved/ElectrostaticUniqueness.md) gives
[uniqueness](docs/PhyslibElectromagnetism/Curved/LinetUniqueness.md) among regular axisymmetric
vacuum additions with continuous flux derivatives, constant horizon trace and zero trace at infinity
in angular L². [Symmetric splitting](docs/PhyslibElectromagnetism/Curved/SmithWill.md) along the
axis at areal radii b ± s gives the outward local force q²M/b³ for q ≠ 0. Differentiating the
regular self-energy q²M/(2b²) gives the same result.

An independent [angular subtraction](docs/PhyslibElectromagnetism/Curved/AngularSubtraction.md)
uses chord distance s = √(2−2cos θ) on r = b. The leading 1/s term contributes the same
coefficient to every degree. Subtracting that derived coefficient inside the
[Legendre sum](docs/PhyslibElectromagnetism/Curved/CopsonModes.md) gives ordinary convergence
to q²M/b³ in degree order under the same neutrality condition.

In the [curved reaction model](docs/PhyslibElectromagnetism/Curved/SelfForce.md) the projected jerk
and Ricci terms vanish on the static worldline. The [history integral](docs/PhyslibElectromagnetism/Curved/StaticHistory.md)
then gives the same force if differentiation is dominated and its potential per unit charge locally
represents this regular static vacuum correction up to a C² gauge. Identifying the infinite-past
retarded history with that correction remains open.

**Retarded fields and motion.** For each ℓ ≥ 1 the
[Schwarzschild spin-one kernel](docs/PhyslibElectromagnetism/Curved/SchwarzschildGreen.md)
uses the inverse tortoise map and a convergent [Volterra series](docs/PhyslibElectromagnetism/Curved/NullSeries.md).
It vanishes before arrival and has [unit weak impulse](docs/PhyslibElectromagnetism/Curved/NullSource.md)
for the reduced radial equation with source measure dt dr∗. Its axial
[Maxwell potential](docs/PhyslibElectromagnetism/Curved/NullMaxwell.md) satisfies both
four-dimensional vacuum equations strictly inside the cone with sin θ > 0.

On a finite source interval with increasing null clocks and positive rates at the event,
the [moving multipole](docs/PhyslibElectromagnetism/Curved/MovingMultipole.md) has a calculable
derivative jump. Removing the direct term leaves a differentiable history integral. The
[axial dipole](docs/PhyslibElectromagnetism/Curved/MovingAxial.md) uses the projected point current.
For outward radial motion, q > 0 and positive azimuthal rate at a regular latitude, the
[short-history contribution](docs/PhyslibElectromagnetism/Curved/MovingTail.md) to the radial
force is strictly positive for sufficiently short histories. A full vector Green function,
four-dimensional singular-field subtraction and the summed moving self-force remain open.

**Scattering.** For M > 0, ω > 0 and positive angular degree ℓ, the
[phase rotation](docs/PhyslibElectromagnetism/Curved/Interaction.md) removes the Schwarzschild radial
pole. [Picard iteration](docs/PhyslibElectromagnetism/Curved/RadialFlow.md) on finitely many subintervals
and [reconstruction](docs/PhyslibElectromagnetism/Curved/Reconstruction.md) give exterior radial solutions
with both [endpoint traces](docs/PhyslibElectromagnetism/Curved/BoundaryData.md). Arbitrary complex
incoming amplitudes at the two ends determine a
[unique radial state](docs/PhyslibElectromagnetism/Curved/ScatteringState.md) on r > 2M. The
[scattering matrix](docs/PhyslibElectromagnetism/Curved/ScatteringMatrix.md) conserves power and has
reciprocal transmission. [Real superposition](docs/PhyslibElectromagnetism/Curved/HarmonicWave.md) solves
both Maxwell laws for odd axisymmetric modes on the regular exterior with sin θ > 0. For unit incidence
from infinity and no outward wave from the horizon,
[transmitted power](docs/PhyslibElectromagnetism/Curved/SchwarzschildWaves.md) is at least
2/(1+exp(ℓ(ℓ+1)/(2Mω))). The resulting electric field is nonzero somewhere on every exterior sphere for
some phase.

[Vector harmonics](docs/PhyslibElectromagnetism/Curved/VectorHarmonic.md) and
[duality](docs/PhyslibElectromagnetism/Curved/PolarisedScattering.md) extend this to both parities,
all orders 0 ≤ m ≤ ℓ and both real azimuthal phases when m > 0. For a countable list of such
positive-frequency channels, the [two-ended map](docs/PhyslibElectromagnetism/Curved/ChannelSpace.md)
is unitary in the ℓ² norm of radial amplitudes. [Infinite packets](docs/PhyslibElectromagnetism/Curved/InfiniteWaves.md)
with normally convergent fields and first derivatives solve both Maxwell laws and can be chosen
nonzero on a prescribed exterior sphere. [Approximation](docs/PhyslibElectromagnetism/Curved/PacketDensity.md)
preserves any prescribed finite set of amplitudes and converges in both incident and outgoing
norms.

[Scalar spherical harmonics](docs/PhyslibElectromagnetism/Curved/SphericalBasis.md) give
reconstruction and Parseval in L² with measure du dφ/(2π), m ∈ ℤ and ℓ ≥ |m|.
For any measure on ω > 0, [spectral scattering](docs/PhyslibElectromagnetism/Curved/AllChannels.md)
is unitary on the ℓ² sum of two-ended L² amplitudes over all radiative channels and both parities.
The graph has a [Maxwell realisation](docs/PhyslibElectromagnetism/Curved/SpectralProfiles.md)
almost everywhere in frequency. At each fixed degree the travelling amplitudes
[converge in L²](docs/PhyslibElectromagnetism/Curved/SpectralLimit.md) at both radial ends
for data supported in ω ≥ b > 0. The time-domain wave operators for general finite-energy
Maxwell Cauchy data remain open.

**Rotating horizons.** For a regular transmitted helical Maxwell mode, positivity of
[horizon flux](docs/PhyslibElectromagnetism/Curved/HorizonFlux.md) in the co-rotating frame and
the [detuning identity](docs/PhyslibElectromagnetism/Curved/Superradiance.md) give the extraction
criterion. [Shell conservation](docs/PhyslibElectromagnetism/Curved/ShellTransport.md) requires
integrable currents and derivatives with no polar leakage. Given limiting L² field envelopes,
[outgoing power exceeds incoming power](docs/PhyslibElectromagnetism/Curved/FarAmplification.md)
exactly when 0 < ω < mΩₕ, Ωₕ = a/(h²+a²). This assumes a nonzero transverse horizon field
somewhere off the axis. Existence of such rotating modes and their asymptotic traces remains open.

**Planar shocks.** The [weak conservation law](docs/PhyslibElectromagnetism/Curved/Shock.md) for planar
constant states in a moving box gives the Rankine–Hugoniot conditions and the oriented entropy inequality.
In a shock rest frame,
[perpendicular ideal magnetofluid jumps](docs/PhyslibElectromagnetism/Curved/MagneticShock.md) conserve
baryons, normal stress flux and tangential electric field. For nonzero baryon flux the proof gives the
Taub adiabat with total pressure and enthalpy, and continuity of b/n, with b the signed comoving magnetic
field. A [γ = 2 family](docs/PhyslibElectromagnetism/Curved/ShockFamily.md) with (b/n)²/(8π) < 15/32 has
velocities 15/17 and 3/5, positive thermal pressures and increasing entropy. Reversing it conserves the
currents but violates the entropy condition. A tangential magnetic jump allows a sheet current. These
local orthonormal-frame results leave general curved shocks and well-posedness of the coupled evolution
open.

**Inhomogeneous magnetofluids.** In the local rest frame take any magnetic field and
adiabatic bulk modulus strictly between zero and the fluid enthalpy density. The
[linearised currents](docs/PhyslibElectromagnetism/Curved/MHDVariation.md) give a
[symmetric principal system](docs/PhyslibElectromagnetism/Curved/MHDSymmetry.md).
For every unit normal the divergence constraint selects
[seven physical modes](docs/PhyslibElectromagnetism/Curved/MHDSpectrum.md) orthonormal in
the physical energy with strictly subluminal speeds. Their [plane evolution](docs/PhyslibElectromagnetism/Curved/MHDPropagation.md)
has finite dependence. The [coupled principal equations](docs/PhyslibElectromagnetism/Curved/MHDCoupled.md)
separate these modes from light-speed gravitational modes in harmonic gauge. The coefficients
are frozen for these results.

In flat spacetime the nonlinear [transverse system](docs/PhyslibElectromagnetism/Curved/FastSpeeds.md)
uses γ = 2, constant p/n² > 0 and constant signed b/n. With one Riemann invariant constant
and the other C¹ with bounded slope there is a [unique forward classical evolution](docs/PhyslibElectromagnetism/Curved/FastUniqueness.md)
on the stated time strip, with an L² stability estimate in light cones. For C² simple data
a [uniformly local H² bound](docs/PhyslibElectromagnetism/Curved/FastSobolev.md) on the initial
characteristic speed controls the lifespan. The [propagation estimate](docs/PhyslibElectromagnetism/Curved/FastEstimate.md)
tracks this norm on moving intervals. A [smooth compression](docs/PhyslibElectromagnetism/Curved/FastBreaking.md)
breaks at t = 1. General rough Sobolev data and the spatially varying nonlinear
Einstein–GRMHD initial value problem remain open.

**Expanding magnetofluids.** In axisymmetric Bianchi I use proper time, scale factors A,A,D,
Λ = 0, unit baryon rest mass, comoving neutral matter, p = (γ−1)U and an axial field with
Fₓᵧ = A²B. Assume A,D,n,U > 0. The [coupled equations](docs/PhyslibElectromagnetism/Curved/BianchiSolution.md)
are equivalent to a seven-variable nonlinear evolution with the Hamiltonian constraint at one
time. A single potential m x dy supplies the magnetic field, with constant m = A²B.
The [local flow](docs/PhyslibElectromagnetism/Curved/BianchiFlow.md) is unique. For γ ≥ 1
and initially positive total expansion θ = 2H + K, the
[future flow](docs/PhyslibElectromagnetism/Curved/BianchiFuture.md) exists for all future proper
times, preserves the constraint and is Lipschitz on bounded initial sets over finite time intervals.
The [volume](docs/PhyslibElectromagnetism/Curved/BianchiDecay.md) grows without bound.
The [late-time limits](docs/PhyslibElectromagnetism/Curved/BianchiIsotropy.md) are H/θ,K/θ → 1/3
and B/θ → 0. These proofs use spatial homogeneity. Geodesic completeness and well-posedness
for general spatially varying GRMHD remain open.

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
