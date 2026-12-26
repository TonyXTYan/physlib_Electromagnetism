# Physlib field guide

[Survey overview](README.md) · [Compiled index](physlib.tsv) · [Other libraries](other-libraries.md)

## What the Physlib pin already provides

The [fork at `9e41c325`](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3)
contains 36 Lean files under [Physlib/Electromagnetism][core] and two under
[PhyslibAlpha/Electromagnetism][alpha]. One of the 36 is a stub.
The [Lake configuration][lake] declares PhyslibAlpha separately.
Import an Alpha module explicitly when using its results.

### Potentials, fields and dynamics

For the usual differential laws, import
`Physlib.Electromagnetism.ThreeDimension.MaxwellEquations`. The namespace is
`Electromagnetism.ThreeDimension`. The field constructors and most of their lemmas live
in `Electromagnetism.ElectromagneticPotential`.

| Question | What to reuse | Conditions and conventions |
| --- | --- | --- |
| Which constants? | [`FreeSpace`][free] and `FreeSpace.c_sq` give c² = 1/(ε₀ μ₀). [`ChargeUnit`][charge] supplies `coulombs` and `elementaryCharge`. | `FreeSpace` requires positive ε₀ and μ₀. The older [`EMSystem`][basic] stores two reals without those proofs. Pass `𝓕.c` explicitly to field accessors that default to 1. |
| How to construct fields? | [`ofPotentials`, `ofStaticPotentials`][potential] and the single-potential constructors. [`electricField_eq_3D` and `magneticField_eq_3D`][three] give E = −grad φ − ∂ₜA and B = curl A. | For the converse, `ofElectromagneticField` uses radial integrals. [Recovery of E][electric] assumes C¹ E, C² B, div B = 0 and Faraday's law. [Recovery of B][magnetic] needs C¹ spatial slices and div B = 0. |
| How do tensors relate to vectors? | [`toFieldStrength`][strength] gives the antisymmetric contravariant tensor and its Lorentz transformation. [`magneticField_eq_magneticFieldMatrix`][magnetic] converts the magnetic matrix M to a 3-vector. | With a differentiable potential, `B[i] = −M[i+1,i+2]` in cyclic indices. In general dimension use the antisymmetric matrix. |
| Which transformations are proved? | [`toFieldStrength_gaugeTransform`][gauge] proves gauge invariance. [`Boosts`][boosts] gives longitudinal and transverse x-boost laws, the case where B vanishes in the rest frame and a transverse quadratic invariant. | Gauge invariance takes a differentiable potential and C² gauge function. The boost lemmas require a subluminal boost and use transformed spacetime arguments. |
| What supplies the equations of motion? | [`kineticTerm`][kinetic], [`lagrangian`, `gradLagrangian`][lagrangian] and [`IsExtrema`][extrema]. Extremality means the variational gradient vanishes. The file proves the tensor and Gauss–Ampère formulations equivalent to this condition under smoothness, along with Lorentz covariance and sourced component wave equations for E and M. | The actual kinetic term includes 1/μ₀ despite a stale comment about setting μ₀ = 1. The [canonical Hamiltonian][hamiltonian] includes potential and current terms in addition to the quadratic field energy. |

The [four Maxwell theorems][maxwell] are pointwise in free space. All four use a smooth
potential V. Only the two sourced laws also require a smooth four-current J₄ and
`ElectromagneticPotential.IsExtrema 𝓕 V J₄`.

| Lean theorem | Conclusion | Extra assumptions |
| --- | --- | --- |
| `gaussLawElectric` | div E = ρ/ε₀ | Sourced |
| `ampereLaw` | curl B = μ₀ J + μ₀ ε₀ ∂ₜE | Sourced |
| `gaussLawMagnetic` | div B = 0 | None |
| `faradayLaw` | curl E = −∂ₜB | None |

### Explicit solutions and singular sources

- [`constantEB_isExtrema`][constant] gives a vacuum solution for constant E and an
  antisymmetric magnetic matrix. [`harmonicWaveX`][harmonic] uses phase
  `k c t − k x₀ + φᵢ` with transverse cosine amplitudes. Choose `d = 2` for three
  spatial dimensions. `harmonicWaveX_isExtrema` and `harmonicWaveX_isPlaneWave`
  assume `k ≠ 0`. The normalised polarisation ellipse also requires every transverse
  amplitude to be nonzero, which rules out using it directly for an axis-aligned linear wave.
- [`IsPlaneWave`][plane] describes travelling profiles along any direction. Its two
  cross-product relations allow additive constants. The magnetic-from-electric direction
  needs C² regularity. The converse uses a smooth vacuum solution. Removing a constant
  requires a further normalisation or an explicit solution.
- [`DistElectromagneticPotential`][dist] provides an ordinary distribution constructor.
  The richer [`TempDistElectromagneticPotential`][tempered] API supplies fields and
  [distributional equations][tdextrema]. In particular, `ofStaticScalarPotentialFunction`
  returns zero if `Space.IsDistBounded` fails. Establish the bound before using that constructor.
- [One-dimensional][one] and [three-dimensional][point] static point charges can be
  translated. `threeDimPointParticle_electricField` identifies the Coulomb kernel as a
  tempered distribution. `threeDimPointParticle_div_electricField` retains the Dirac
  mass at the source. Pointwise numerical evaluation still needs an explicit policy
  for the singularity. The solution lemmas use the spelling `oneDimPointParticle_isExterma`
  and `threeDimPointParticle_isExterma`.
- [`infiniteWire`][wire] has a logarithmic vector potential along coordinate 0, zero
  electric field and a distributional solution proof `infiniteWire_isExterma`.
  [`CircularCoil`][coil] contains a TODO and no field theorem. See the pending work below.

The source also records gaps in [signed-measure densities][basic], [construction of
tempered potentials from fields][tempered] and the [map from a U(1) connection to
a potential][kinmap].

### Conservation, integration and neighbouring areas

The two Alpha modules already cover several natural first projects.

1. [`BoxChargeConservation`][box] proves `ThreeDimension.continuity_of_gauss_ampere`
   directly for sufficiently regular fields satisfying the two sourced laws, then
   `ThreeDimension.continuityEquation` for smooth solutions. `boxOutwardCurrent_eq`
   identifies the net outward current through an ordered coordinate box with
   −∫∂ₜρ. The derivative is **inside** the integral. `boxOutwardCurrent_eq_zero_of_steady`
   handles steady charge.
2. [`TemperedDistributional.WireJunction`][junction] proves distributional continuity
   and `IsWireJunction.sum_currents_eq_zero`. The latter assumes a finite family of
   straight semi-infinite wires meeting at the origin, nonzero directions, extremality
   and zero time derivative of the charge density. General circuit networks would
   require more modelling.

**A candidate first extension** is Gauss flux through a coordinate box. Apply
[`Space.integral_div_box`][box] to E and B at a fixed time, then use the two pointwise
Gauss laws. The signed sum of face integrals should equal the enclosed charge divided by
ε₀ for E and zero for B. Check a constant field for orientation and a linear electrostatic
field for a nonzero charge. This would cover smooth fields with ordered corners, leaving
point charges and arbitrary surfaces for separate results.

| Elsewhere in the pin | Why it matters |
| --- | --- |
| [Space derivatives][derivatives] and [norm distributions][norm] | `div_cross`, `curl_of_curl`, `matrixDiv_apply` and `distDiv_inv_pow_eq_dim` are reusable. `distLaplacian_inv_norm_sub` gives Δ(1/‖x−y‖) = −4πδᵧ in 3D. |
| [Classical waves][waves] and [Alpha Kirchhoff propagator][kirchhoff] | `planeWave_waveEquation` handles travelling profiles. [`retardedPotential`][setting] is defined for scalar sources. `wavePropagator_fourier` and the support lemmas give scalar propagation tools. Maxwell's divergence constraints still have to be checked. |
| [Optics][optics] | The pin has frequency/wavelength conversions and `Optics.StokesVector` with its physical cone, degree of polarisation and standard states. The Jones and Fresnel developments below are newer. |
| [QED evaluation][qed] | `evalPotential_maxwell_homogeneous` recovers the cyclic identity for C² potentials. `isExtrema_iff_evalPotential_maxwellOperator` connects the photon jet algebra to smooth classical Maxwell dynamics. |
| [Elliptic integrals][elliptic], [hydrogen][hydrogen], [blackbody radiation][blackbody], [multipole selection rules][multipoles] and [charged spherical metrics][rn] | These cover `Real.completeEllipticK`, the Coulomb interaction in a quantum Hamiltonian, spectral radiance, allowed transitions and charged metric profiles. They address distinct parts of the physics. |

## Upstream changes and work in progress

Checked on 26 December 2026. The [comparison][compare] places upstream
`ccbfb4d5` 96 commits ahead of the pinned fork. The two revisions list the same 36
core EM imports. Upstream has four Alpha EM imports, including two on screening.
The following newer results require a dependency update or a separate compatibility check.

| Merged upstream after the pin | Existing scope |
| --- | --- |
| [Classical charged particle][classical] [#2379][pr2379] | `ClassicalMechanics.ChargedParticle.lorentzForce` is q(E + v × B). `inner_lorentzForce_velocity` removes magnetic work. `IsSolution` packages the equation and differentiability. The energy results cover magnetic motion and time-independent scalar potentials. |
| [Relativistic charged particle][relativistic] [#2392][pr2392] | Momentum, subluminal velocity, four-velocity, boosts, `IsRelativisticTrajectory` and energy identities. Conservation results assume a trajectory. |
| [Screened point charge][screened] [#2462][pr2462] | Radial Yukawa potential, Coulomb formula at k = 0 and `screenedPotentialDistribution_equation` with (k² − Δ)φ = Qδ₀/ε₀ for k ≥ 0. |
| [Coulomb bound][bound] [#2387][pr2387] | `Space.integral_inv_normSq_mul_normSq_le` bounds the inverse-square weighted integral of a complex Schwartz function by its Laplacian and norm, in dimension ≥ 3. |
| [Polarisation][pol] [#2375][pr2375], [#2376][pr2376], [#2455][pr2455] | Stokes orthogonality and unpolarised sums, Jones vectors and matrices, coherency matrices, phase invariance and Jones action. |
| [Fresnel interface][fresnel] [#2377][pr2377], [#2454][pr2454] | Amplitudes, tangential continuity, `reflectance_add_transmittance`, matched indices, normal and Brewster incidence. `SnellGeometry` assumes Snell's law and two real angles below grazing with positive indices. Total internal reflection falls outside those hypotheses. |

These **open** pull requests describe proposed work. Check their current status before
starting overlapping proofs.

| Topic | Open proposals at the survey date |
| --- | --- |
| Local conservation | [#2237][pr2237] proposes energy density, Poynting flux and magnetic helicity. The local source terms are −J·E and −2E·B respectively. |
| Current loops | [#2341][pr2341] covers the axial field. Its follow-ups concern the [far-field limit][pr2348], [dipole moment][pr2349], [error bound][pr2350] and [Helmholtz spacing][pr2351]. A general off-axis field is a different problem. |
| Particles and plasma | [#2421][pr2421] on gyration and [#2509][pr2509] on Newtonian motion were drafts. [#2507][pr2507] covers plasma species, frequency, Debye length and inertial length. |
| Optics | Draft [#2510][pr2510] connects `harmonicWaveX` to Jones and Stokes vectors. Related work covers [Fresnel power for Jones vectors][pr2456], [Jones to Mueller][pr2458], [Malus' law][pr2491], [polarimetry][pr2496] and [structured light][pr2511]. |
| Wave analysis | [#1927][pr1927] addresses isometries of the wave equation and [#2416][pr2416] addresses Cauchy solutions and energy uniqueness. |

[#2463][pr2463] on Coulomb scattering closed **without merging**. The older open
[issue #723][issue723] is a documentation suggestion for a former electrostatics module.
Its proposed declaration names should be checked against the current source.

[core]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism
[alpha]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/Electromagnetism
[lake]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/lakefile.toml
[free]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Dynamics/Basic.lean
[charge]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Charge/ChargeUnit.lean
[basic]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Basic.lean
[potential]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/EMPotential.lean
[three]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/ThreeDimension/Basic.lean
[electric]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/ElectricField.lean
[magnetic]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/MagneticField.lean
[strength]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/FieldStrength.lean
[gauge]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean
[boosts]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/Boosts.lean
[kinetic]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Dynamics/KineticTerm.lean
[lagrangian]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Dynamics/Lagrangian.lean
[extrema]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Dynamics/IsExtrema.lean
[hamiltonian]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Dynamics/Hamiltonian.lean
[maxwell]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean
[constant]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Vacuum/Constant.lean
[harmonic]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean
[plane]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean
[dist]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Distributional/Basic.lean
[tempered]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/TemperedDistributional/Basic.lean
[tdextrema]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/TemperedDistributional/Dynamics/IsExtrema.lean
[one]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/PointParticle/OneDimension.lean
[point]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/PointParticle/ThreeDimension.lean
[wire]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Current/InfiniteWire.lean
[coil]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Current/CircularCoil.lean
[box]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/Electromagnetism/BoxChargeConservation.lean
[junction]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/Electromagnetism/TemperedDistributional/WireJunction.lean
[derivatives]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/SpaceAndTime/Space/Derivatives
[norm]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/SpaceAndTime/Space/Norm/Basic.lean
[waves]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/ClassicalMechanics/WaveEquation
[kirchhoff]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/ClassicalFieldTheory/WaveEquation/Kirchhoff/Propagator.lean
[optics]: https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Optics
[qed]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/Particles/QED/Evaluation.lean
[elliptic]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Mathematics/SpecialFunctions/EllipticIntegral.lean
[hydrogen]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/QuantumMechanics/Hydrogen/Basic.lean
[blackbody]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean
[multipoles]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/QuantumMechanics/AngularMomentum/SelectionRules.lean
[rn]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/Relativity/General/Metrics/Spherical/ReissnerNordstromDeSitter.lean
[compare]: https://github.com/leanprover-community/physlib/compare/9e41c325e7102c87ca15c8f293f622672c34a3e3...ccbfb4d5efb0119cb80b36201d0710d432529f3e
[classical]: https://github.com/leanprover-community/physlib/tree/ccbfb4d5efb0119cb80b36201d0710d432529f3e/PhyslibAlpha/ClassicalMechanics/ChargedParticle
[relativistic]: https://github.com/leanprover-community/physlib/tree/ccbfb4d5efb0119cb80b36201d0710d432529f3e/PhyslibAlpha/Relativity/Special/ChargedParticle
[screened]: https://github.com/leanprover-community/physlib/tree/ccbfb4d5efb0119cb80b36201d0710d432529f3e/PhyslibAlpha/Electromagnetism/PointParticle/ScreenedPotential
[bound]: https://github.com/leanprover-community/physlib/blob/ccbfb4d5efb0119cb80b36201d0710d432529f3e/Physlib/SpaceAndTime/Space/Integrals/CoulombBound.lean
[pol]: https://github.com/leanprover-community/physlib/tree/ccbfb4d5efb0119cb80b36201d0710d432529f3e/Physlib/Optics/Polarization
[fresnel]: https://github.com/leanprover-community/physlib/blob/ccbfb4d5efb0119cb80b36201d0710d432529f3e/Physlib/Optics/Interface/Fresnel.lean
[pr1927]: https://github.com/leanprover-community/physlib/pull/1927
[pr2237]: https://github.com/leanprover-community/physlib/pull/2237
[pr2341]: https://github.com/leanprover-community/physlib/pull/2341
[pr2348]: https://github.com/leanprover-community/physlib/pull/2348
[pr2349]: https://github.com/leanprover-community/physlib/pull/2349
[pr2350]: https://github.com/leanprover-community/physlib/pull/2350
[pr2351]: https://github.com/leanprover-community/physlib/pull/2351
[pr2375]: https://github.com/leanprover-community/physlib/pull/2375
[pr2376]: https://github.com/leanprover-community/physlib/pull/2376
[pr2377]: https://github.com/leanprover-community/physlib/pull/2377
[pr2379]: https://github.com/leanprover-community/physlib/pull/2379
[pr2387]: https://github.com/leanprover-community/physlib/pull/2387
[pr2392]: https://github.com/leanprover-community/physlib/pull/2392
[pr2416]: https://github.com/leanprover-community/physlib/pull/2416
[pr2421]: https://github.com/leanprover-community/physlib/pull/2421
[pr2454]: https://github.com/leanprover-community/physlib/pull/2454
[pr2455]: https://github.com/leanprover-community/physlib/pull/2455
[pr2456]: https://github.com/leanprover-community/physlib/pull/2456
[pr2458]: https://github.com/leanprover-community/physlib/pull/2458
[pr2462]: https://github.com/leanprover-community/physlib/pull/2462
[pr2463]: https://github.com/leanprover-community/physlib/pull/2463
[pr2491]: https://github.com/leanprover-community/physlib/pull/2491
[pr2496]: https://github.com/leanprover-community/physlib/pull/2496
[pr2507]: https://github.com/leanprover-community/physlib/pull/2507
[pr2509]: https://github.com/leanprover-community/physlib/pull/2509
[pr2510]: https://github.com/leanprover-community/physlib/pull/2510
[pr2511]: https://github.com/leanprover-community/physlib/pull/2511
[issue723]: https://github.com/leanprover-community/physlib/issues/723#issuecomment-3236757568
[kinmap]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/Kinematics/API-map.md
[setting]: https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/ClassicalFieldTheory/WaveEquation/Kirchhoff/Setting.lean
