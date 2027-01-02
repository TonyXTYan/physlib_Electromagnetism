# From a planar Maxwell field to a driven two-level atom

Module `PhyslibElectromagnetism.Optics.DipoleDrive`, source [`PhyslibElectromagnetism/Optics/DipoleDrive.lean`](../../../PhyslibElectromagnetism/Optics/DipoleDrive.lean).

A stationary test atom samples a prescribed electric field, without
back-reaction. The dipole d is in C m, electric field in V/m, ℏ in J s.
We use the lab-frame two-level Hamiltonian of Microscopic. The phase
origin makes the projection of the sine quadrature vanish. For example,
a linearly polarised wave can be sampled at a crest at t = 0.

### `PhyslibElectromagnetism.Laser.Microscopic.tangential`

In the two tangential directions the resonant dipole energy is this
signed projection in joules. The longitudinal component is unrestricted.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.tangential (d v : EuclideanSpace ℝ (Fin 3)) : ℝ
```

Definition:

```lean
def tangential (d v : Vec) : ℝ := d 0*v 0 + d 1*v 1
```

### `PhyslibElectromagnetism.Laser.Microscopic.maxwell_excitation`

The lab-frame excitation probability of an initially excited atom
follows the resonant doublet law to the stated accuracy. Three-dimensional
Maxwell laws remove the longitudinal dipole term for either polarisation.
This assumes a closed two-level atom and a prescribed harmonic drive.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.maxwell_excitation {ε μ ω ℏ T : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} {x : Space} (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : 0 < ω)
  (hℏ : 0 < ℏ) (ht : 0 ≤ T)
  (h :
    PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
      (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x)
  (pa : PhyslibElectromagnetism.Maxwell3D.planar A x)
  (pb : PhyslibElectromagnetism.Maxwell3D.planar B x)
  (pc : PhyslibElectromagnetism.Maxwell3D.planar C x)
  (pd : PhyslibElectromagnetism.Maxwell3D.planar D x) {d : EuclideanSpace ℝ (Fin 3)}
  (hs : PhyslibElectromagnetism.Laser.Microscopic.tangential d (B x) = 0) {ψ : ℝ → Fin 2 → ℂ}
  (ha : ψ 0 0 = 1) (hy : ψ 0 1 = 0)
  (sch :
    ∀ t ∈ Set.Icc 0 T,
      ∃ v,
        HasDerivAt ψ v t ∧
          (Complex.I * ↑ℏ) • v =
            (PhyslibElectromagnetism.Laser.Microscopic.hamiltonian ℏ ω d
                  (PhyslibElectromagnetism.Maxwell3D.instant ω A B t x)).mulVec
              (ψ t)) :
  have b := PhyslibElectromagnetism.Laser.Microscopic.tangential d (A x) / (2 * ℏ);
  |‖ψ T 0‖ ^ 2 - Real.cos (b * T) ^ 2| ≤ (4 * |b| + 6 * b ^ 2 * T) / ω
```

Hypotheses:

- `hε : ε ≠ 0`
- `hμ : μ ≠ 0`
- `hω : 0 < ω`
- `hℏ : 0 < ℏ`
- `ht : 0 ≤ T`
- `h : PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B) (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x`
- `pa : PhyslibElectromagnetism.Maxwell3D.planar A x`
- `pb : PhyslibElectromagnetism.Maxwell3D.planar B x`
- `pc : PhyslibElectromagnetism.Maxwell3D.planar C x`
- `pd : PhyslibElectromagnetism.Maxwell3D.planar D x`
- `hs : PhyslibElectromagnetism.Laser.Microscopic.tangential d (B x) = 0`
- `ha : ψ 0 0 = 1`
- `hy : ψ 0 1 = 0`
- `sch : ∀ t ∈ Set.Icc 0 T, ∃ v, HasDerivAt ψ v t ∧ (Complex.I * ↑ℏ) • v = (PhyslibElectromagnetism.Laser.Microscopic.hamiltonian ℏ ω d (PhyslibElectromagnetism.Maxwell3D.instant ω A B t x)).mulVec (ψ t)`

### `PhyslibElectromagnetism.Laser.Microscopic.rotating_of_doublet`

A constant phase choice on the second level identifies each resonant
Jaynes–Cummings block with the rotating generator. This identifies the
equations at matching coupling g√N, without identifying a classical
drive with a quantum state of the radiation field.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.rotating_of_doublet {g : ℝ} {N : ℕ} {x y : ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.Coupled g N x y) (t : ℝ) :
  PhyslibElectromagnetism.Laser.Microscopic.Rotating (g * √↑N) x (fun s => Complex.I * y s) t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coupled g N x y`
