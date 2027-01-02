# Charged test particles in Kerr–Newman

Module `PhyslibElectromagnetism.Curved.Orbits`, source [`PhyslibElectromagnetism/Curved/Orbits.lean`](../../../PhyslibElectromagnetism/Curved/Orbits.lean).

In geometric units with signature (−,+,+,+), use Boyer–Lindquist coordinates
away from the axis, the horizons and Σ = 0. For instance a = 0, M = Q = 1,
r = 2 and θ = π/2 give a regular point. M,a,Q describe the spacetime and q
is the particle charge. The canonical momenta are (−E,pᵣ,pθ,L), with E,L
constant by stationarity and axial symmetry. The potential is
A = −Qr/Σ (dt − a sin²θ dφ). No radiation reaction or self-field is included.

We use the inverse metric and conventions of SRKitChecks.Kerr and
GRKitChecks.Kerr (Tony Yan, MIT). Their neutral geodesic calculation
leaves open the cancellation of the two θ-dependent momentum shifts.
Here the starting Hamiltonian is the full inverse-metric contraction
of p−qA. All results specialise to the neutral case when q = 0.

### `PhyslibElectromagnetism.Curved.Orbits.delta`

Radial metric factor Δ, in length squared.

```lean
def PhyslibElectromagnetism.Curved.Orbits.delta (M a Q r : ℝ) : ℝ
```

Definition:

```lean
def delta (M a Q r : ℝ) := r^2 - 2*M*r + a^2 + Q^2
```

### `PhyslibElectromagnetism.Curved.Orbits.sigma`

Angular and radial metric factor Σ, in length squared.

```lean
def PhyslibElectromagnetism.Curved.Orbits.sigma (a r θ : ℝ) : ℝ
```

Definition:

```lean
def sigma (a r θ : ℝ) := r^2 + a^2 * cos θ ^ 2
```

### `PhyslibElectromagnetism.Curved.Orbits.ham`

Twice the minimally coupled Hamiltonian. The kinetic energy covector
component is −e and the kinetic azimuthal momentum is l.

```lean
def PhyslibElectromagnetism.Curved.Orbits.ham (M a Q q E L r pr θ p : ℝ) : ℝ
```

Definition:

```lean
def ham (M a Q q E L r pr θ p : ℝ) :=
  let D := delta M a Q r
  let S := sigma a r θ
  let B := r^2 + a^2
  let s := sin θ
  let e := E - q * Q * r / S
  let l := L - a * s^2 * (q * Q * r / S)
  let tt := -(B^2 - a^2 * D * s^2) / (S*D)
  let tp := -a * (2*M*r - Q^2) / (S*D)
  let pp := (D - a^2 * s^2) / (S*D*s^2)
  tt * e^2 + 2 * tp * (-e*l) + pp * l^2 + D / S * pr^2 + p^2 / S
```

### `PhyslibElectromagnetism.Curved.Orbits.radial`

Radial momentum combination, including the particle charge term.

```lean
def PhyslibElectromagnetism.Curved.Orbits.radial (a Q q E L r : ℝ) : ℝ
```

Definition:

```lean
def radial (a Q q E L r : ℝ) := E * (r^2 + a^2) - a*L - q*Q*r
```

### `PhyslibElectromagnetism.Curved.Orbits.angular`

Angular part independent of the two charges.

```lean
def PhyslibElectromagnetism.Curved.Orbits.angular (a E L θ : ℝ) : ℝ
```

Definition:

```lean
def angular (a E L θ : ℝ) := (a*E*sin θ - L / sin θ)^2
```

### `PhyslibElectromagnetism.Curved.Orbits.separation`

Minimal coupling shifts only the radial square. No expansion in
charge or spin is used. Assumes a regular Boyer–Lindquist chart.

```lean
theorem PhyslibElectromagnetism.Curved.Orbits.separation {M a Q q E L r pr θ p : ℝ} (hs : Real.sin θ ≠ 0)
  (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0) :
  PhyslibElectromagnetism.Curved.Orbits.sigma a r θ *
      PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ p =
    PhyslibElectromagnetism.Curved.Orbits.delta M a Q r * pr ^ 2 -
        PhyslibElectromagnetism.Curved.Orbits.radial a Q q E L r ^ 2 /
          PhyslibElectromagnetism.Curved.Orbits.delta M a Q r +
      (p ^ 2 + PhyslibElectromagnetism.Curved.Orbits.angular a E L θ)
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0`

### `PhyslibElectromagnetism.Curved.Orbits.carter`

Carter separation constant K, equal to the convention 𝒬+(L−aE)².

```lean
def PhyslibElectromagnetism.Curved.Orbits.carter (a E L μ2 θ p : ℝ) : ℝ
```

Definition:

```lean
def carter (a E L μ2 θ p : ℝ) :=
  p^2 + angular a E L θ + μ2 * a^2 * cos θ ^ 2
```

### `PhyslibElectromagnetism.Curved.Orbits.potentials`

Exact charged radial and polar potentials on the mass shell 2H = −μ².
The respective left sides are squared Mino-time velocities.

```lean
theorem PhyslibElectromagnetism.Curved.Orbits.potentials {M a Q q E L r pr θ p μ2 : ℝ} (hs : Real.sin θ ≠ 0)
  (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0)
  (hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ p = -μ2) :
  have K := PhyslibElectromagnetism.Curved.Orbits.carter a E L μ2 θ p;
  (PhyslibElectromagnetism.Curved.Orbits.delta M a Q r * pr) ^ 2 =
      PhyslibElectromagnetism.Curved.Orbits.radial a Q q E L r ^ 2 -
        PhyslibElectromagnetism.Curved.Orbits.delta M a Q r * (μ2 * r ^ 2 + K) ∧
    p ^ 2 = K - PhyslibElectromagnetism.Curved.Orbits.angular a E L θ - μ2 * a ^ 2 * Real.cos θ ^ 2
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0`
- `hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ p = -μ2`

### `PhyslibElectromagnetism.Curved.Orbits.polar_velocity`

Hamilton's angular velocity from the full charged Hamiltonian.

```lean
theorem PhyslibElectromagnetism.Curved.Orbits.polar_velocity {M a Q q E L r pr θ p : ℝ}
  (hs : Real.sin θ ≠ 0) (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0) :
  deriv (PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ) p / 2 =
    p / PhyslibElectromagnetism.Curved.Orbits.sigma a r θ
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0`

### `PhyslibElectromagnetism.Curved.Orbits.carter_deriv`

The Carter quantity has zero derivative for any orbit on the given mass
shell obeying the two polar Hamilton equations. The radial variables may
evolve freely subject to the shell. No division by pθ at a turn is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Orbits.carter_deriv {M a Q q E L r pr μ2 : ℝ} {u v : ℝ → ℝ} {t : ℝ}
  (hs : Real.sin (u t) ≠ 0) (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r (u t) ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0)
  (hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr (u t) (v t) = -μ2)
  (hu :
    HasDerivAt u
      (deriv (PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr (u t)) (v t) / 2) t)
  (hv :
    HasDerivAt v
      (-deriv (fun θ => PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ (v t)) (u t) /
        2)
      t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Orbits.carter a E L μ2 (u s) (v s)) 0 t
```

Hypotheses:

- `hs : Real.sin (u t) ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r (u t) ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0`
- `hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr (u t) (v t) = -μ2`
- `hu : HasDerivAt u (deriv (PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr (u t)) (v t) / 2) t`
- `hv : HasDerivAt v (-deriv (fun θ => PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L r pr θ (v t)) (u t) / 2) t`

### `PhyslibElectromagnetism.Curved.Orbits.carter_constant`

Carter's separation constant agrees at both ends of any regular
affine interval on the fixed mass shell with canonical E and L constant.
The polar equations use partial derivatives of the original Hamiltonian.

```lean
theorem PhyslibElectromagnetism.Curved.Orbits.carter_constant {M a Q q E L μ2 : ℝ} {u v R P : ℝ → ℝ}
  {t T : ℝ} (hT : t ≤ T)
  (h :
    ∀ s ∈ Set.Icc t T,
      Real.sin (u s) ≠ 0 ∧
        PhyslibElectromagnetism.Curved.Orbits.sigma a (R s) (u s) ≠ 0 ∧
          PhyslibElectromagnetism.Curved.Orbits.delta M a Q (R s) ≠ 0 ∧
            PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) (u s) (v s) = -μ2 ∧
              HasDerivAt u
                  (deriv (PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) (u s))
                      (v s) /
                    2)
                  s ∧
                HasDerivAt v
                  (-deriv
                        (fun θ =>
                          PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) θ (v s))
                        (u s) /
                    2)
                  s) :
  PhyslibElectromagnetism.Curved.Orbits.carter a E L μ2 (u T) (v T) =
    PhyslibElectromagnetism.Curved.Orbits.carter a E L μ2 (u t) (v t)
```

Hypotheses:

- `hT : t ≤ T`
- `h : ∀ s ∈ Set.Icc t T, Real.sin (u s) ≠ 0 ∧ PhyslibElectromagnetism.Curved.Orbits.sigma a (R s) (u s) ≠ 0 ∧ PhyslibElectromagnetism.Curved.Orbits.delta M a Q (R s) ≠ 0 ∧ PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) (u s) (v s) = -μ2 ∧ HasDerivAt u (deriv (PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) (u s)) (v s) / 2) s ∧ HasDerivAt v (-deriv (fun θ => PhyslibElectromagnetism.Curved.Orbits.ham M a Q q E L (R s) (P s) θ (v s)) (u s) / 2) s`
