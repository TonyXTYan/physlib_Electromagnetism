# Trajectory error for fast polarisation elimination

Module `PhyslibElectromagnetism.Optics.Elimination`, source [`PhyslibElectromagnetism/Optics/Elimination.lean`](../../../PhyslibElectromagnetism/Optics/Elimination.lean).

Use the real resonant two-level model of Medium, with constant pump and
loss rates in inverse seconds. The comparison is between *solutions* on
[0,T], in the sup norm on dimensionless inversion and intensity. It uses
the Grönwall approach of QMKitChecks.Sturm, with an extra decaying budget
for the initial layer. We do not assume an initially equilibrated dipole.

### `PhyslibElectromagnetism.Laser.rates`

Class-B vector field with inverse population and photon lifetimes a
and b, pump r, and state (normalised inversion, normalised intensity).

```lean
def PhyslibElectromagnetism.Laser.rates (a b r : ℝ) (X : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def rates (a b r : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (a*(r-X.1-X.1*X.2), b*((X.1-1)*X.2))
```

### `PhyslibElectromagnetism.Laser.rates_bound`

Lipschitz estimate on the box of radius R. Only the full inversion
and the comparison intensity need to be bounded in this order.

```lean
theorem PhyslibElectromagnetism.Laser.rates_bound (a b r : ℝ) (X Y : ℝ × ℝ) {R : ℝ} (hx : |X.1| ≤ R)
  (hy : |Y.2| ≤ R) :
  ‖PhyslibElectromagnetism.Laser.rates a b r X - PhyslibElectromagnetism.Laser.rates a b r Y‖ ≤
    (|a| + |b|) * (1 + 2 * R) * ‖X - Y‖
```

Hypotheses:

- `hx : |X.1| ≤ R`
- `hy : |Y.2| ≤ R`

### `PhyslibElectromagnetism.Laser.elimination`

Integrated adiabatic elimination estimate. P' = F − ΓP is the fast
variable. A residual q P'/Γ enters the population and photon equations
with opposite signs before scaling by a and b. Assume |q| ≤ C and
|F'| ≤ M. The initial mismatch contributes its area, so a bounded
initial polarisation with bounded drive costs at most order 1/Γ on
fixed intervals with uniform slow constants.

```lean
theorem PhyslibElectromagnetism.Laser.elimination {P F dF q : ℝ → ℝ} {X Y : ℝ → ℝ × ℝ} {Γ a b r R C M T : ℝ}
  (hg : 0 < Γ) (hc : 0 ≤ C) (hm : 0 ≤ M) (hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (F t - Γ * P t) t)
  (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (dF t) t) (hv : ∀ t ∈ Set.Icc 0 T, |dF t| ≤ M)
  (hq : ∀ t ∈ Set.Icc 0 T, |q t| ≤ C)
  (hx :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt X
        (PhyslibElectromagnetism.Laser.rates a b r (X t) +
          (a * (q t * (F t - Γ * P t) / Γ), -b * (q t * (F t - Γ * P t) / Γ)))
        t)
  (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t)
  (box : ∀ t ∈ Set.Icc 0 T, |(X t).1| ≤ R ∧ |(Y t).2| ≤ R) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ‖X t - Y t‖ ≤
    (‖X 0 - Y 0‖ + (|a| + |b|) * C * (M * T + |F 0 - Γ * P 0|) / Γ ^ 2) *
      Real.exp ((|a| + |b|) * (1 + 2 * R) * T)
```

Hypotheses:

- `hg : 0 < Γ`
- `hc : 0 ≤ C`
- `hm : 0 ≤ M`
- `hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (F t - Γ * P t) t`
- `hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (dF t) t`
- `hv : ∀ t ∈ Set.Icc 0 T, |dF t| ≤ M`
- `hq : ∀ t ∈ Set.Icc 0 T, |q t| ≤ C`
- `hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt X (PhyslibElectromagnetism.Laser.rates a b r (X t) + (a * (q t * (F t - Γ * P t) / Γ), -b * (q t * (F t - Γ * P t) / Γ))) t`
- `hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t`
- `box : ∀ t ∈ Set.Icc 0 T, |(X t).1| ≤ R ∧ |(Y t).2| ≤ R`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibElectromagnetism.Laser.coupled`

Pointwise cavity equation and matrix master equation on the resonant
meridian. Derivatives use physical time. The stationary data of
`bright_example` give a nonzero constant solution.

```lean
def PhyslibElectromagnetism.Laser.coupled (u d h g k l : ℝ) (E D P : ℝ → ℝ) (t : ℝ) : Prop
```

Definition:

```lean
def coupled (u d h g k l : ℝ) (E D P : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt E (k*P t-l*E t) t ∧
  ∃ v w, HasDerivAt D v t ∧ HasDerivAt P w t ∧
    (!![v/2,w/2;w/2,-v/2] : Matrix (Fin 2) (Fin 2) ℝ) =
      generator (g*E t) u d h (state (D t) (P t))
```

### `PhyslibElectromagnetism.Laser.coupled.derivatives`

The actual drive derivative and the two slow derivatives, with their
shared residual, follow from the coupled equations before any estimate.

```lean
theorem PhyslibElectromagnetism.Laser.coupled.derivatives {u d h g k l t : ℝ} {E D P : ℝ → ℝ}
  (sol : PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t) (ha : 0 < u + d) (hh : 0 ≤ h)
  (hl : 0 < l) :
  have Γ := (u + d) / 2 + h;
  have A := 1 / (u + d);
  have B := g * k / (Γ * l);
  have J := A * g ^ 2 / Γ;
  have F := fun z => g * E z * D z;
  have X := fun z => (B * D z, J * E z ^ 2);
  have e := A * B * g * E t * (F t - Γ * P t) / Γ;
  HasDerivAt D (u - d - (u + d) * D t - g * E t * P t) t ∧
    HasDerivAt P (F t - Γ * P t) t ∧
      HasDerivAt F
          (g * (k * P t - l * E t) * D t + g * E t * (u - d - (u + d) * D t - g * E t * P t)) t ∧
        HasDerivAt X
          (PhyslibElectromagnetism.Laser.rates (u + d) (2 * l) (A * B * (u - d)) (X t) +
            ((u + d) * e, -(2 * l) * e))
          t
```

Hypotheses:

- `sol : PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t`
- `ha : 0 < u + d`
- `hh : 0 ≤ h`
- `hl : 0 < l`

### `PhyslibElectromagnetism.Laser.rates_positive`

From nonnegative initial data at nonnegative pump, both reduced
variables stay nonnegative. Their lifetime-weighted sum can grow at
most by the integrated pump.

```lean
theorem PhyslibElectromagnetism.Laser.rates_positive {Y : ℝ → ℝ × ℝ} {a b r T : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hr : 0 ≤ r) (ht : 0 ≤ T) (i : 0 ≤ (Y 0).1) (j : 0 ≤ (Y 0).2)
  (sol : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t) :
  0 ≤ (Y T).1 ∧ 0 ≤ (Y T).2 ∧ b * (Y T).1 + a * (Y T).2 ≤ b * (Y 0).1 + a * (Y 0).2 + a * b * r * T
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hr : 0 ≤ r`
- `ht : 0 ≤ T`
- `i : 0 ≤ (Y 0).1`
- `j : 0 ≤ (Y 0).2`
- `sol : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t`

### `PhyslibElectromagnetism.Laser.cavity_bounds`

The Bloch disk and a cavity amplitude bound are invariant. One
can take U = max |E(0)| (|k|/l), since the polarisation has modulus
at most one and the passive cavity leaks at rate l.

```lean
theorem PhyslibElectromagnetism.Laser.cavity_bounds {u d h g k l U T : ℝ} {E D P : ℝ → ℝ} (hu : 0 ≤ u)
  (hd : 0 ≤ d) (ha : 0 < u + d) (hh : 0 ≤ h) (hl : 0 < l) (ht : 0 ≤ T)
  (init : D 0 ^ 2 + P 0 ^ 2 ≤ 1) (hE : |E 0| ≤ U) (hk : |k| ≤ l * U)
  (sol : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t) :
  |D T| ≤ 1 ∧ |P T| ≤ 1 ∧ |E T| ≤ U
```

Hypotheses:

- `hu : 0 ≤ u`
- `hd : 0 ≤ d`
- `ha : 0 < u + d`
- `hh : 0 ≤ h`
- `hl : 0 < l`
- `ht : 0 ≤ T`
- `init : D 0 ^ 2 + P 0 ^ 2 ≤ 1`
- `hE : |E 0| ≤ U`
- `hk : |k| ≤ l * U`
- `sol : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t`

### `PhyslibElectromagnetism.Laser.coupled_iff_step`

Equivalently, the atom's instantaneous change is the tangent of a
dipole rotation and three fresh ancillary interactions, evaluated at
the current field. This uses the small-duration derivative of a step.

```lean
theorem PhyslibElectromagnetism.Laser.coupled_iff_step {u d h g k l t : ℝ} {E D P : ℝ → ℝ} :
  PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t ↔
    HasDerivAt E (k * P t - l * E t) t ∧
      ∃ v w,
        HasDerivAt D v t ∧
          HasDerivAt P w t ∧
            HasDerivAt
              (PhyslibElectromagnetism.Laser.Microscopic.step (g * E t / 2) u d h
                (PhyslibElectromagnetism.Laser.state (D t) (P t)))
              !![v / 2, w / 2; w / 2, -v / 2] 0
```

### `PhyslibElectromagnetism.Laser.trajectory`

Uniform finite-time trajectory estimate from physical initial data.
Assume solutions of the coupled equations and of the class-B model at
nonnegative pump. U can be max |E(0)| (|k|/l). All other bounds follow
from the rates and initial data. The two trajectories may start apart.
For example the bright solution of Medium and Y = (1,2) give matched
data and zero initial layer.

```lean
theorem PhyslibElectromagnetism.Laser.trajectory {u d h g k l U T : ℝ} {E D P : ℝ → ℝ} {Y : ℝ → ℝ × ℝ}
  (hu : 0 ≤ u) (hd : 0 ≤ d) (ha : 0 < u + d) (hh : 0 ≤ h) (hl : 0 < l)
  (init : D 0 ^ 2 + P 0 ^ 2 ≤ 1) (hE : |E 0| ≤ U) (hk : |k| ≤ l * U) (i : 0 ≤ (Y 0).1)
  (j : 0 ≤ (Y 0).2)
  (sol : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t) :
  have Γ := (u + d) / 2 + h;
  have a := u + d;
  have b := 2 * l;
  have A := 1 / a;
  have B := g * k / (Γ * l);
  have J := A * g ^ 2 / Γ;
  have r := A * B * (u - d);
  have X := fun z => (B * D z, J * E z ^ 2);
  have R := max |B| ((b * (Y 0).1 + a * (Y 0).2 + a * b * r * T) / a);
  have C := |A * B * g| * U;
  have M := |g| * (|k| + |l| * U) + |g| * U * (|u - d| + |u + d| + |g| * U);
  0 ≤ r →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t) →
      ∀ t ∈ Set.Icc 0 T,
        ‖X t - Y t‖ ≤
          (‖X 0 - Y 0‖ + (|a| + |b|) * C * (M * T + |g * E 0 * D 0 - Γ * P 0|) / Γ ^ 2) *
            Real.exp ((|a| + |b|) * (1 + 2 * R) * T)
```

Hypotheses:

- `hu : 0 ≤ u`
- `hd : 0 ≤ d`
- `ha : 0 < u + d`
- `hh : 0 ≤ h`
- `hl : 0 < l`
- `init : D 0 ^ 2 + P 0 ^ 2 ≤ 1`
- `hE : |E 0| ≤ U`
- `hk : |k| ≤ l * U`
- `i : 0 ≤ (Y 0).1`
- `j : 0 ≤ (Y 0).2`
- `sol : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.coupled u d h g k l E D P t`

### `PhyslibElectromagnetism.Laser.fast_limit`

A singular limit with fixed slow rates. Allow the fast drive F and
its derivative to grow linearly with Γ. Assume a common box for the
two indicated coordinates, bounded coupling q and matched *slow* data.
Even a bounded nonzero mismatch in F(0)/Γ − P(0) is allowed. On each
fixed interval the slow trajectories converge uniformly.

```lean
theorem PhyslibElectromagnetism.Laser.fast_limit {X : ℝ → ℝ → ℝ × ℝ} {Y : ℝ → ℝ × ℝ} {P F dF q : ℝ → ℝ → ℝ}
  {a b r R C M D T : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
  (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t)
  (init : ∀ Γ > 0, X Γ 0 = Y 0 ∧ |F Γ 0 - Γ * P Γ 0| ≤ Γ * D)
  (sol :
    ∀ Γ > 0,
      ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (P Γ) (F Γ t - Γ * P Γ t) t ∧
          HasDerivAt (F Γ) (dF Γ t) t ∧
            |dF Γ t| ≤ Γ * M ∧
              |q Γ t| ≤ C ∧
                |(X Γ t).1| ≤ R ∧
                  |(Y t).2| ≤ R ∧
                    HasDerivAt (X Γ)
                      (PhyslibElectromagnetism.Laser.rates a b r (X Γ t) +
                        (a * (q Γ t * (F Γ t - Γ * P Γ t) / Γ),
                          -b * (q Γ t * (F Γ t - Γ * P Γ t) / Γ)))
                      t) :
  TendstoUniformlyOn X Y Filter.atTop (Set.Icc 0 T)
```

Hypotheses:

- `hc : 0 ≤ C`
- `hm : 0 ≤ M`
- `hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt Y (PhyslibElectromagnetism.Laser.rates a b r (Y t)) t`
- `init : ∀ Γ > 0, X Γ 0 = Y 0 ∧ |F Γ 0 - Γ * P Γ 0| ≤ Γ * D`
- `sol : ∀ Γ > 0, ∀ t ∈ Set.Icc 0 T, HasDerivAt (P Γ) (F Γ t - Γ * P Γ t) t ∧ HasDerivAt (F Γ) (dF Γ t) t ∧ |dF Γ t| ≤ Γ * M ∧ |q Γ t| ≤ C ∧ |(X Γ t).1| ≤ R ∧ |(Y t).2| ≤ R ∧ HasDerivAt (X Γ) (PhyslibElectromagnetism.Laser.rates a b r (X Γ t) + (a * (q Γ t * (F Γ t - Γ * P Γ t) / Γ), -b * (q Γ t * (F Γ t - Γ * P Γ t) / Γ))) t`
