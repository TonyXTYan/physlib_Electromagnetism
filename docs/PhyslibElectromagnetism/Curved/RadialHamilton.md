# From minimal coupling to the radial continuation equations

Module `PhyslibElectromagnetism.Curved.RadialHamilton`, source [`PhyslibElectromagnetism/Curved/RadialHamilton.lean`](../../../PhyslibElectromagnetism/Curved/RadialHamilton.lean).

Differentiate the full charged Boyer–Lindquist Hamiltonian through
its separated expression. Subtracting the on-shell value first
eliminates all derivatives of its denominator. No division by the
radial momentum is needed, even at turning points.

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt`

The radial coordinate and conjugate momentum on a regular mass
shell with the indicated polar data.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q s p θ y : ℝ) : Prop
```

Definition:

```lean
structure ShellAt (g : Integrals) (M a Q s p θ y : ℝ) : Prop where
  polar : Real.sin θ ≠ 0
  area : Orbits.sigma a s θ ≠ 0
  horizon : delta M a Q s ≠ 0
  norm : Orbits.ham M a Q g.q g.E g.L s p θ y = -g.μ
  carter : Orbits.carter a g.E g.L g.μ θ y = g.K
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.same_delta`

The radial polynomials in the two coordinate implementations agree.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.same_delta (M a Q s : ℝ) :
  PhyslibElectromagnetism.Curved.Orbits.delta M a Q s =
    PhyslibElectromagnetism.Curved.Rotating.delta M a Q s
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.residual`

Write the Hamiltonian error as a difference of squares on all
nearby regular states with the same angular data.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.residual {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {s θ y : ℝ} (hs : Real.sin θ ≠ 0)
  (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a s θ ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q s ≠ 0)
  (hk : PhyslibElectromagnetism.Curved.Orbits.carter a g.E g.L g.μ θ y = g.K) (p : ℝ) :
  PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L s p θ y + g.μ =
    ((PhyslibElectromagnetism.Curved.Rotating.delta M a Q s * p) ^ 2 - g.R M a Q s) /
      (PhyslibElectromagnetism.Curved.Orbits.sigma a s θ *
        PhyslibElectromagnetism.Curved.Rotating.delta M a Q s)
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a s θ ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q s ≠ 0`
- `hk : PhyslibElectromagnetism.Curved.Orbits.carter a g.E g.L g.μ θ y = g.K`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.delta_rate`

Derivative of Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.delta_rate (M a Q s : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Rotating.delta M a Q) (2 * (s - M)) s
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.radial`

Actual Hamiltonian partial derivative with respect to pᵣ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.radial {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {s p θ y : ℝ}
  (z : g.ShellAt M a Q s p θ y) :
  deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L s x θ y) p / 2 =
    PhyslibElectromagnetism.Curved.Rotating.delta M a Q s * p /
      PhyslibElectromagnetism.Curved.Orbits.sigma a s θ
```

Hypotheses:

- `z : g.ShellAt M a Q s p θ y`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.force`

Hamiltonian radial force from the full inverse metric, with the
mass shell used at the point of differentiation only.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.force {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {s p θ y : ℝ}
  (z : g.ShellAt M a Q s p θ y) :
  -deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L x p θ y) s / 2 =
    (g.accel M a Q s -
        2 * (s - M) * PhyslibElectromagnetism.Curved.Rotating.delta M a Q s * p ^ 2) /
      (PhyslibElectromagnetism.Curved.Orbits.sigma a s θ *
        PhyslibElectromagnetism.Curved.Rotating.delta M a Q s)
```

Hypotheses:

- `z : g.ShellAt M a Q s p θ y`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.time`

Hamilton's time equation uses minus the derivative in E since
the canonical time momentum is −E.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.time {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {s p θ y : ℝ}
  (z : g.ShellAt M a Q s p θ y) :
  -deriv (fun e => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q e g.L s p θ y) g.E / 2 =
    ((s ^ 2 + a ^ 2) * g.P a Q s / PhyslibElectromagnetism.Curved.Rotating.delta M a Q s +
        (a * g.L - g.E * (s ^ 2 + a ^ 2 - PhyslibElectromagnetism.Curved.Orbits.sigma a s θ))) /
      PhyslibElectromagnetism.Curved.Orbits.sigma a s θ
```

Hypotheses:

- `z : g.ShellAt M a Q s p θ y`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.mino`

Two Hamilton equations give the nonsingular Mino momentum
equation. Both sides are defined at a radial turning point.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.mino {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {θ y t : ℝ} {p r : ℝ → ℝ}
  (z : g.ShellAt M a Q (r t) (p t) θ y)
  (hr :
    HasDerivAt r
      (deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L (r t) x θ y)
          (p t) /
        2)
      t)
  (hp :
    HasDerivAt p
      (-deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L x (p t) θ y)
            (r t) /
        2)
      t) :
  HasDerivAt (fun u => PhyslibElectromagnetism.Curved.Rotating.delta M a Q (r u) * p u)
    ((PhyslibElectromagnetism.Curved.Orbits.sigma a (r t) θ)⁻¹ * g.accel M a Q (r t)) t
```

Hypotheses:

- `z : g.ShellAt M a Q (r t) (p t) θ y`
- `hr : HasDerivAt r (deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L (r t) x θ y) (p t) / 2) t`
- `hp : HasDerivAt p (-deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L x (p t) θ y) (r t) / 2) t`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.advanced`

The advanced chart adds (r²+a²)dr/Δ to the stationary time.
The resulting velocity, multiplied by surface gravity, is the rate
in the exponential chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.ShellAt.advanced {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {s p θ y : ℝ} (z : g.ShellAt M a Q s p θ y)
  (h : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.Integrals.κ M a h *
      (-deriv (fun e => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q e g.L s p θ y) g.E / 2 +
        (s ^ 2 + a ^ 2) / PhyslibElectromagnetism.Curved.Rotating.delta M a Q s *
          (deriv (fun x => PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L s x θ y) p /
            2)) =
    g.speed M a Q h s (PhyslibElectromagnetism.Curved.Orbits.sigma a s θ)⁻¹
      (PhyslibElectromagnetism.Curved.Rotating.delta M a Q s * p)
```

Hypotheses:

- `z : g.ShellAt M a Q s p θ y`
