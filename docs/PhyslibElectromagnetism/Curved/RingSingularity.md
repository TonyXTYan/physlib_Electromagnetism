# Curvature obstruction at the charged ring

Module `PhyslibElectromagnetism.Curved.RingSingularity`, source [`PhyslibElectromagnetism/Curved/RingSingularity.lean`](../../../PhyslibElectromagnetism/Curved/RingSingularity.lean).

A coordinate pole of the Boyer–Lindquist metric is insufficient evidence
of a singularity. Instead contract the Ricci tensor calculated through
both horizons, in the signature (−,+,+,+) and units G = c = 1. The
result excludes any continuation preserving continuous curvature
invariants at Σ = 0 when Q is nonzero.

### `PhyslibElectromagnetism.Curved.Kruskal.endomorphism`

Ricci with the first index raised, computed from the coordinate metric.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.endomorphism (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def endomorphism (C : CoordinateMetric 3) (x : SpaceTime 3) (i j : Idx) :=
  ∑ k, C.ginvComp x i k * C.ricciComp x k j
```

### `PhyslibElectromagnetism.Curved.Kruskal.ricciSquare`

Scalar Ricci contraction tr((g⁻¹ Ric)²).

```lean
def PhyslibElectromagnetism.Curved.Kruskal.ricciSquare (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def ricciSquare (C : CoordinateMetric 3) (x : SpaceTime 3) :=
  ∑ i, ∑ j, endomorphism C x i j * endomorphism C x j i
```

### `PhyslibElectromagnetism.Curved.Kruskal.raised`

The Ricci endomorphism has the same mixed shape as the Maxwell stress.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.raised {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Kruskal.endomorphism
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) x i j =
    Q ^ 2 / PhyslibElectromagnetism.Curved.Rotating.weight a x ^ 3 *
      PhyslibElectromagnetism.Curved.Rotating.shape a (x.val 3 (Sum.inr 0) ^ 2 + a ^ 2)
        (1 - x.val 3 (Sum.inr 1) ^ 2) i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.invariant_eq`

The contraction is independent of mass and has no factors of Δ.
In particular, it is finite on both regular horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.invariant_eq {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) x =
    4 * Q ^ 4 / PhyslibElectromagnetism.Curved.Rotating.weight a x ^ 4
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.no_limit`

No approach to Σ = 0 through regular points can have a finite
Ricci-square limit for a charged solution. The filter may follow
any path, including one with varying latitude.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.no_limit.{u_1} {a Q : ℝ} {ι : Type u_1} {l : Filter ι}
  [l.NeBot] (M : ℝ) (hq : Q ≠ 0) {z : ι → SpaceTime}
  (hz : ∀ᶠ (i : ι) in l, PhyslibElectromagnetism.Curved.Ingoing.regular a (z i))
  (hs : Filter.Tendsto (fun i => PhyslibElectromagnetism.Curved.Rotating.weight a (z i)) l (nhds 0))
  (c : ℝ) :
  ¬Filter.Tendsto
      (fun i =>
        PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
          (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) (z i))
      l (nhds c)
```

Hypotheses:

- `[l.NeBot]`
- `hq : Q ≠ 0`
- `hz : ∀ᶠ (i : ι) in l, PhyslibElectromagnetism.Curved.Ingoing.regular a (z i)`
- `hs : Filter.Tendsto (fun i => PhyslibElectromagnetism.Curved.Rotating.weight a (z i)) l (nhds 0)`

### `PhyslibElectromagnetism.Curved.Kruskal.continuous_square`

At a regular C² metric point this scalar is continuous.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.continuous_square {x : SpaceTime}
  {C : GeneralRelativity.CoordinateMetric}
  (hx : PhyslibElectromagnetism.Curved.Gravity.Regular C x) :
  ContinuousAt (PhyslibElectromagnetism.Curved.Kruskal.ricciSquare C) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Kruskal.no_regular_endpoint`

An invariant-preserving overlap into any regular C² coordinate metric
cannot acquire a limit point above the charged ring.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.no_regular_endpoint.{u_1} {a Q : ℝ} {x : SpaceTime}
  {ι : Type u_1} {l : Filter ι} [l.NeBot] (M : ℝ) (hq : Q ≠ 0) {z w : ι → SpaceTime}
  (hz : ∀ᶠ (i : ι) in l, PhyslibElectromagnetism.Curved.Ingoing.regular a (z i))
  (hs : Filter.Tendsto (fun i => PhyslibElectromagnetism.Curved.Rotating.weight a (z i)) l (nhds 0))
  {C : GeneralRelativity.CoordinateMetric} (hx : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (he :
    ∀ᶠ (i : ι) in l,
      PhyslibElectromagnetism.Curved.Kruskal.ricciSquare C (w i) =
        PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
          (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) (z i)) :
  ¬Filter.Tendsto w l (nhds x)
```

Hypotheses:

- `[l.NeBot]`
- `hq : Q ≠ 0`
- `hz : ∀ᶠ (i : ι) in l, PhyslibElectromagnetism.Curved.Ingoing.regular a (z i)`
- `hs : Filter.Tendsto (fun i => PhyslibElectromagnetism.Curved.Rotating.weight a (z i)) l (nhds 0)`
- `hx : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `he : ∀ᶠ (i : ι) in l, PhyslibElectromagnetism.Curved.Kruskal.ricciSquare C (w i) = PhyslibElectromagnetism.Curved.Kruskal.ricciSquare (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) (z i)`

### `PhyslibElectromagnetism.Curved.Kruskal.principal`

Fixed advanced time, latitude and azimuth give affinely parametrised
principal null lines. Their affine parameter r can take every real value
at non-equatorial latitude for nonzero spin.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.principal (v u φ r : ℝ) : SpaceTime
```

Definition:

```lean
def principal (v u φ r : ℝ) : SpaceTime 3 :=
  ⟨fun i => if i = V₀ then v else if i = U₁ then r else if i = Z₂ then u else φ⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.principal_domain`

Exact domain of the principal lines, including r = 0 off the equator.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.principal_domain (a v u φ r : ℝ) (hy : 1 - u ^ 2 ≠ 0) :
  PhyslibElectromagnetism.Curved.Ingoing.regular a
      (PhyslibElectromagnetism.Curved.Kruskal.principal v u φ r) ↔
    r ≠ 0 ∨ a ≠ 0 ∧ u ≠ 0
```

Hypotheses:

- `hy : 1 - u ^ 2 ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.tangent`

The coordinate tangent of the principal line is ∂ᵣ at every radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.tangent (v u φ r : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => (PhyslibElectromagnetism.Curved.Kruskal.principal v u φ s).val 3 i)
    (if i = Sum.inr 0 then 1 else 0) r
```

### `PhyslibElectromagnetism.Curved.Kruskal.affine`

The radial coordinate vector has zero norm and covariant acceleration
on its entire regular domain, without a sign assumption on r or Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.affine {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).gComp x (Sum.inr 0) (Sum.inr 0) = 0 ∧
    ∀ (k : Fin 1 ⊕ Fin 3),
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel x k (Sum.inr 0) (Sum.inr 0) =
        0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.incomplete`

Equatorial principal null geodesics meet a curvature singularity
at finite affine parameter. No finite curvature value at r = 0 gives
a continuous extension along them.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.incomplete {Q : ℝ} (M a : ℝ) (hq : Q ≠ 0) (v φ c : ℝ) :
  ¬Filter.Tendsto
      (fun r =>
        PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
          (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q)
          (PhyslibElectromagnetism.Curved.Kruskal.principal v 0 φ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)
```

Hypotheses:

- `hq : Q ≠ 0`
