# Pullbacks to the bifurcation chart

Module `PhyslibElectromagnetism.Curved.Crossing`, source [`PhyslibElectromagnetism/Curved/Crossing.lean`](../../../PhyslibElectromagnetism/Curved/Crossing.lean).

A direct Jacobian calculation identifies the metric on both signed
copies. The gauge shift is d(Qh log |V|/(h−M)). Only the regular
gauge and metric are used on V = 0. These equalities do not require
Boyer–Lindquist coordinates or division by Δ.

### `PhyslibElectromagnetism.Curved.Kruskal.differential`

Matrix of the coordinate change, advanced index first.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.differential (d a H U V : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def differential (d a H U V : ℝ) (i j : Idx) :=
  if i = V₀ then if j = V₀ then H/d * V⁻¹ else 0
  else if i = U₁ then if j = V₀ then U else if j = U₁ then V else 0
  else if i = Z₂ then if j = Z₂ then 1 else 0
  else if j = V₀ then a/d * V⁻¹ else if j = P₃ then 1 else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.jacobian`

Entries of the differential are actual derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.jacobian {x : SpaceTime} (M a h : ℝ)
  (hv : x.val 3 (Sum.inl 0) ≠ 0) (i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv j (fun z => (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h z).val 3 i) x =
    PhyslibElectromagnetism.Curved.Kruskal.differential (h - M) a (h ^ 2 + a ^ 2)
      (x.val 3 (Sum.inr 0)) (x.val 3 (Sum.inl 0)) i j
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.pull_metric`

On the common domain the new tensor pulls back the advanced chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.pull_metric {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (fun i j =>
        SpaceTime.deriv j
          (fun z => (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h z).val 3 i) x)
      (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q
        (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x)) =
    PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.pull_potential`

The singular piece of the advanced potential is removed by an
exact form. The resulting potential is regular at both branches.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.pull_potential {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) (hv : x.val 3 (Sum.inl 0) ≠ 0)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i,
        SpaceTime.deriv j
            (fun z => (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h z).val 3 i) x *
          PhyslibElectromagnetism.Curved.Rotating.potential a Q
            (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x) i +
      SpaceTime.deriv j (fun z => Q * h / (h - M) * Real.log (z.val 3 (Sum.inl 0))) x =
    PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h x j
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
- `hv : x.val 3 (Sum.inl 0) ≠ 0`
