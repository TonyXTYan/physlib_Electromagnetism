# Reconstructing a Maxwell field from Schwarzschild scattering states

Module `PhyslibElectromagnetism.Curved.SpectralField`, source [`PhyslibElectromagnetism/Curved/SpectralField.lean`](../../../PhyslibElectromagnetism/Curved/SpectralField.lean).

The static exterior is open, and each separated wave is C¹ there,
including the electric-parity field obtained by duality. The result
allows a countable family of incident amplitudes. The scattered field
is a classical solution wherever the series converges normally.

### `PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart`

Regular part of the exterior in the spherical chart.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart (M : ℝ) : Set SpaceTime
```

Definition:

```lean
def exteriorChart (M : ℝ) : Set (SpaceTime 3) :=
  {x | 2*M < radius x ∧ 0 < Real.sin (polar x)}
```

### `PhyslibElectromagnetism.Curved.SphericalWave.isOpen_exteriorChart`

Both strict chart inequalities give open conditions.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.isOpen_exteriorChart (M : ℝ) :
  IsOpen (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.regular_chart`

The Schwarzschild radial and angular denominators are nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.regular_chart {M : ℝ} {x : SpaceTime} (hM : 0 < M)
  (hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) :
  x ∈
    GeneralRelativity.Metrics.Spherical.regular
      (GeneralRelativity.Metrics.Spherical.schwarzschild M)
```

Hypotheses:

- `hM : 0 < M`
- `hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M`

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.firstOrder`

Each realised scattering state has continuously varying partial
derivatives, with either choice of parity.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.firstOrder {M : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B T R : ℂ} {x : SpaceTime}
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic c.degree M c.frequency m n A B T R)
  (hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ContDiffAt ℝ 1 (fun y => c.field M m n y i j) x
```

Hypotheses:

- `hM : 0 < M`
- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic c.degree M c.frequency m n A B T R`
- `hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M`

### `PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal.reconstruct`

Local normal convergence allows reconstruction as a vacuum field
on the entire exterior.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal.reconstruct {M : ℝ} {x : SpaceTime}
  (hM : 0 < M) {F : ℕ → SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (h :
    PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal
      (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) F)
  (hv :
    ∀ (n : ℕ),
      ∀ y ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M,
        PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
          (GeneralRelativity.Metrics.Spherical.schwarzschild M) (F n) y)
  (hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
    (GeneralRelativity.Metrics.Spherical.schwarzschild M)
    (PhyslibElectromagnetism.Curved.SphericalWave.series F) x
```

Hypotheses:

- `hM : 0 < M`
- `h : PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) F`
- `hv : ∀ (n : ℕ), ∀ y ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M, PhyslibElectromagnetism.Curved.SphericalWave.Vacuum (GeneralRelativity.Metrics.Spherical.schwarzschild M) (F n) y`
- `hx : x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M`

### `PhyslibElectromagnetism.Curved.SphericalWave.reconstruct`

Simultaneous realisation with both end traces, and a single Maxwell
field whenever the unweighted sum of realised channels converges
normally. Square summability alone concerns the scattering data.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.reconstruct {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ)) :
  ∃ m n,
    (∀ (i : ℕ),
        PhyslibElectromagnetism.Curved.SphericalWave.Harmonic (c i).degree M (c i).frequency (m i)
          (n i) ((↑a i).ofLp 0) ((↑a i).ofLp 1)
          ((↑((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a) i).ofLp 1)
          ((↑((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a) i).ofLp 0)) ∧
      have F := fun i => (c i).field M (m i) (n i);
      PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal
          (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) F →
        ∀ x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M,
          PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
            (GeneralRelativity.Metrics.Spherical.schwarzschild M)
            (PhyslibElectromagnetism.Curved.SphericalWave.series F) x
```

Hypotheses:

- `hM : 0 < M`
