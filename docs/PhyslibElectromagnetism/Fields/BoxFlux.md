# Gauss flux through six coordinate faces

Module `PhyslibElectromagnetism.Fields.BoxFlux`, source [`PhyslibElectromagnetism/Fields/BoxFlux.lean`](../../../PhyslibElectromagnetism/Fields/BoxFlux.lean).

Use a right-handed inertial frame at a single time in free space. The
coordinates aᵢ ≤ bᵢ are in metres. Physlib's fields live on `Space 3`.
Integrate their components in Cartesian coordinates with Lebesgue area or
volume, as in `Space.integral_div_box`. Coincident opposite faces cancel.

The electric law uses a smooth potential and four-current satisfying
Physlib's sourced action equation. The magnetic law needs only a C²
potential. Neither statement covers jumps, point sources, singularities on
the boundary or arbitrary curved surfaces.

The affine examples evaluate the face integrals directly, independently of
Maxwell's equations. A uniform offset can change the readings on individual
faces but never their net outward flux.

### `PhyslibElectromagnetism.BoxFlux.face`

Flux of F through a cross-section xᵢ = s, counted towards increasing xᵢ.
The two exterior faces correspond to s = aᵢ and s = bᵢ.

```lean
def PhyslibElectromagnetism.BoxFlux.face (F : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ)
  (i : Fin 3) (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def face (F : Space 3 → Vec) (a b : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F ⟨i.insertNth s y⟩ i
```

### `PhyslibElectromagnetism.BoxFlux.outward`

Net outward flux, summing the upper face minus the lower face on each axis.

```lean
def PhyslibElectromagnetism.BoxFlux.outward (F : Space → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def outward (F : Space 3 → Vec) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i, (face F a b i (b i) - face F a b i (a i))
```

### `PhyslibElectromagnetism.BoxFlux.outward_eq_integral_div`

The Cartesian divergence theorem for a C¹ field on an ordered box.

```lean
theorem PhyslibElectromagnetism.BoxFlux.outward_eq_integral_div (F : Space → EuclideanSpace ℝ (Fin 3))
  (hF : ContDiff ℝ 1 F) (a b : Fin 3 → ℝ) (hab : a ≤ b) :
  PhyslibElectromagnetism.BoxFlux.outward F a b =
    ∫ (x : Fin 3 → ℝ) in Set.Icc a b, Space.div F { val := x }
```

Hypotheses:

- `hF : ContDiff ℝ 1 F`
- `hab : a ≤ b`

### `PhyslibElectromagnetism.BoxFlux.gauss_electric_of_div`

The fixed-time electric integral law only needs a C¹ field and the
electric divergence equation on the box. The integral is over coordinates.
The permittivity in `FreeSpace` is strictly positive.

```lean
theorem PhyslibElectromagnetism.BoxFlux.gauss_electric_of_div (𝓕 : Electromagnetism.FreeSpace)
  (E : Space → EuclideanSpace ℝ (Fin 3)) (ρ : Space → ℝ) (a b : Fin 3 → ℝ) (hab : a ≤ b)
  (hE : ContDiff ℝ 1 E) (hρ : ∀ x ∈ Set.Icc a b, Space.div E { val := x } = ρ { val := x } / 𝓕.ε₀) :
  PhyslibElectromagnetism.BoxFlux.outward E a b =
    (∫ (x : Fin 3 → ℝ) in Set.Icc a b, ρ { val := x }) / 𝓕.ε₀
```

Hypotheses:

- `hab : a ≤ b`
- `hE : ContDiff ℝ 1 E`
- `hρ : ∀ x ∈ Set.Icc a b, Space.div E { val := x } = ρ { val := x } / 𝓕.ε₀`

### `PhyslibElectromagnetism.BoxFlux.gauss_electric`

At fixed time t the outward flux of E (V m) through an ordered box equals
the enclosed charge (C) divided by ε₀ (F/m). Assume smooth V and J and the
sourced Maxwell equation in the form `IsExtrema`. The density is in C/m³.

```lean
theorem PhyslibElectromagnetism.BoxFlux.gauss_electric (𝓕 : Electromagnetism.FreeSpace)
  (V : Electromagnetism.ElectromagneticPotential) (J : Electromagnetism.LorentzCurrentDensity)
  (t : Time) (a b : Fin 3 → ℝ) (hab : a ≤ b)
  (h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J) (hV : ContDiff ℝ (↑⊤) (V.val 3))
  (hJ : ContDiff ℝ (↑⊤) J) :
  PhyslibElectromagnetism.BoxFlux.outward
      (Electromagnetism.ElectromagneticPotential.electricField 𝓕.c V t) a b =
    (∫ (x : Fin 3 → ℝ) in Set.Icc a b,
        Electromagnetism.LorentzCurrentDensity.chargeDensity 𝓕.c J t { val := x }) /
      𝓕.ε₀
```

Hypotheses:

- `hab : a ≤ b`
- `h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J`
- `hV : ContDiff ℝ (↑⊤) (V.val 3)`
- `hJ : ContDiff ℝ (↑⊤) J`

### `PhyslibElectromagnetism.BoxFlux.gauss_magnetic`

At fixed time t the outward flux of B (T m² or Wb) through an ordered
box is zero for every C² potential, with no hypothesis on the current.
Use the C² form of Physlib's magnetic Gauss law.

```lean
theorem PhyslibElectromagnetism.BoxFlux.gauss_magnetic (𝓕 : Electromagnetism.FreeSpace)
  (V : Electromagnetism.ElectromagneticPotential) (t : Time) (a b : Fin 3 → ℝ) (hab : a ≤ b)
  (hV : ContDiff ℝ 2 (V.val 3)) :
  PhyslibElectromagnetism.BoxFlux.outward
      (Electromagnetism.ElectromagneticPotential.magneticField 𝓕.c V t) a b =
    0
```

Hypotheses:

- `hab : a ≤ b`
- `hV : ContDiff ℝ 2 (V.val 3)`

### `PhyslibElectromagnetism.BoxFlux.uniform_pair`

A uniform field contributes equal positive-axis fluxes on opposite faces.

```lean
theorem PhyslibElectromagnetism.BoxFlux.uniform_pair (v : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ)
  (i : Fin 3) :
  PhyslibElectromagnetism.BoxFlux.face (fun x => v) a b i (b i) =
    PhyslibElectromagnetism.BoxFlux.face (fun x => v) a b i (a i)
```

### `PhyslibElectromagnetism.BoxFlux.uniform_outward`

A uniform field has zero outward flux, even when its face integrals are nonzero.

```lean
theorem PhyslibElectromagnetism.BoxFlux.uniform_outward (v : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3 → ℝ) :
  PhyslibElectromagnetism.BoxFlux.outward (fun x => v) a b = 0
```

### `PhyslibElectromagnetism.BoxFlux.affine`

In Cartesian coordinates Fᵢ(x) = vᵢ + k xᵢ. For an electric field v is in
V/m and the common gradient k is in V/m².

```lean
def PhyslibElectromagnetism.BoxFlux.affine (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (x : Space) :
  EuclideanSpace ℝ (Fin 3)
```

Definition:

```lean
noncomputable def affine (v : Vec) (k : ℝ) (x : Space 3) : Vec :=
  v + k • Space.basis.repr x
```

### `PhyslibElectromagnetism.BoxFlux.affine_div`

The affine example has constant divergence 3k.

```lean
theorem PhyslibElectromagnetism.BoxFlux.affine_div (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (x : Space) :
  Space.div (PhyslibElectromagnetism.BoxFlux.affine v k) x = 3 * k
```

### `PhyslibElectromagnetism.BoxFlux.affine_face`

Direct integration of an affine field on one face of an ordered box
gives its constant normal component times the transverse area.

```lean
theorem PhyslibElectromagnetism.BoxFlux.affine_face (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (a b : Fin 3 → ℝ)
  (hab : a ≤ b) (i : Fin 3) (s : ℝ) :
  PhyslibElectromagnetism.BoxFlux.face (PhyslibElectromagnetism.BoxFlux.affine v k) a b i s =
    (∏ j, (b (i.succAbove j) - a (i.succAbove j))) * (v.ofLp i + k * s)
```

Hypotheses:

- `hab : a ≤ b`

### `PhyslibElectromagnetism.BoxFlux.affine_pair`

Each opposing pair of an ordered box contributes k times the volume.
The common offset v cancels exactly.

```lean
theorem PhyslibElectromagnetism.BoxFlux.affine_pair (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (a b : Fin 3 → ℝ)
  (hab : a ≤ b) (i : Fin 3) :
  PhyslibElectromagnetism.BoxFlux.face (PhyslibElectromagnetism.BoxFlux.affine v k) a b i (b i) -
      PhyslibElectromagnetism.BoxFlux.face (PhyslibElectromagnetism.BoxFlux.affine v k) a b i
        (a i) =
    k * ∏ j, (b j - a j)
```

Hypotheses:

- `hab : a ≤ b`

### `PhyslibElectromagnetism.BoxFlux.affine_outward`

Summing all six faces gives 3k times the volume of the ordered box.

```lean
theorem PhyslibElectromagnetism.BoxFlux.affine_outward (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ)
  (a b : Fin 3 → ℝ) (hab : a ≤ b) :
  PhyslibElectromagnetism.BoxFlux.outward (PhyslibElectromagnetism.BoxFlux.affine v k) a b =
    3 * k * ∏ j, (b j - a j)
```

Hypotheses:

- `hab : a ≤ b`

### `PhyslibElectromagnetism.BoxFlux.affine_gauss`

The affine example realises a uniform density 3kε₀ on every ordered
box. This checks the electric Gauss constraint without prescribing the
remaining Maxwell data or imposing decay at infinity.

```lean
theorem PhyslibElectromagnetism.BoxFlux.affine_gauss (𝓕 : Electromagnetism.FreeSpace)
  (v : EuclideanSpace ℝ (Fin 3)) (k : ℝ) (a b : Fin 3 → ℝ) (hab : a ≤ b) :
  PhyslibElectromagnetism.BoxFlux.outward (PhyslibElectromagnetism.BoxFlux.affine v k) a b =
    (∫ (x : Fin 3 → ℝ) in Set.Icc a b, 3 * k * 𝓕.ε₀) / 𝓕.ε₀
```

Hypotheses:

- `hab : a ≤ b`
