# Polar components of the two Maxwell profiles

Module `PhyslibElectromagnetism.Curved.CapProfiles`, source [`PhyslibElectromagnetism/Curved/CapProfiles.lean`](../../../PhyslibElectromagnetism/Curved/CapProfiles.lean).

In (V,U,X,Y) the height squared is Z = 1−X²−Y². Write the
magnetic profile as height times b. Reversing both the height
and the projection orientation leaves the physical flux unchanged.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap`

Six regular components on a cap in the order VU,VX,VY,UX,UY,XY.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap (d a S B L U V X Y f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def cap (d a S B L U V X Y f b : ℝ) :=
  skew (-((S-U*V*L)/d)*f)
    (-(a*L/d)*U*b*X + a*U*f*Y) (-(a*L/d)*U*b*Y - a*U*f*X)
    (a*V*f*Y) (-a*V*f*X) (B*b)
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disc`

Components evaluated on the disk.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disc (M a h : ℝ) (x : SpaceTime) (f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def disc (M a h : ℝ) (x : SpaceTime 3) (f b : ℝ) :=
  let r := radius h x
  cap (h-M) a (axisScale a h x) (r^2+a^2) (r+h) (x U₁) (x V₀) (x Z₂) (x P₃) f b
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.eCap`

The electric profile.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.eCap (a Q h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def eCap (a Q h : ℝ) (x : SpaceTime 3) :=
  Q*(radius h x^2-a^2*heightSq x)/axisScale a h x^2
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.bCap`

The magnetic profile with the height factor removed.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.bCap (a Q h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def bCap (a Q h : ℝ) (x : SpaceTime 3) :=
  2*a*Q*radius h x/axisScale a h x^2
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.scaledDual`

Dual field in the positive-height projection, scaled by √Z.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.scaledDual (M a Q h : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def scaledDual (M a Q h : ℝ) (x : SpaceTime 3) :=
  disc M a h x (heightSq x * bCap a Q h x) (-eCap a Q h x)
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual`

Local dual field on the disk.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual (M a Q h : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def capDual (M a Q h : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  scaledDual M a Q h x i j / Real.sqrt (heightSq x)
```
