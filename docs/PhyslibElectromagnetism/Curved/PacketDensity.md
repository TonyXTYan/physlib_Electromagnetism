# Approximation in radial power

Module `PhyslibElectromagnetism.Curved.PacketDensity`, source [`PhyslibElectromagnetism/Curved/PacketDensity.lean`](../../../PhyslibElectromagnetism/Curved/PacketDensity.lean).

Normal convergence of the field series can be obtained while keeping
any chosen finite subset of an input fixed and attenuating the other
channels. The resulting classical Maxwell packets are dense in radial
power, and determine the unitary scattering map by continuity. This
does not assert convergence of fields for every square-summable input.

### `PhyslibElectromagnetism.Curved.SphericalWave.packet_approximation`

Approximate arbitrary square-summable input and output traces by
those of classically convergent packets. The data on any prescribed
finite set are retained exactly. Every other channel is multiplied by
a strictly positive real number at most one, preserving its phase.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.packet_approximation {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ)) :
  ∃ b,
    Filter.Tendsto b Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun s => (PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) (b s))
          Filter.atTop (nhds ((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a)) ∧
        ∀ (s : Finset ℕ),
          (∃ m n, PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM (b s) m n) ∧
            (∀ i ∈ s, ↑(b s) i = ↑a i) ∧ ∀ (i : ℕ), ∃ t, 0 < t ∧ t ≤ 1 ∧ ↑(b s) i = t • ↑a i
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.packet_dense`

Density in the input norm of the two-ended radial power space.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.packet_dense {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M) :
  Dense {a | ∃ m n, PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM a m n}
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.scattering_unique`

Any continuous rule that agrees with the outgoing radial traces
of all classical packets agrees everywhere with the unitary scattering
operator. No linearity assumption on the competing rule is needed.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.scattering_unique {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (G :
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ) →
      ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ))
  (hG : Continuous G)
  (ht :
    ∀ (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ))
      (m n : ℕ → PhyslibElectromagnetism.Curved.Scattering.Mode),
      PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM a m n →
        ∀ (i : ℕ),
          PhyslibElectromagnetism.Curved.Interaction.ports (m i) (n i) M (c i).frequency
              (nhdsWithin (2 * M) (Set.Ioi (2 * M))) ((↑(G a) i).ofLp 1) ((↑a i).ofLp 1) ∧
            PhyslibElectromagnetism.Curved.Interaction.ports (m i) (n i) M (c i).frequency
              Filter.atTop ((↑a i).ofLp 0) ((↑(G a) i).ofLp 0)) :
  G = ⇑(PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM)
```

Hypotheses:

- `hM : 0 < M`
- `hG : Continuous G`
- `ht : ∀ (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ)) (m n : ℕ → PhyslibElectromagnetism.Curved.Scattering.Mode), PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM a m n → ∀ (i : ℕ), PhyslibElectromagnetism.Curved.Interaction.ports (m i) (n i) M (c i).frequency (nhdsWithin (2 * M) (Set.Ioi (2 * M))) ((↑(G a) i).ofLp 1) ((↑a i).ofLp 1) ∧ PhyslibElectromagnetism.Curved.Interaction.ports (m i) (n i) M (c i).frequency Filter.atTop ((↑a i).ofLp 0) ((↑(G a) i).ofLp 0)`
