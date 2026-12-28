module

public import PhysicsMath.GaugeTheory.Lattice.IsingGauge
public import PhysicsMath.GaugeTheory.Lattice.TwoDimensions.Wilson

/-!
# The two-dimensional gauge theory of Ising spins

For the group `ℤ₂` in two dimensions the Wilson loop of a rectangle of area `A` is `(tanh β)^A`:
the charges are confined at every temperature.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main results
- `plaquetteRatio_signRep`: `c(β) = tanh β`
- `expectation_wilsonLoop_signRep_two`: `⟨W_C⟩ = (tanh β)^(R T)`

## References
- F. J. Wegner, *Duality in generalized Ising models and phase transitions without local order
  parameters*, J. Math. Phys. 12, 2259 (1971)
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice

/-- The Haar mean on `ℤ₂` is the average over the two elements. -/
theorem integral_haarProb_intUnits (f : ℤˣ → ℝ) :
    ∫ u, f u ∂haarProb ℤˣ = (f 1 + f (-1)) / 2 := by
  have hf : ∀ g : ℤˣ → ℝ, Integrable g (haarProb ℤˣ) := fun g =>
    (continuous_of_discreteTopology (f := g)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : ∀ u : ℤˣ, f u + f (-1 * u) = f 1 + f (-1) := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [add_comm]
  have h : ∫ u, f u + f (-1 * u) ∂haarProb ℤˣ = f 1 + f (-1) := by
    simp only [hsum, integral_const, probReal_univ, one_smul]
  rw [integral_add (hf _) (hf _), integral_mul_left_eq_self] at h
  linarith

theorem plaquetteIntegral_signRep (β : ℝ) :
    Box.plaquetteIntegral signRep β = exp β * cosh β := by
  rw [Box.plaquetteIntegral, integral_haarProb_intUnits, boltzmann_signRep, boltzmann_signRep,
    cosh_eq]
  simp
  ring

/-- For `ℤ₂` the ratio of a plaquette is `tanh β`. -/
theorem plaquetteRatio_signRep (β : ℝ) : Box.plaquetteRatio signRep β = (tanh β : ℂ) := by
  have h : ∫ g, boltzmann signRep β g * signValue g ∂haarProb ℤˣ = exp β * sinh β := by
    rw [integral_haarProb_intUnits, boltzmann_signRep, boltzmann_signRep, sinh_eq]
    simp
    ring
  have hnum : ∫ g, (boltzmann signRep β g : ℂ) * character signRep g ∂haarProb ℤˣ
      = ((exp β * sinh β : ℝ) : ℂ) := by
    rw [← h, ← integral_complex_ofReal]
    simp only [character_signRep, Complex.ofReal_mul]
  rw [Box.plaquetteRatio, hnum, plaquetteIntegral_signRep, Nat.cast_one, one_mul,
    ← Complex.ofReal_div, mul_div_mul_left _ _ (exp_ne_zero _), tanh_eq_sinh_div_cosh]

/-- **The two-dimensional `ℤ₂` gauge theory**: the Wilson loop of an `R × T` rectangle is
`(tanh β)^(R T)`. -/
theorem expectation_wilsonLoop_signRep_two {L : ℕ} (β : ℝ) (a : Box.Site 2 L) {R T : ℕ}
    (hR : (a 0 : ℕ) + R ≤ L) (hT : (a 1 : ℕ) + T ≤ L) :
    expectation signRep (Box.boxLattice 2 L) β
        (wilsonLoop signRep (Box.rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT))
      = (tanh β : ℂ) ^ (R * T) := by
  have hirr : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
      (∀ g, M * repMatrix signRep g = repMatrix signRep g * M) → ∃ c : ℂ, M = c • 1 :=
    fun M _ => ⟨M 0 0, by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp⟩
  rw [Box.expectation_wilsonLoop_rectangle continuous_signRep hirr a hR hT,
    plaquetteRatio_signRep, Nat.cast_one, one_mul]

end PhysicsMath.GaugeTheory.Lattice
