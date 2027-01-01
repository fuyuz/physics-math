module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.DualCoupling

/-!
# The one-particle energies of the two-dimensional Ising model

The energy `ε(q) ≥ 0` of the fermion of momentum `q`, defined by Onsager's relation
`cosh ε(q) = cosh 2K₁* cosh 2K₂ - sinh 2K₁* sinh 2K₂ cos q`, with the dual coupling `K₁*` of the
coupling `K₁` between rows.

## Physical assumptions
None: these are properties of the function that the diagonalization of the transfer matrix
(`Spectrum`) produces.

## Main definitions
- `onsagerEnergy`: `ε(q)`

## Main results
- `cosh_onsagerEnergy`: Onsager's relation
- `onsagerEnergy_pos`: a gap for `cos q ≠ 1`
- `onsagerEnergy_le`: `ε(q) ≤ 2K₁* + 2K₂`

## References
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.IsingModel

/-- The right-hand side of Onsager's relation for `cosh ε(q)`. -/
noncomputable def dispersionArg (K₁ K₂ q : ℝ) : ℝ :=
  cosh (2 * dualCoupling K₁) * cosh (2 * K₂)
    - sinh (2 * dualCoupling K₁) * sinh (2 * K₂) * cos q

/-- The **one-particle energy** `ε(q) ≥ 0` of momentum `q`. -/
noncomputable def onsagerEnergy (K₁ K₂ q : ℝ) : ℝ := arcosh (dispersionArg K₁ K₂ q)

variable {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)

include hK₁

private theorem sinh_dual_pos : 0 < sinh (2 * dualCoupling K₁) :=
  sinh_pos_iff.mpr (mul_pos two_pos (dualCoupling_pos hK₁))

theorem cosh_sub_le_dispersionArg (hK₂ : 0 ≤ K₂) (q : ℝ) :
    cosh (2 * dualCoupling K₁ - 2 * K₂) ≤ dispersionArg K₁ K₂ q := by
  have hs : 0 ≤ sinh (2 * dualCoupling K₁) * sinh (2 * K₂) :=
    mul_nonneg (sinh_dual_pos hK₁).le (sinh_nonneg_iff.mpr (by positivity))
  rw [dispersionArg, cosh_sub]
  have := mul_le_mul_of_nonneg_left (cos_le_one q) hs
  linarith

theorem one_le_dispersionArg (hK₂ : 0 ≤ K₂) (q : ℝ) : 1 ≤ dispersionArg K₁ K₂ q :=
  (one_le_cosh _).trans (cosh_sub_le_dispersionArg hK₁ hK₂ q)

theorem one_lt_dispersionArg (hK₂ : 0 ≤ K₂) {q : ℝ} (hq : cos q ≠ 1) :
    1 < dispersionArg K₁ K₂ q := by
  rcases hK₂.eq_or_lt with h | h
  · rw [dispersionArg, ← h, mul_zero, cosh_zero, sinh_zero, mul_one, mul_zero, zero_mul, sub_zero]
    exact one_lt_cosh.mpr (mul_pos two_pos (dualCoupling_pos hK₁)).ne'
  · have hs : 0 < sinh (2 * dualCoupling K₁) * sinh (2 * K₂) :=
      mul_pos (sinh_dual_pos hK₁) (sinh_pos_iff.mpr (by positivity))
    have h1 := mul_lt_mul_of_pos_left ((cos_le_one q).lt_of_ne hq) hs
    have h2 := one_le_cosh (2 * dualCoupling K₁ - 2 * K₂)
    rw [cosh_sub] at h2
    rw [dispersionArg]
    linarith

theorem cosh_onsagerEnergy (hK₂ : 0 ≤ K₂) (q : ℝ) :
    cosh (onsagerEnergy K₁ K₂ q) = dispersionArg K₁ K₂ q :=
  cosh_arcosh (one_le_dispersionArg hK₁ hK₂ q)

theorem onsagerEnergy_nonneg (hK₂ : 0 ≤ K₂) (q : ℝ) : 0 ≤ onsagerEnergy K₁ K₂ q :=
  arcosh_nonneg (one_le_dispersionArg hK₁ hK₂ q)

theorem onsagerEnergy_pos (hK₂ : 0 ≤ K₂) {q : ℝ} (hq : cos q ≠ 1) : 0 < onsagerEnergy K₁ K₂ q :=
  arcosh_pos (one_lt_dispersionArg hK₁ hK₂ hq)

/-- The energies are bounded by `2K₁* + 2K₂`. -/
theorem onsagerEnergy_le (hK₂ : 0 ≤ K₂) (q : ℝ) :
    onsagerEnergy K₁ K₂ q ≤ 2 * dualCoupling K₁ + 2 * K₂ := by
  have h0 : 0 ≤ 2 * dualCoupling K₁ + 2 * K₂ := by
    have := dualCoupling_pos hK₁
    positivity
  have h : dispersionArg K₁ K₂ q ≤ cosh (2 * dualCoupling K₁ + 2 * K₂) := by
    have hs : 0 ≤ sinh (2 * dualCoupling K₁) * sinh (2 * K₂) :=
      mul_nonneg (sinh_dual_pos hK₁).le (sinh_nonneg_iff.mpr (by positivity))
    rw [dispersionArg, cosh_add]
    have := mul_le_mul_of_nonneg_left (neg_one_le_cos q) hs
    linarith
  rw [onsagerEnergy, ← arcosh_cosh h0]
  exact (arcosh_le_arcosh (zero_lt_one.trans_le (one_le_dispersionArg hK₁ hK₂ q))
    (cosh_pos _)).mpr h

theorem continuous_onsagerEnergy (hK₂ : 0 ≤ K₂) : Continuous (onsagerEnergy K₁ K₂) :=
  continuousOn_arcosh.comp_continuous (by unfold dispersionArg; fun_prop)
    fun q => one_le_dispersionArg hK₁ hK₂ q

end PhysicsMath.StatisticalMechanics.IsingModel
