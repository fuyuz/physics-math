module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.Mathematics.EvolutionRemainder
public import PhysicsMath.Mathematics.MatrixExp

/-!
# The product formula

In a Banach algebra, `W (β/n)^n → exp (β X)` for every `W` with `W 0 = 1` and `W' 0 = X`. The
formula of Lie and Trotter is the case of a product of exponentials; in quantum statistical
mechanics this is the basis of transfer matrices in the direction of imaginary time. Pure
mathematics; no physical assumption is used.

## Main results
- `tendsto_pow_exp_of_hasDerivAt`: the product formula
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Filter Asymptotics
open scoped Topology

/-- **The product formula**: if `W 0 = 1` and `W` has the derivative `X` at `0`, then
`W (β/n)^n → exp (β X)`. -/
theorem tendsto_pow_exp_of_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormOneClass 𝔸] [CompleteSpace 𝔸] {W : ℝ → 𝔸} {X : 𝔸} (hW : HasDerivAt W X 0) (h0 : W 0 = 1)
    (β : ℝ) :
    Tendsto (fun n : ℕ => W (β / n) ^ n) atTop (𝓝 (NormedSpace.exp (β • X))) := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set V : ℝ → 𝔸 := fun t => NormedSpace.exp (t • X) with hV
  have hVd : HasDerivAt V X 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have hV0 : V 0 = 1 := by rw [hV]; simp only [zero_smul, NormedSpace.exp_zero]
  have ht : Tendsto (fun n : ℕ => β / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat β
  -- `W - V` is small of higher order, so `n` times its value at `β/n` tends to zero
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) * ‖W (β / n) - V (β / n)‖) atTop (𝓝 0) := by
    have h1 : (fun t => W t - V t) =o[𝓝 0] fun t : ℝ => t := by
      have h := hasDerivAt_iff_isLittleO_nhds_zero.1 (hW.sub hVd)
      simpa only [sub_self, smul_zero, sub_zero, zero_add, Pi.sub_apply, h0, hV0] using h
    have h2 := (h1.comp_tendsto ht).norm_left
    have h3 : (fun n : ℕ => β / n) =O[atTop] fun n : ℕ => ((n : ℝ))⁻¹ := by
      simp only [div_eq_mul_inv]
      exact (isBigO_refl (fun n : ℕ => ((n : ℝ))⁻¹) atTop).const_mul_left β
    have h4 := (h2.trans_isBigO h3).tendsto_div_nhds_zero
    refine h4.congr fun n => ?_
    rw [div_inv_eq_mul, mul_comm]
    rfl
  -- both factors are `1 + O(1/n)`
  have hbound : ∀ U : ℝ → 𝔸, HasDerivAt U X 0 → U 0 = 1 → ∃ C, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ‖U (β / n)‖ ≤ ‖(1 : 𝔸)‖ + C / n := by
    intro U hU hU0
    obtain ⟨c, hc0, hc⟩ := hU.isBigO_sub.exists_pos
    refine ⟨c * |β|, by positivity, ?_⟩
    filter_upwards [ht.eventually hc.bound] with n hn
    rw [hU0, sub_zero, Real.norm_eq_abs, abs_div, Nat.abs_cast] at hn
    calc ‖U (β / n)‖ = ‖1 + (U (β / n) - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : 𝔸)‖ + c * (|β| / n) := (norm_add_le _ _).trans (add_le_add le_rfl hn)
      _ = ‖(1 : 𝔸)‖ + c * |β| / n := by rw [mul_div_assoc]
  obtain ⟨C₁, hC₁, h₁⟩ := hbound W hW h0
  obtain ⟨C₂, -, h₂⟩ := hbound V hVd hV0
  set C : ℝ := max C₁ C₂ with hC
  have hC0 : 0 ≤ C := hC₁.trans (le_max_left _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hsmall.const_mul (Real.exp C))
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n hn1 hn2 hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hexp : NormedSpace.exp (β • X) = V (β / (k + 1 : ℕ)) ^ (k + 1) := by
    rw [hV]
    dsimp only
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_div_cancel₀ _ hpos.ne']
  have hM : ∀ {y C' : ℝ}, C' ≤ C → y ≤ ‖(1 : 𝔸)‖ + C' / (k + 1 : ℕ) →
      y ≤ Real.exp (C / (k + 1 : ℕ)) := fun hC' hy => by
    refine hy.trans (le_trans ?_ (Real.add_one_le_exp _))
    rw [norm_one, add_comm (C / _)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hC' hpos.le)
  have h := norm_pow_sub_pow_le (hM (le_max_left _ _) hn1) (hM (le_max_right _ _) hn2) k
  rw [hexp]
  refine h.trans ?_
  have hpow : Real.exp (C / (k + 1 : ℕ)) ^ k ≤ Real.exp C := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hpos, mul_comm C]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hC0
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity))
    (norm_nonneg (W (β / (k + 1 : ℕ)) - V (β / (k + 1 : ℕ))))
  refine this.trans_eq ?_
  push_cast
  ring

end PhysicsMath.Mathematics
