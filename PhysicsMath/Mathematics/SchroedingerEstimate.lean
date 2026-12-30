module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The error of an approximate solution of `i ħ u' = H u`

For a symmetric operator `H`, a solution of `i ħ ψ' = H ψ + r` stays within
`(1/ħ) ∫ ‖r‖` of the solution of `i ħ φ' = H φ` with the same initial value. `H` may be
unbounded: it is a linear map on a subspace.

Pure analysis; no physical assumption is used.

## Main results
- `norm_sub_le_integral_of_symmetric`
-/

@[expose] public section

open Set Complex
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The error estimate**: if `iħψ' = Hψ + r` and `iħφ' = Hφ` with a symmetric `H` and
`ψ 0 = φ 0`, then `‖ψ t - φ t‖ ≤ (1/ħ) ∫_0^t ‖r‖`. -/
theorem norm_sub_le_integral_of_symmetric {D : Submodule ℂ F} (H : D →ₗ[ℂ] F)
    (hH : ∀ x y : D, ⟪H x, (y : F)⟫_ℂ = ⟪(x : F), H y⟫_ℂ) {ħ : ℝ} (hħ : 0 < ħ) {ψ φ : ℝ → D}
    {ψ' φ' r : ℝ → F} (hr : Continuous r)
    (dψ : ∀ t, HasDerivAt (fun s => (ψ s : F)) (ψ' t) t)
    (dφ : ∀ t, HasDerivAt (fun s => (φ s : F)) (φ' t) t)
    (eψ : ∀ t, (I * ħ) • ψ' t = H (ψ t) + r t) (eφ : ∀ t, (I * ħ) • φ' t = H (φ t))
    (h0 : ψ 0 = φ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖(ψ t : F) - φ t‖ ≤ (∫ s in (0 : ℝ)..t, ‖r s‖) / ħ := by
  set u : ℝ → F := fun s => (ψ s : F) - φ s with hu
  set N : ℝ → ℝ := fun s => RCLike.re ⟪u s, u s⟫_ℂ with hN
  have Nsq : ∀ s, N s = ‖u s‖ ^ 2 := fun s => inner_self_eq_norm_sq (u s)
  have dN : ∀ s, HasDerivAt N (2 * RCLike.re ⟪u s, ψ' s - φ' s⟫_ℂ) s := fun s => by
    have du : HasDerivAt u (ψ' s - φ' s) s := (dψ s).sub (dφ s)
    refine (RCLike.reCLM.hasFDerivAt.comp_hasDerivAt s (du.inner ℂ du)).congr_deriv ?_
    simp only [map_add, RCLike.reCLM_apply]
    rw [inner_re_symm (ψ' s - φ' s), two_mul]
  have bound : ∀ s, 2 * RCLike.re ⟪u s, ψ' s - φ' s⟫_ℂ ≤ 2 * (‖u s‖ * ‖r s‖) / ħ := by
    intro s
    have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
    have ev : ψ' s - φ' s = (-I / ħ) • (H (ψ s - φ s) + r s) := by
      have e : (I * ħ) • (ψ' s - φ' s) = H (ψ s - φ s) + r s := by
        rw [smul_sub, eψ, eφ, map_sub]
        abel
      rw [← e, smul_smul]
      have : -I / (ħ : ℂ) * (I * ħ) = 1 := by
        field_simp
        rw [I_sq, neg_neg]
      rw [this, one_smul]
    have real : (⟪u s, H (ψ s - φ s)⟫_ℂ).im = 0 := by
      have c : (starRingEnd ℂ) ⟪u s, H (ψ s - φ s)⟫_ℂ = ⟪u s, H (ψ s - φ s)⟫_ℂ := by
        rw [inner_conj_symm]
        have e : u s = ((ψ s - φ s : D) : F) := by rw [hu, Submodule.coe_sub]
        rw [e, hH]
      exact conj_eq_iff_im.1 c
    have val : RCLike.re ⟪u s, ψ' s - φ' s⟫_ℂ = (⟪u s, r s⟫_ℂ).im / ħ := by
      rw [ev, inner_smul_right, inner_add_right]
      have e : -I / (ħ : ℂ) = ((ħ⁻¹ : ℝ) : ℂ) * -I := by
        push_cast
        ring
      rw [e, RCLike.re_to_complex, mul_assoc, re_ofReal_mul, neg_mul, neg_re, I_mul_re, neg_neg,
        add_im, real, zero_add, inv_mul_eq_div]
    have le : (⟪u s, r s⟫_ℂ).im ≤ ‖u s‖ * ‖r s‖ :=
      ((le_abs_self _).trans (abs_im_le_norm _)).trans (norm_inner_le_norm _ _)
    rw [val, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le hħ.le) zero_le_two
  set R : ℝ → ℝ := fun s => (∫ x in (0 : ℝ)..s, ‖r x‖) / ħ with hR
  have dR : ∀ s, HasDerivAt R (‖r s‖ / ħ) s := fun s =>
    (hr.norm.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const ħ
  have N0 : N 0 = 0 := by
    rw [Nsq, hu]
    simp [h0]
  have key : ∀ ε > 0, ‖u t‖ ≤ √ε + R t := by
    intro ε hε
    have pos : ∀ s, 0 < N s + ε := fun s => by
      rw [Nsq]
      positivity
    have dg : ∀ s, HasDerivAt (fun s => √(N s + ε) - R s)
        (2 * RCLike.re ⟪u s, ψ' s - φ' s⟫_ℂ / (2 * √(N s + ε)) - ‖r s‖ / ħ) s := fun s =>
      (((dN s).add_const ε).sqrt (pos s).ne').sub (dR s)
    have anti : Antitone fun s => √(N s + ε) - R s := by
      refine antitone_of_hasDerivAt_nonpos dg fun s => ?_
      have q : 0 < √(N s + ε) := Real.sqrt_pos.2 (pos s)
      have le : ‖u s‖ ≤ √(N s + ε) := Real.le_sqrt_of_sq_le (by
        rw [Nsq]
        linarith)
      rw [Pi.zero_apply, sub_nonpos, div_le_iff₀ (mul_pos two_pos q)]
      refine (bound s).trans ?_
      have e : ‖r s‖ / ħ * (2 * √(N s + ε)) = 2 * (√(N s + ε) * ‖r s‖) / ħ := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right le (norm_nonneg _)) zero_le_two) hħ.le
    have h := anti ht
    have R0 : R 0 = 0 := by rw [hR]; simp
    simp only [N0, zero_add, R0, sub_zero] at h
    have le : ‖u t‖ ≤ √(N t + ε) := Real.le_sqrt_of_sq_le (by
      rw [Nsq]
      linarith)
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε ^ 2) (pow_pos hε 2)
  rw [Real.sqrt_sq hε.le, add_comm] at h
  exact h

end PhysicsMath.Mathematics
