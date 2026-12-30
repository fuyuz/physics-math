module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhysicsMath.Mathematics.WeakFokkerPlanck

/-!
# An integrable function is not harmonic

A function `ρ` on `ℝ^d`, `d ≥ 1`, that is integrable and weakly harmonic, `∫ ρ Δφ = 0` for every
`φ` that is `C²` with compact support, has integral `0`. Take `φ(x) = R² ψ(x/R)` with
`ψ(x) = |x|² χ(x)` for a cutoff `χ`: then `Δφ(x) = Δψ(x/R)` stays bounded and tends to `2d` as
`R → ∞`. Pure analysis; no physical assumption is used.

## Main results
- `integral_eq_zero_of_weakly_harmonic`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

/-- There is a `C²` function with compact support whose second derivatives `∂ⱼ²` at `0` are `2`:
`x ↦ |x|²` times a cutoff. -/
private theorem exists_compactSupport_secondDeriv_eq_two (d : ℕ) :
    ∃ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      ∀ j, fderiv ℝ (fderiv ℝ ψ) 0 (Pi.single j 1) (Pi.single j 1) = 2 := by
  set χ : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set P : Fin d → (Fin d → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i with hP
  set q : (Fin d → ℝ) → ℝ := fun x => ∑ i, P i x ^ 2 with hq
  set L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ := ∑ i, (P i).smulRight ((2 : ℝ) • P i) with hL
  have hqc : ContDiff ℝ 2 q := ContDiff.sum fun i _ => (P i).contDiff.pow 2
  have hdq : fderiv ℝ q = L := by
    funext x
    have h : HasFDerivAt q (L x) x := by
      refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (P i).hasFDerivAt.pow 2).congr_fderiv ?_
      rw [hL, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext v
      simp [mul_comm, mul_left_comm]
    exact h.fderiv
  refine ⟨fun x => χ x * q x, χ.contDiff.mul hqc, χ.hasCompactSupport.mul_right, fun j => ?_⟩
  have h : (fun x => χ x * q x) =ᶠ[𝓝 0] q := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_mul]
  rw [h.fderiv.fderiv_eq, hdq, L.fderiv, hL, _root_.sum_apply, _root_.sum_apply,
    Finset.sum_eq_single j]
  · simp [hP]
  · intro i _ hij
    simp [hP, hij]
  · simp

/-- **An integrable weakly harmonic function on `ℝ^d`, `d ≥ 1`, has integral `0`.** -/
theorem integral_eq_zero_of_weakly_harmonic {d : ℕ} [NeZero d] {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ)
    (h : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, (∑ j, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1)) * ρ x = 0) :
    ∫ x, ρ x = 0 := by
  obtain ⟨ψ, hψ, hψs, hψ0⟩ := exists_compactSupport_secondDeriv_eq_two d
  set Δ : (Fin d → ℝ) → ℝ := fun x =>
    ∑ j, fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1) with hΔ
  have hH : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hΔc : Continuous Δ := continuous_finsetSum _ fun j _ =>
    (hH.clm_apply continuous_const).clm_apply continuous_const
  have hΔs : HasCompactSupport Δ := HasCompactSupport.intro (hψs.fderiv ℝ |>.fderiv ℝ).isCompact
    fun x hx => by simp [hΔ, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C, hC⟩ := hΔc.bounded_above_of_compact_support hΔs
  -- `x ↦ R² ψ (x / R)` has the Laplacian of `ψ` at `x / R`
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ha
  have ha0 : ∀ n, a n ≠ 0 := fun n => inv_ne_zero (by positivity)
  set φ : ℕ → (Fin d → ℝ) → ℝ := fun n x => (a n)⁻¹ ^ 2 * ψ (a n • x) with hφ
  have hΔφ : ∀ n x, ∑ j, fderiv ℝ (fderiv ℝ (φ n)) x (Pi.single j 1) (Pi.single j 1)
      = Δ (a n • x) := by
    intro n x
    have h1 : fderiv ℝ (φ n) = fun x => (a n)⁻¹ • fderiv ℝ ψ (a n • x) := by
      funext y
      change fderiv ℝ ((a n)⁻¹ ^ 2 • fun x => ψ (a n • x)) y = _
      rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, sq, mul_assoc,
        inv_mul_cancel₀ (ha0 n), mul_one]
    have h2 : fderiv ℝ (fderiv ℝ (φ n)) x = fderiv ℝ (fderiv ℝ ψ) (a n • x) := by
      rw [h1]
      change fderiv ℝ ((a n)⁻¹ • fun x => fderiv ℝ ψ (a n • x)) x = _
      rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul,
        inv_mul_cancel₀ (ha0 n), one_smul]
    rw [h2]
  have hlim : ∀ x : Fin d → ℝ, Tendsto (fun n => Δ (a n • x)) atTop (𝓝 (2 * d)) := by
    intro x
    have h0 : Δ 0 = 2 * d := by simp [hΔ, hψ0, mul_comm]
    have ht : Tendsto (fun n => a n • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => one_div _).smul_const x
    rw [zero_smul] at ht
    exact h0 ▸ (hΔc.tendsto 0).comp ht
  have hmain : Tendsto (fun n => ∫ x, Δ (a n • x) * ρ x) atTop (𝓝 (∫ x, 2 * d * ρ x)) :=
    tendsto_integral_of_dominated_convergence (fun x => C * ‖ρ x‖)
      (fun n => (hΔc.comp (continuous_const_smul _)).aestronglyMeasurable.mul
        hρ.aestronglyMeasurable)
      (hρ.norm.const_mul C) (fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      (ae_of_all _ fun x => (hlim x).mul_const _)
  have h0 : ∫ x, 2 * d * ρ x = 0 := by
    refine tendsto_nhds_unique hmain (tendsto_const_nhds.congr fun n => ?_)
    simp only [← hΔφ]
    exact (h (φ n) (contDiff_const.mul (hψ.comp (contDiff_const_smul _)))
      ((hψs.comp_smul (ha0 n)).mul_left)).symm
  rw [integral_const_mul] at h0
  have hd : (2 : ℝ) * d ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne d))
  exact (mul_eq_zero.1 h0).resolve_left hd

end PhysicsMath.Mathematics
