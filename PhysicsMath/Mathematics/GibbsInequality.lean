module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gibbs' inequality

The product `(x - y)(log x - log y)` of positive numbers is nonnegative and vanishes only for
`x = y`, because the logarithm increases. Integrated over two Boltzmann densities
`Pᵢ = exp (-β Uᵢ)/Zᵢ` it shows that two energies whose difference has the same mean in both
states differ by a constant.

## Main results
- `sub_mul_log_sub_log_nonneg`, `eq_of_sub_mul_log_sub_log_eq_zero`
- `exists_ae_sub_eq_const_of_mean_eq`
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Mathematics

theorem sub_mul_log_sub_log_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * (log x - log y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (log_le_log hx h))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (log_le_log hy h))

theorem eq_of_sub_mul_log_sub_log_eq_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (x - y) * (log x - log y) = 0) : x = y := by
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exact log_injOn_pos hx hy (sub_eq_zero.1 h)

/-- **Two Boltzmann states with the same mean of the difference of their energies**: if the mean
of `U₁ - U₂` is the same in the states `exp (-β U₁)/Z₁` and `exp (-β U₂)/Z₂`, then `U₁ - U₂` is
constant almost everywhere. -/
theorem exists_ae_sub_eq_const_of_mean_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NeZero ν] {U₁ U₂ : Ω → ℝ} {β C : ℝ} (hβ : β ≠ 0)
    (hi₁ : Integrable (fun x => exp (-β * U₁ x)) ν)
    (hi₂ : Integrable (fun x => exp (-β * U₂ x)) ν)
    (hm : AEStronglyMeasurable (fun x => U₁ x - U₂ x) ν) (hC : ∀ x, ‖U₁ x - U₂ x‖ ≤ C)
    (hmean : (∫ x, (U₁ x - U₂ x) * exp (-β * U₁ x) ∂ν) / ∫ x, exp (-β * U₁ x) ∂ν
      = (∫ x, (U₁ x - U₂ x) * exp (-β * U₂ x) ∂ν) / ∫ x, exp (-β * U₂ x) ∂ν) :
    ∃ c, ∀ᵐ x ∂ν, U₁ x - U₂ x = c := by
  set G : Ω → ℝ := fun x => U₁ x - U₂ x with hG
  set Z₁ := ∫ x, exp (-β * U₁ x) ∂ν with hZ₁
  set Z₂ := ∫ x, exp (-β * U₂ x) ∂ν with hZ₂
  have hZ1 : 0 < Z₁ := integral_exp_pos hi₁
  have hZ2 : 0 < Z₂ := integral_exp_pos hi₂
  set P₁ : Ω → ℝ := fun x => exp (-β * U₁ x) / Z₁ with hP₁
  set P₂ : Ω → ℝ := fun x => exp (-β * U₂ x) / Z₂ with hP₂
  have hP1 : ∀ x, 0 < P₁ x := fun x => div_pos (exp_pos _) hZ1
  have hP2 : ∀ x, 0 < P₂ x := fun x => div_pos (exp_pos _) hZ2
  have hlog : ∀ x, log (P₁ x) - log (P₂ x) = -β * G x - (log Z₁ - log Z₂) := fun x => by
    simp only [hP₁, hP₂, hG]
    rw [log_div (exp_pos _).ne' hZ1.ne', log_div (exp_pos _).ne' hZ2.ne', log_exp, log_exp]
    ring
  set F : Ω → ℝ := fun x => (P₁ x - P₂ x) * (log (P₁ x) - log (P₂ x)) with hF
  have hPi₁ : Integrable P₁ ν := hi₁.div_const _
  have hPi₂ : Integrable P₂ ν := hi₂.div_const _
  have hGP₁ : Integrable (fun x => G x * P₁ x) ν := hPi₁.bdd_mul hm (ae_of_all _ hC)
  have hGP₂ : Integrable (fun x => G x * P₂ x) ν := hPi₂.bdd_mul hm (ae_of_all _ hC)
  have hFeq : F = fun x => -β * (G x * P₁ x - G x * P₂ x)
      - (log Z₁ - log Z₂) * (P₁ x - P₂ x) := by
    funext x
    simp only [hF, hlog]
    ring
  have hdiffG : Integrable (fun x => G x * P₁ x - G x * P₂ x) ν := hGP₁.sub hGP₂
  have hdiffP : Integrable (fun x => P₁ x - P₂ x) ν := hPi₁.sub hPi₂
  have hFi : Integrable F ν := hFeq ▸ (hdiffG.const_mul (-β)).sub (hdiffP.const_mul _)
  have hint : ∫ x, F x ∂ν = 0 := by
    have h1 : ∫ x, P₁ x ∂ν = 1 := by
      rw [hP₁, integral_div]; exact div_self hZ1.ne'
    have h2 : ∫ x, P₂ x ∂ν = 1 := by
      rw [hP₂, integral_div]; exact div_self hZ2.ne'
    have h3 : ∫ x, G x * P₁ x ∂ν = ∫ x, G x * P₂ x ∂ν := by
      simp only [hP₁, hP₂, ← mul_div_assoc, integral_div]
      exact hmean
    rw [hFeq, integral_sub (hdiffG.const_mul (-β)) (hdiffP.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub hGP₁ hGP₂, integral_sub hPi₁ hPi₂, h1, h2, h3]
    ring
  have hF_ae := (integral_eq_zero_iff_of_nonneg
    (fun x => sub_mul_log_sub_log_nonneg (hP1 x) (hP2 x)) hFi).1 hint
  refine ⟨-(log Z₁ - log Z₂) / β, ?_⟩
  filter_upwards [hF_ae] with x hx
  have h0 := hlog x
  rw [eq_of_sub_mul_log_sub_log_eq_zero (hP1 x) (hP2 x) hx, sub_self] at h0
  rw [eq_div_iff hβ]
  simp only [hG] at h0
  linear_combination h0

end PhysicsMath.Mathematics
