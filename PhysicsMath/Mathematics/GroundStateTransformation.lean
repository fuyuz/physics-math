module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# The ground state transformation

If `φ > 0` solves `-Δφ + Vφ = Eφ` on an open set, then every `ψ` of compact support in this set
satisfies `∫|∇ψ|² + ∫Vψ² ≥ E∫ψ²`: with `ψ = φf` the difference is `∫φ²|∇f|²`. Pure analysis; no
physical assumption is used.

## Main results
- `energy_ge_of_positive_solution`
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {U : Set (Fin d → ℝ)} {φ ψ V : (Fin d → ℝ) → ℝ} {E : ℝ}

/-- **A positive solution bounds the energy from below**: if `-Δφ + Vφ = Eφ` with `φ > 0` on the
open set `U`, then `E∫ψ² ≤ ∫|∇ψ|² + ∫Vψ²` for `ψ ∈ C²` with compact support in `U`. -/
theorem energy_ge_of_positive_solution (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hpos : ∀ x ∈ U, 0 < φ x)
    (heq : ∀ x ∈ U, -(∑ i, partialDeriv i (partialDeriv i φ) x) + V x * φ x = E * φ x)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ U) :
    Integrable (fun x => V x * ψ x ^ 2) ∧
      E * ∫ x, ψ x ^ 2
        ≤ (∫ x, ∑ i, partialDeriv i ψ x ^ 2) + ∫ x, V x * ψ x ^ 2 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have hψ0 : ∀ x ∉ tsupport ψ, ψ =ᶠ[𝓝 x] 0 := fun x hx => notMem_tsupport_iff_eventuallyEq.1 hx
  have hφd : ∀ x ∈ U, DifferentiableAt ℝ φ x := fun x hx =>
    (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hdφ : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 1 (partialDeriv i φ) x := fun x hx i =>
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  set g : (Fin d → ℝ) → ℝ := fun x => ψ x ^ 2 / φ x with hg
  set H : Fin d → (Fin d → ℝ) → ℝ := fun i x => g x * partialDeriv i φ x with hH
  have hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g x := fun x hx =>
    ((hψ1.contDiffAt).pow 2).div ((hφ.contDiffAt (hU.mem_nhds hx)).of_le one_le_two)
      (hpos x hx).ne'
  have hH0 : ∀ i, ∀ x ∉ tsupport ψ, H i =ᶠ[𝓝 x] 0 := fun i x hx => by
    filter_upwards [hψ0 x hx] with y hy
    simp [hH, hg, hy]
  have hHc : ∀ i, ContDiff ℝ 1 (H i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport ψ
    · exact (hgU x (hsub hx)).mul (hdφ x (hsub hx) i)
    · exact contDiffAt_const.congr_of_eventuallyEq (hH0 i x hx)
  have hHs : ∀ i, HasCompactSupport (H i) := fun i =>
    HasCompactSupport.intro hc fun x hx => (hH0 i x hx).eq_of_nhds
  -- the pointwise inequality
  have key : ∀ x, ∑ i, partialDeriv i (H i) x + E * ψ x ^ 2
      ≤ ∑ i, partialDeriv i ψ x ^ 2 + V x * ψ x ^ 2 := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    swap
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h1 : ∀ i, partialDeriv i (H i) x = 0 := fun i => by
        simp only [partialDeriv]
        rw [(hH0 i x hx).fderiv_eq]
        simp
      simp only [h1, h0, sum_const_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sum_nonneg fun i _ => sq_nonneg _
    have hxU := hsub hx
    have hφ0 := (hpos x hxU).ne'
    have hterm : ∀ i, partialDeriv i (H i) x
        = partialDeriv i ψ x ^ 2 - (partialDeriv i ψ x - ψ x * partialDeriv i φ x / φ x) ^ 2
          + ψ x ^ 2 / φ x * partialDeriv i (partialDeriv i φ) x := by
      intro i
      have hψd := (hψ1.differentiable one_ne_zero x).hasFDerivAt
      have hg' := ((hψd.pow 2).mul ((hasDerivAt_inv hφ0).comp_hasFDerivAt x
          (hφd x hxU).hasFDerivAt))
      have hdd := ((hdφ x hxU i).differentiableAt one_ne_zero).hasFDerivAt
      have h := (hg'.mul hdd).fderiv
      have e : H i = (fun y => ψ y ^ 2) * ((fun y => y⁻¹) ∘ φ) * partialDeriv i φ := by
        funext y
        simp [hH, hg, div_eq_mul_inv]
      rw [partialDeriv, e, h]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Pi.mul_apply, partialDeriv,
        Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul]
      field_simp
      ring
    have hsum : ∑ i, partialDeriv i (partialDeriv i φ) x = (V x - E) * φ x := by
      linear_combination -(heq x hxU)
    have hD : ψ x ^ 2 / φ x * ((V x - E) * φ x) = (V x - E) * ψ x ^ 2 := by
      field_simp
    simp only [hterm, sum_add_distrib, sum_sub_distrib]
    rw [← mul_sum, hsum, hD]
    have h0 : 0 ≤ ∑ i, (partialDeriv i ψ x - ψ x * partialDeriv i φ x / φ x) ^ 2 :=
      sum_nonneg fun i _ => sq_nonneg _
    linear_combination h0
  have hint1 : ∀ i, Integrable (partialDeriv i (H i)) := fun i =>
    (continuous_partialDeriv (hHc i)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hHs i))
  have hint2 : Integrable fun x => ψ x ^ 2 :=
    (hψ.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hint3 : ∀ i, Integrable fun x => partialDeriv i ψ x ^ 2 := fun i => by
    refine ((continuous_partialDeriv hψ1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => ?_)
    have h0 : partialDeriv i ψ x = 0 := by
      rw [partialDeriv, (hψ0 x hx).fderiv_eq]
      simp
    simp [h0]
  have hint4 : Integrable fun x => V x * ψ x ^ 2 := by
    -- on `U` the potential is `E + Δφ/φ`
    have hcont : Continuous fun x => V x * ψ x ^ 2 := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ tsupport ψ
      swap
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hψ0 x hx] with y hy
        simp [hy]
      have hxU := hsub hx
      have hV : ContinuousAt (fun y => E + (∑ i, partialDeriv i (partialDeriv i φ) y) / φ y) x := by
        refine continuousAt_const.add (ContinuousAt.div (tendsto_finsetSum _ fun i _ => ?_)
          (hφd x hxU).continuousAt (hpos x hxU).ne')
        exact (((hdφ x hxU i).fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      refine (hV.mul (hψ.continuous.continuousAt.pow 2)).congr ?_
      filter_upwards [hU.mem_nhds hxU] with y hy
      have h0 := (hpos y hy).ne'
      have e : ∑ i, partialDeriv i (partialDeriv i φ) y = (V y - E) * φ y := by
        linear_combination -(heq y hy)
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [e, mul_div_cancel_right₀ _ h0, add_sub_cancel]
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  refine ⟨hint4, ?_⟩
  have h := integral_mono ((integrable_finsetSum univ fun i _ => hint1 i).add (hint2.const_mul E))
    ((integrable_finsetSum univ fun i _ => hint3 i).add hint4) key
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_finsetSum univ fun i _ => hint1 i) (hint2.const_mul E),
    integral_add (integrable_finsetSum univ fun i _ => hint3 i) hint4,
    integral_finsetSum univ fun i _ => hint1 i, integral_const_mul,
    sum_eq_zero (fun i _ => integral_partialDeriv_eq_zero (hHc i) (hHs i) i), zero_add] at h
  exact h

end PhysicsMath.Mathematics
