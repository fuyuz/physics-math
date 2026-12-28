module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Relaxation.Moments

/-!
# Fluctuations in equilibrium in a uniformly convex potential

In the Boltzmann distribution `π ∝ e^{-U/T}` of a uniformly convex potential, integration by parts
gives `∫ (x - a)·∇U dπ = dT` for every point `a` (in `d` dimensions). Taken at the minimum `x*` of
`U`, this bounds the fluctuations: `∫ |x - x*|² dπ ≤ dT/λ`. The bound is attained by the harmonic
potential (`Harmonic.lean`).

## Physical assumptions
None beyond the Boltzmann distribution. The potential is an input of class `C¹`, uniformly convex,
with a Lipschitz continuous force `F = -∇U`, and `T > 0`.

## Main results
- `integral_sum_sub_mul_force_positionGibbs`: `∫ (x - a)·∇U dπ = dT`
- `exists_min_of_uniformlyConvex`: the potential has a minimum, where the force vanishes
- `integral_sum_sq_sub_positionGibbs_le`: `∫ |x - x*|² dπ ≤ dT/λ`

## References
- D. Bakry, M. Émery, *Diffusions hypercontractives*, Lecture Notes in Mathematics **1123**, 177
  (1985)
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {T lam : ℝ}

/-- A function that is bounded by a polynomial in `‖x‖` is integrable against `e^{-U/T}`. -/
private theorem integrable_mul_boltzmannWeight (hT : 0 < T) (hlam : 0 < lam)
    (hU : ContDiff ℝ 1 U) (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hc : IsUniformlyConvexForce lam F) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (a b c : ℝ)
    (h : ∀ x, |g x| ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) :
    Integrable fun x => g x * boltzmannWeight T U x := by
  have hi := integrable_norm_pow_mul_boltzmannWeight (F := F) hT hlam hU hFU hc
  refine Integrable.mono' ((((hi 0).const_mul a).add ((hi 1).const_mul b)).add
    ((hi 2).const_mul c)) (hg.mul (contDiff_boltzmannWeight T hU).continuous).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h0 : 0 < boltzmannWeight T U x := Real.exp_pos _
  simp only [Pi.add_apply, pow_zero, one_mul, pow_one]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
  exact (mul_le_mul_of_nonneg_right (h x) h0.le).trans_eq (by ring)

/-- **Integration by parts in equilibrium**: `∫ (x - a)·∇U dπ = dT`, that is,
`∫ ∑ (xᵢ - aᵢ) (-Fᵢ(x)) dπ = dT`, for every point `a`. -/
theorem integral_sum_sub_mul_force_positionGibbs (hT : 0 < T) (hlam : 0 < lam)
    (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (a : Fin d → ℝ) :
    Integrable (fun x => ∑ i, (x i - a i) * -F x i) (positionGibbs T U) ∧
      ∫ x, ∑ i, (x i - a i) * -F x i ∂positionGibbs T U = d * T := by
  set ρ := boltzmannWeight T U with hρ
  have hZ : Integrable ρ := integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_boltzmannWeight T hU
  have hcoord : ∀ (i : Fin d) (x : Fin d → ℝ), |x i - a i| ≤ ‖x‖ + ‖a‖ := fun i x => by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm a i))
  have hforce : ∀ (i : Fin d) (x : Fin d → ℝ), |F x i| ≤ ‖F 0‖ + K * ‖x‖ := fun i x => by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm (F x) i).trans ((norm_le_insert' (F x) (F 0)).trans ?_)
    have h := hF.norm_sub_le x 0
    rw [sub_zero] at h
    linarith
  have hcont : ∀ i : Fin d, Continuous fun x : Fin d → ℝ => x i - a i := fun i =>
    (continuous_apply i).sub continuous_const
  have hFc : ∀ i : Fin d, Continuous fun x => F x i := fun i =>
    (continuous_apply i).comp hF.continuous
  have i1 : ∀ i : Fin d, Integrable fun x => (x i - a i) * -F x i * ρ x := by
    intro i
    refine integrable_mul_boltzmannWeight (F := F) hT hlam hU hFU hc
      (g := fun x => (x i - a i) * -F x i) ((hcont i).mul (hFc i).neg)
      (‖a‖ * ‖F 0‖) (‖F 0‖ + K * ‖a‖) K fun x => ?_
    rw [abs_mul, abs_neg]
    exact (mul_le_mul (hcoord i x) (hforce i x) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have i2 : ∀ i : Fin d, Integrable fun x => (x i - a i) * ρ x := fun i =>
    integrable_mul_boltzmannWeight (F := F) hT hlam hU hFU hc
      (g := fun x => x i - a i) (hcont i) ‖a‖ 1 0 fun x => (hcoord i x).trans_eq (by ring)
  have hibp : ∀ i : Fin d, ∫ x, (x i - a i) * -F x i * ρ x = T * ∫ x, ρ x := by
    intro i
    have hf : ∀ x : Fin d → ℝ, HasFDerivAt (fun x : Fin d → ℝ => x i - a i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := fun x =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
        (x := x)).sub_const (a i)
    have hfd : ∀ x : Fin d → ℝ,
        fderiv ℝ (fun x : Fin d → ℝ => x i - a i) x (Pi.single i 1) = 1 := fun x => by
      rw [(hf x).fderiv]
      simp
    have hρd : ∀ x, fderiv ℝ ρ x (Pi.single i 1) = T⁻¹ * (F x i * ρ x) := fun x => by
      rw [hρ, fderiv_boltzmannWeight T hU, hFU]
      ring
    have hmul : ∀ x, (x i - a i) * (T⁻¹ * (F x i * ρ x))
        = -T⁻¹ * ((x i - a i) * -F x i * ρ x) := fun x => by ring
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x : Fin d → ℝ => x i - a i) (g := ρ) (v := Pi.single i 1)
      (by simpa only [hfd, one_mul] using hZ)
      (by simpa only [hρd, hmul] using (i1 i).const_mul (-T⁻¹)) (i2 i)
      (fun x _ => (hf x).differentiableAt) (fun x _ => hρ1.differentiable one_ne_zero x)
    simp only [hfd, hρd, hmul, one_mul, integral_const_mul] at h
    have hT0 := hT.ne'
    have e : (fun x => (x i - a i) * -F x i * ρ x)
        = fun x => -((x i - a i) * F x i * ρ x) := funext fun x => by ring
    simp only [e, integral_neg] at h ⊢
    field_simp at h
    linear_combination -h
  have hsum : ∀ x, ρ x * ∑ i, (x i - a i) * -F x i = ∑ i, (x i - a i) * -F x i * ρ x := by
    intro x
    rw [mul_comm, Finset.sum_mul]
  have hweight : Integrable fun x => ρ x * ∑ i, (x i - a i) * -F x i := by
    simp only [hsum]
    exact integrable_finsetSum _ fun i _ => i1 i
  refine ⟨(integrable_tilted_iff hZ _).2 hweight, ?_⟩
  have hZ0 : 0 < ∫ x, ρ x := integral_exp_pos hZ
  have heq : ∀ x, (Real.exp (-U x / T) / ∫ y, Real.exp (-U y / T)) • (∑ i, (x i - a i) * -F x i)
      = (∫ y, ρ y)⁻¹ * (ρ x * ∑ i, (x i - a i) * -F x i) := by
    intro x
    change (ρ x / ∫ y, ρ y) * _ = _
    ring
  rw [positionGibbs, integral_tilted]
  simp only [heq]
  rw [integral_const_mul]
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp only [hibp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **A uniformly convex potential has a minimum**, and the force vanishes there. -/
theorem exists_min_of_uniformlyConvex (hlam : 0 < lam) (hU : ContDiff ℝ 1 U)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F) :
    ∃ xs, (∀ x, U xs ≤ U x) ∧ F xs = 0 := by
  have hlow : ∀ x, U 0 - ∑ i, F 0 i ^ 2 / lam + lam / 4 * ‖x‖ ^ 2 - lam / 4 ≤ U x := by
    intro x
    have h := le_potential_of_uniformlyConvex (hU.differentiable one_ne_zero) hFU hc x
    have h1 : -∑ i, F 0 i ^ 2 / lam - lam / 4 * ∑ i, x i ^ 2 ≤ ∑ i, -F 0 i * x i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : -F 0 i * x i - (-(F 0 i ^ 2 / lam) - lam / 4 * x i ^ 2)
          = (F 0 i - lam / 2 * x i) ^ 2 / lam := by
        have := hlam.ne'
        field_simp
        ring
      have h3 : 0 ≤ (F 0 i - lam / 2 * x i) ^ 2 / lam := by positivity
      linarith
    have h4 := norm_pow_le_one_add_sum_sq_pow x 2
    have h5 : ‖x‖ ^ 2 - 1 ≤ ∑ i, x i ^ 2 := by
      have hR : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : (‖x‖ ^ 2) ≤ (1 + ∑ i, x i ^ 2) ^ 1 := by
        rw [pow_one]
        have hn : ‖x‖ ≤ √(∑ i, x i ^ 2) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
            rw [Real.norm_eq_abs]
            exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (Real.sq_sqrt hR).le).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [pow_one] at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ lam / 4 by positivity)
    linarith
  have htop : Tendsto U (cocompact _) atTop := by
    refine tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity) ?_)))
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop)
  obtain ⟨xs, hxs⟩ := hU.continuous.exists_forall_le htop
  refine ⟨xs, hxs, funext fun i => ?_⟩
  have hmin : IsLocalMin U xs := Eventually.of_forall hxs
  rw [hFU, hmin.fderiv_eq_zero]
  simp

/-- **The fluctuations in equilibrium are bounded by the convexity**: `∫ |x - x*|² dπ ≤ dT/λ` for
the point `x*` at which the force vanishes, the minimum of the potential. -/
theorem integral_sum_sq_sub_positionGibbs_le (hT : 0 < T) (hlam : 0 < lam)
    (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    {xs : Fin d → ℝ} (hxs : F xs = 0) :
    Integrable (fun x => ∑ i, (x i - xs i) ^ 2) (positionGibbs T U) ∧
      ∫ x, ∑ i, (x i - xs i) ^ 2 ∂positionGibbs T U ≤ d * T / lam := by
  obtain ⟨hi, h⟩ := integral_sum_sub_mul_force_positionGibbs hT hlam hU hF hFU hc xs
  have hle : ∀ x, lam * ∑ i, (x i - xs i) ^ 2 ≤ ∑ i, (x i - xs i) * -F x i := by
    intro x
    have h := hc x xs
    have heq : ∑ i, (x i - xs i) * -F x i = -∑ i, (F x i - F xs i) * (x i - xs i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxs, Pi.zero_apply]
      ring
    rw [heq]
    linear_combination h
  have h0 : ∀ x : Fin d → ℝ, 0 ≤ ∑ i, (x i - xs i) ^ 2 := fun x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : Integrable (fun x => ∑ i, (x i - xs i) ^ 2) (positionGibbs T U) := by
    refine Integrable.mono' (hi.const_mul lam⁻¹)
      (by fun_prop : Continuous fun x : Fin d → ℝ => ∑ i, (x i - xs i) ^ 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x), inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
    exact hle x
  refine ⟨hsq, ?_⟩
  have hmono := integral_mono (hsq.const_mul lam) hi hle
  rw [integral_const_mul, h] at hmono
  rw [le_div_iff₀ hlam, mul_comm]
  exact hmono

end PhysicsMath.StatisticalMechanics.BrownianMotion
