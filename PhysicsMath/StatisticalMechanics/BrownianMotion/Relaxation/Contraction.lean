module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Basic

/-!
# Convex potentials: two particles with the same noise approach each other

A Brownian particle with strong friction in the force field `F = -∇U` of a uniformly convex
potential, `(∇U(x) - ∇U(y))·(x - y) ≥ λ|x - y|²`. Two particles that feel the same random force,
started at `x₀` and `y₀`, satisfy `|X_t - Y_t| ≤ e^{-λt/γ} |x₀ - y₀|` for every path of the noise:
the noise cancels in the difference, which is therefore differentiable although the paths are not.
Lengths are Euclidean.

## Physical assumptions
The equation of motion for strong friction (`ForceField/Basic.lean`). The force field is an input
that is assumed continuous and uniformly confining (`IsUniformlyConvexForce`).

Not covered: inertia (relaxation of the Langevin equation with small friction), forces that do not
derive from a uniformly convex potential, such as potentials with several wells.

## Main definitions
- `IsUniformlyConvexForce λ F`: `(F(x) - F(y))·(x - y) ≤ -λ|x - y|²`

## Main results
- `IsOverdampedMotion.norm_toLp_sub_le`: the contraction

## References
- D. Bakry, M. Émery, *Diffusions hypercontractives*, Lecture Notes in Mathematics **1123**, 177
  (1985)
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open WithLp (toLp)

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {w X Y : ℝ → Fin d → ℝ} {x₀ y₀ : Fin d → ℝ}
  {γ σ lam t : ℝ}

/-- **A uniformly confining force**: `(F(x) - F(y))·(x - y) ≤ -λ|x - y|²`. For `F = -∇U` this is
uniform convexity of the potential `U` with the constant `λ`. -/
def IsUniformlyConvexForce (lam : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ x y, ∑ i, (F x i - F y i) * (x i - y i) ≤ -lam * ∑ i, (x i - y i) ^ 2

/-- **Two particles with the same noise approach each other**, for every path `w` of the random
force: `|X_t - Y_t| ≤ e^{-λt/γ} |x₀ - y₀|`. -/
theorem IsOverdampedMotion.norm_toLp_sub_le (hX : IsOverdampedMotion γ σ F w x₀ X)
    (hY : IsOverdampedMotion γ σ F w y₀ Y) (hF : Continuous F)
    (hc : IsUniformlyConvexForce lam F) (hγ : 0 < γ) (ht : 0 ≤ t) :
    ‖toLp 2 (X t - Y t)‖ ≤ Real.exp (-(lam / γ) * t) * ‖toLp 2 (x₀ - y₀)‖ := by
  -- the difference, extended to all times
  set G : ℝ → Fin d → ℝ := fun s => γ⁻¹ • F (X (max s 0)) - γ⁻¹ • F (Y (max s 0)) with hG
  have hmax : Continuous fun s : ℝ => max s 0 := continuous_id.max continuous_const
  have hXc : Continuous fun s => X (max s 0) :=
    hX.continuousOn.comp_continuous hmax fun s => le_max_right s 0
  have hYc : Continuous fun s => Y (max s 0) :=
    hY.continuousOn.comp_continuous hmax fun s => le_max_right s 0
  have hGc : Continuous G :=
    ((hF.comp hXc).const_smul γ⁻¹).sub ((hF.comp hYc).const_smul γ⁻¹)
  set g : ℝ → Fin d → ℝ := fun s => (x₀ - y₀) + ∫ r in 0..s, G r with hg
  have hgd : ∀ s, HasDerivAt g (G s) s := fun s =>
    (hGc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _
  have hgZ : ∀ s, 0 ≤ s → g s = X s - Y s := by
    intro s hs
    have hint : ∀ Z : ℝ → Fin d → ℝ, (Continuous fun r => Z (max r 0)) →
        (∫ r in 0..s, γ⁻¹ • F (Z (max r 0))) = ∫ r in 0..s, γ⁻¹ • F (Z r) := by
      intro Z _
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs] at hr
      simp only [max_eq_left hr.1]
    have hi : ∀ Z : ℝ → Fin d → ℝ, (Continuous fun r => Z (max r 0)) →
        IntervalIntegrable (fun r => γ⁻¹ • F (Z (max r 0))) volume 0 s := fun Z hZ =>
      ((hF.comp hZ).const_smul γ⁻¹).intervalIntegrable _ _
    simp only [hg, hG]
    rw [intervalIntegral.integral_sub (hi X hXc) (hi Y hYc), hint X hXc, hint Y hYc,
      hX.eq s hs, hY.eq s hs]
    abel
  -- the weighted square of the distance does not increase
  set V : ℝ → ℝ := fun s => Real.exp (2 * (lam / γ) * s) * ∑ i, g s i ^ 2 with hV
  have hVd : ∀ s, HasDerivAt V (Real.exp (2 * (lam / γ) * s)
      * (2 * (lam / γ) * ∑ i, g s i ^ 2 + ∑ i, 2 * g s i * G s i)) s := by
    intro s
    have h1 : HasDerivAt (fun s => ∑ i, g s i ^ 2) (∑ i, 2 * g s i * G s i) s := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      refine ((hasDerivAt_pi.1 (hgd s) i).fun_pow 2).congr_deriv ?_
      push_cast
      ring
    have h2 := (((hasDerivAt_id s).const_mul (2 * (lam / γ))).exp).mul h1
    refine h2.congr_deriv ?_
    simp only [id]
    ring
  have hanti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hVd s).continuousAt.continuousWithinAt)
      (fun s _ => (hVd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hVd s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hZ := hgZ s hs.le
    have hsum : ∑ i, 2 * g s i * G s i
        = 2 * γ⁻¹ * ∑ i, (F (X s) i - F (Y s) i) * (X s i - Y s i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hZ, hG, max_eq_left hs.le, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := mul_le_mul_of_nonneg_left (hc (X s) (Y s))
      (show 0 ≤ 2 * γ⁻¹ by positivity)
    have hsq : ∑ i, g s i ^ 2 = ∑ i, (X s i - Y s i) ^ 2 := by simp only [hZ, Pi.sub_apply]
    rw [hsum, hsq]
    have heq : 2 * γ⁻¹ * (-lam * ∑ i, (X s i - Y s i) ^ 2)
        = -(2 * (lam / γ) * ∑ i, (X s i - Y s i) ^ 2) := by ring
    linarith
  have h := hanti self_mem_Ici (mem_Ici.2 ht) ht
  have h0 : g 0 = x₀ - y₀ := by simp [hg]
  simp only [hV, mul_zero, Real.exp_zero, one_mul, h0, hgZ t ht] at h
  have hsq : ∀ v : Fin d → ℝ, ‖toLp 2 v‖ ^ 2 = ∑ i, v i ^ 2 := fun v =>
    EuclideanSpace.real_norm_sq_eq _
  rw [← hsq, ← hsq] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have hexp : Real.exp (-(lam / γ) * t) ^ 2 = (Real.exp (2 * (lam / γ) * t))⁻¹ := by
    rw [← Real.exp_neg, sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, hexp, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

end PhysicsMath.StatisticalMechanics.BrownianMotion
