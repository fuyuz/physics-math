module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Harmonic
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Relaxation.Exponential
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Relaxation.Fluctuations

/-!
# The harmonic potential: the rate of relaxation cannot be improved

The harmonic potential `U = k|x|²/2`, `k > 0`, is uniformly convex with `λ = k`, so the theorems of
this directory apply to it, and it attains their bounds. Two particles with the same noise satisfy
`X_t - Y_t = e^{-kt/γ} (x₀ - y₀)`; the mean position of a particle that starts at `a` is
`e^{-kt/γ} a` and approaches its equilibrium value `0` no faster; and `∫ |x|² dπ = dT/k`. Hence the
rate `λ/γ` and the bound `dT/λ` cannot be improved in general.

## Physical assumptions
The equation of motion for strong friction and the isotropic random force
(`ForceField/Postulates.lean`), with the potential `U = k|x|²/2`.

## Main results
- `isUniformlyConvexForce_spring`: the assumptions are satisfiable
- `IsOverdampedMotion.sub_eq_of_spring`: two particles approach each other exactly exponentially
- `VectorEnsemble.integral_overdampedPosition_sub_positionGibbs_spring`: the mean position
- `VectorEnsemble.relaxationRate_le_of_spring`: no larger rate than `k/γ`
- `integral_sum_sq_positionGibbs_spring`: `∫ |x|² dπ = dT/k`

## References
- D. Bakry, M. Émery, *Diffusions hypercontractives*, Lecture Notes in Mathematics **1123**, 177
  (1985)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {T k γ σ t : ℝ}

/-- The force `-kx` of the harmonic potential is uniformly confining with the constant `k`. -/
theorem isUniformlyConvexForce_spring (k : ℝ) :
    IsUniformlyConvexForce k fun x : Fin d → ℝ => -k • x := by
  intro x y
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).le
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **In the harmonic potential two particles with the same noise approach each other exactly
exponentially**: `X_t - Y_t = e^{-kt/γ} (x₀ - y₀)`. -/
theorem IsOverdampedMotion.sub_eq_of_spring {w X Y : ℝ → Fin d → ℝ} {x₀ y₀ : Fin d → ℝ}
    (hX : IsOverdampedMotion γ σ (fun x => -k • x) w x₀ X)
    (hY : IsOverdampedMotion γ σ (fun x => -k • x) w y₀ Y) (ht : 0 ≤ t) :
    X t - Y t = Real.exp (-(k / γ) * t) • (x₀ - y₀) := by
  set b : (Fin d → ℝ) → Fin d → ℝ := fun z => γ⁻¹ • -k • z with hb
  have hbl : ∃ K, LipschitzWith K b :=
    ⟨_, (lipschitzWith_smul γ⁻¹).comp (lipschitzWith_smul (-k))⟩
  obtain ⟨K, hK⟩ := hbl
  -- the difference solves the equation without noise
  have hi : ∀ Z : ℝ → Fin d → ℝ, ContinuousOn Z (Ici 0) → ∀ s, 0 ≤ s →
      IntervalIntegrable (fun r => b (Z r)) volume 0 s := by
    intro Z hZ s hs
    refine ContinuousOn.intervalIntegrable (hK.continuous.comp_continuousOn (hZ.mono ?_))
    rw [uIcc_of_le hs]
    exact Icc_subset_Ici_self
  have h1 : IsDrivenSolution b 0 (x₀ - y₀) fun s => X s - Y s := by
    refine ⟨hX.continuousOn.sub hY.continuousOn, fun s hs => ?_⟩
    have hsub : ∫ r in 0..s, b (X r - Y r)
        = (∫ r in 0..s, b (X r)) - ∫ r in 0..s, b (Y r) := by
      rw [← intervalIntegral.integral_sub (hi X hX.continuousOn s hs)
        (hi Y hY.continuousOn s hs)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hb, smul_sub]
    change X s - Y s = x₀ - y₀ + (∫ r in 0..s, b (X r - Y r)) + 0
    rw [hsub, hX.eq s hs, hY.eq s hs]
    abel
  -- and so does the exponential
  set Z : ℝ → Fin d → ℝ := fun s => Real.exp (-(k / γ) * s) • (x₀ - y₀) with hZ
  have h2 : IsDrivenSolution b 0 (x₀ - y₀) Z := by
    have hZc : Continuous Z := by fun_prop
    refine ⟨hZc.continuousOn, fun s _ => ?_⟩
    have hd : ∀ r, HasDerivAt Z (b (Z r)) r := by
      intro r
      have h := (((hasDerivAt_id r).const_mul (-(k / γ))).exp).smul_const (x₀ - y₀)
      refine h.congr_deriv ?_
      simp only [hb, hZ, smul_smul, id]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((hK.continuous.comp hZc).intervalIntegrable _ _)]
    simp [hZ]
  have h := h1.norm_sub_le h2 hK (T := t) (δ := 0) (by simp) ⟨ht, le_rfl⟩
  rw [sub_self, norm_zero, add_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

namespace VectorEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (E : VectorEnsemble P d)

/-- **The mean position of a particle that starts at `a`** differs from its equilibrium value by
`e^{-kt/γ} aᵢ`. The function `x ↦ xᵢ` has the Lipschitz constant `1`. -/
theorem integral_overdampedPosition_sub_positionGibbs_spring (hγ : 0 < γ) (hk : 0 < k)
    (hT : 0 < T) (ht : 0 ≤ t) {a : Fin d → ℝ} (ha : E.initialPosition =ᵐ[P] fun _ => a)
    (i : Fin d) :
    (∫ ω, E.overdampedPosition γ σ (fun x => -k • x) t ω i ∂P)
        - ∫ x, x i ∂positionGibbs T (springPotential k)
      = Real.exp (-(k / γ) * t) * a i := by
  have h1 := (E.hasLaw_overdampedPosition_harmonic (σ := σ) hγ hk ht ha i).integral_eq
  have h2 : HasLaw (fun x : Fin d → ℝ => x i) (gaussianReal 0 (T / k).toNNReal)
      (positionGibbs T (springPotential k)) := by
    rw [(positionGibbs_harmonic hT hk).2]
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (T / k).toNNReal) i).hasLaw
  rw [h1, h2.integral_eq, integral_id_gaussianReal, integral_id_gaussianReal, sub_zero]

/-- **The rate `k/γ` cannot be improved**: if the mean position of a particle that starts at `a`,
with `aᵢ ≠ 0`, approaches equilibrium at least like `C e^{-μt}`, then `μ ≤ k/γ`. -/
theorem relaxationRate_le_of_spring (hγ : 0 < γ) (hk : 0 < k) (hT : 0 < T) {a : Fin d → ℝ}
    (ha : E.initialPosition =ᵐ[P] fun _ => a) {i : Fin d} (hai : a i ≠ 0) {C μ : ℝ}
    (h : ∀ t, 0 ≤ t → |(∫ ω, E.overdampedPosition γ σ (fun x => -k • x) t ω i ∂P)
        - ∫ x, x i ∂positionGibbs T (springPotential k)| ≤ C * Real.exp (-μ * t)) :
    μ ≤ k / γ := by
  by_contra hlt
  rw [not_le] at hlt
  have hbound : ∀ᶠ t in atTop, |a i| ≤ C * Real.exp (-(μ - k / γ) * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := h t ht
    rw [E.integral_overdampedPosition_sub_positionGibbs_spring hγ hk hT ht ha, abs_mul,
      Real.abs_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (k / γ * t)).le
    have h3 : Real.exp (k / γ * t) * Real.exp (-(k / γ) * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have h4 : Real.exp (k / γ * t) * Real.exp (-μ * t) = Real.exp (-(μ - k / γ) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [← mul_assoc, h3, one_mul, mul_left_comm, h4] at h2
  have hlim : Tendsto (fun t => C * Real.exp (-(μ - k / γ) * t)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.2 hlt)))).const_mul C
  rw [mul_zero] at hlim
  exact (abs_pos.2 hai).not_ge (ge_of_tendsto hlim hbound)

end VectorEnsemble

/-- **The bound on the fluctuations is attained** by the harmonic potential:
`∫ |x|² dπ = dT/k`. -/
theorem integral_sum_sq_positionGibbs_spring (hT : 0 < T) (hk : 0 < k) :
    ∫ x : Fin d → ℝ, ∑ i, x i ^ 2 ∂positionGibbs T (springPotential k) = d * T / k := by
  have h := (integral_sum_sub_mul_force_positionGibbs hT hk (contDiff_springPotential (d := d) k)
    (lipschitzWith_smul (-k)) (neg_fderiv_springPotential k) (isUniformlyConvexForce_spring k)
    0).2
  have heq : ∀ x : Fin d → ℝ, ∑ i, (x i - (0 : Fin d → ℝ) i) * -(-k • x) i
      = k * ∑ i, x i ^ 2 := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [heq, integral_const_mul] at h
  rw [eq_div_iff hk.ne', mul_comm]
  exact h

end PhysicsMath.StatisticalMechanics.BrownianMotion
