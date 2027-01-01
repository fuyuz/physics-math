module

public import PhysicsMath.ParticlePhysics.Jets.ThreePartonRate
public import PhysicsMath.ParticlePhysics.Partons.Splitting

/-!
# The collinear and soft limits of three partons

The distribution `(C_F α_s/2π) (x₁² + x₂²)/((1-x₁)(1-x₂))` of `ThreePartonRate.lean` has a pole
`1/(1-x₂)` for `x₂ → 1`, where the gluon is parallel to the quark, and its coefficient is the
rate of the branching `q → q g` (`Partons/Splitting.lean`). For a soft gluon it is a product of
two poles. Its integral over the whole triangle diverges. For a gluon of spin zero there is no
soft divergence.

## Physical assumptions
Those of `ThreePartonRate.lean`.

## Main results
- `tendsto_collinear`: **the branching of the parton model appears in the collinear limit**
- `tendsto_soft`, `tendsto_soft_scalar`
- `not_integrableOn_vectorPoles`: without a cut the rate diverges

## References
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions PhysicsMath.ParticlePhysics.Partons
open scoped Topology ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The limits of the distribution -/

/-- **The collinear limit**: for `x₂ → 1`, the gluon parallel to the quark, `(1-x₂)` times the
distribution tends to `(α_s/2π) P(x₁)`, the rate of the branching `q → q g`. -/
theorem tendsto_collinear (α : ℝ) {z : ℝ} (hz : z ≠ 1) :
    Tendsto (fun x₂ => (1 - x₂) * (colourFactor * α / (2 * π) * vectorPoles (z, x₂)))
      (𝓝[≠] 1) (𝓝 (α / (2 * π) * splittingKernel z)) := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h : Tendsto (fun x₂ : ℝ => colourFactor * α / (2 * π) * ((z ^ 2 + x₂ ^ 2) / (1 - z)))
      (𝓝[≠] 1) (𝓝 (colourFactor * α / (2 * π) * ((z ^ 2 + 1 ^ 2) / (1 - z)))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have e : colourFactor * α / (2 * π) * ((z ^ 2 + 1 ^ 2) / (1 - z))
      = α / (2 * π) * splittingKernel z := by
    rw [splittingKernel]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₂ (hx : x₂ ≠ 1)
  have : 1 - x₂ ≠ 0 := sub_ne_zero.2 hx.symm
  rw [vectorPoles]
  field_simp

private theorem tendsto_mul_poles (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * (F x / ((1 - x.1) * (1 - x.2))))
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 (F (1, 1))) := by
  refine (hF.tendsto (1, 1) |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x.1 ≠ 1 ∧ x.2 ≠ 1)
  rw [mul_div_cancel₀]
  exact mul_ne_zero (sub_ne_zero.2 hx.1.symm) (sub_ne_zero.2 hx.2.symm)

/-- **A soft gluon**, `x₁, x₂ → 1`: the distribution is a product of two poles. -/
theorem tendsto_soft :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * vectorPoles x)
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 2) := by
  have := tendsto_mul_poles (fun x => x.1 ^ 2 + x.2 ^ 2) (by fun_prop)
  norm_num at this
  exact this

/-- For spin zero the coefficient of the two poles vanishes: no soft divergence. -/
theorem tendsto_soft_scalar :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * scalarPoles x)
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 0) := by
  have := tendsto_mul_poles (fun x => (2 - x.1 - x.2) ^ 2) (by fun_prop)
  norm_num at this
  exact this

/-- The integral of the vector shape over the cut triangle grows without bound as the cut is
removed. -/
theorem tendsto_vectorCut_atTop : Tendsto vectorCut (𝓝[>] 0) atTop := by
  have hl : Tendsto (fun y => -Real.log y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun y => -Real.log y * (2 * -Real.log y - 3)) (𝓝[>] (0 : ℝ)) atTop :=
    hl.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (hl.const_mul_atTop two_pos))
  have h2 := (h1.atTop_add (tendsto_const_nhds (x := 5 / 2 - π ^ 2 / 3))).atTop_add
    tendsto_vectorCut_sub_logs
  refine h2.congr fun y => ?_
  ring

/-- **The distribution is not integrable**: without a cut the rate diverges. -/
theorem not_integrableOn_vectorPoles : ¬IntegrableOn vectorPoles partonTriangle := by
  intro h
  have hbig := tendsto_vectorCut_atTop.eventually_gt_atTop (∫ x in partonTriangle, vectorPoles x)
  obtain ⟨y, hy, hy'⟩ := (hbig.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))).exists
  rw [← integral_cutTriangle_vectorPoles hy'.1 hy'.2.le] at hy
  refine hy.not_ge (setIntegral_mono_set h ?_
    (ae_of_all _ (cutTriangle_subset_partonTriangle hy'.1.le)))
  exact (ae_restrict_iff' (isClosed_regulatedTriangle 0).measurableSet).2
    (ae_of_all _ fun x => vectorPoles_nonneg)

end PhysicsMath.ParticlePhysics.Jets
