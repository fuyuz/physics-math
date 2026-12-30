module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import PhysicsMath.Elasticity.Cracks.Antiplane

/-!
# Rice's integral

The flux of the energy-momentum of the elastic field through a closed curve,
`J = ∮ (W n_x - σ_zj n_j ∂_x w) ds`, is the force on a defect inside: translation invariance as a
conservation law. In antiplane strain with the stresses `σ_yz + i σ_xz = g(z)` it is the imaginary
part of `(1 / 2 mu) ∮ g(z)² dz`, so it does not depend on the circle. Around the tip of a crack it
is `K² / (2 mu)` with the stress intensity factor `K = τ √(πa)`.

## Physical assumptions
- Antiplane strain of linear elasticity in equilibrium.

## Main definitions
- `riceIntegral mu g c r`: the integral `J` for the circle of radius `r` around `c`

## Main results
- `riceIntegral_eq_im_circleIntegral`
- `riceIntegral_eq_of_holomorphic`: two concentric circles with no singularity between them
- `riceIntegral_crackTip`: `J = K² / (2 mu)` around the tip

## Not covered
Curves that are not circles.

## References
- J. R. Rice, *A Path Independent Integral and the Approximate Analysis of Strain Concentration by
  Notches and Cracks*, J. Appl. Mech. **35**, 379 (1968)
- G. R. Irwin, *Analysis of Stresses and Strains Near the End of a Crack Traversing a Plate*,
  J. Appl. Mech. **24**, 361 (1957)
-/

@[expose] public section

open Complex MeasureTheory Set Metric PhysicsMath.Elasticity.Statics
open Real hiding sqrt

namespace PhysicsMath.Elasticity.Cracks

variable {mu τ a r r₁ r₂ : ℝ} {c : ℂ} {g : ℂ → ℂ}

/-- **Rice's integral** `J = ∮ (W n_x - σ_zj n_j ∂_x w) ds` over the circle of radius `r` around
`c`, for the antiplane stresses `σ_yz + i σ_xz = g`. Here `W = (σ_xz² + σ_yz²) / (2 mu)` is the
energy per volume, `n = (cos θ, sin θ)` the normal and `∂_x w = σ_xz / mu`. -/
noncomputable def riceIntegral (mu : ℝ) (g : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π,
    (((g (circleMap c r θ)).im ^ 2 + (g (circleMap c r θ)).re ^ 2) / (2 * mu) * Real.cos θ
      - ((g (circleMap c r θ)).im * Real.cos θ + (g (circleMap c r θ)).re * Real.sin θ)
        * ((g (circleMap c r θ)).im / mu)) * r

/-- In antiplane strain `J = Im (1/(2 mu)) ∮ g² dz`. -/
theorem riceIntegral_eq_im_circleIntegral (mu : ℝ) (hg : CircleIntegrable (fun z => g z ^ 2) c r) :
    riceIntegral mu g c r = (∮ z in C(c, r), g z ^ 2).im / (2 * mu) := by
  have h : (∮ z in C(c, r), g z ^ 2).im
      = ∫ θ in (0 : ℝ)..2 * π, (deriv (circleMap c r) θ • g (circleMap c r θ) ^ 2).im :=
    (imCLM.intervalIntegral_comp_comm hg.out).symm
  rw [h, riceIntegral, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : (circleMap 0 r θ).re = r * Real.cos θ := by simp [circleMap, exp_ofReal_mul_I_re]
  have h2 : (circleMap 0 r θ).im = r * Real.sin θ := by simp [circleMap, exp_ofReal_mul_I_im]
  simp only [deriv_circleMap, smul_eq_mul, sq, mul_im, mul_re, I_re, I_im, h1, h2]
  ring

/-- **Path independence**: if the stress function is holomorphic between two concentric circles,
both give the same `J`. -/
theorem riceIntegral_eq_of_holomorphic (mu : ℝ) (h₁ : 0 < r₁) (h : r₁ ≤ r₂)
    (hg : DifferentiableOn ℂ g (closedBall c r₂ \ ball c r₁)) :
    riceIntegral mu g c r₁ = riceIntegral mu g c r₂ := by
  have hc : ContinuousOn (fun z => g z ^ 2) (closedBall c r₂ \ ball c r₁) := hg.continuousOn.pow 2
  have hs : ∀ r, r₁ ≤ r → r ≤ r₂ → sphere c r ⊆ closedBall c r₂ \ ball c r₁ := by
    intro r hr1 hr2 z hz
    rw [mem_sphere] at hz
    exact ⟨mem_closedBall.2 (hz ▸ hr2), fun h' => (mem_ball.1 h').not_ge (hz ▸ hr1)⟩
  have hint : ∀ r, r₁ ≤ r → r ≤ r₂ → CircleIntegrable (fun z => g z ^ 2) c r := fun r hr1 hr2 =>
    (hc.mono (hs r hr1 hr2)).circleIntegrable (h₁.le.trans hr1)
  rw [riceIntegral_eq_im_circleIntegral mu (hint r₁ le_rfl h),
    riceIntegral_eq_im_circleIntegral mu (hint r₂ h le_rfl),
    circleIntegral_eq_of_differentiable_on_annulus_off_countable h₁ h countable_empty hc]
  intro z hz
  have hz' : z ∈ ball c r₂ \ closedBall c r₁ := hz.1
  refine (hg.differentiableAt (Filter.mem_of_superset
    ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz') ?_)).pow 2
  exact sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall

/-- The square of the stress of the crack is a rational function, also across the crack. -/
theorem crackStress_sq (τ a : ℝ) (z : ℂ) :
    crackStress τ a z ^ 2 = (τ : ℂ) ^ 2 * z ^ 2 / (z ^ 2 - (a : ℂ) ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [crackStress]
  rw [crackStress, div_pow, mul_pow, crackRoot_sq hz]

/-- **Rice's integral around the tip of a crack** is `K² / (2 mu)`, with `K = τ √(πa)`. The circle
of any radius `r < 2a` around the tip `z = a` gives this value, although it crosses the crack. -/
theorem riceIntegral_crackTip (mu τ : ℝ) (ha : 0 < a) (hr : 0 < r) (hra : r < 2 * a) :
    riceIntegral mu (crackStress τ a) a r = (τ * √(π * a)) ^ 2 / (2 * mu) := by
  set h : ℂ → ℂ := fun z => (τ : ℂ) ^ 2 * z ^ 2 / (z + a) with hh
  have hne : ∀ z ∈ closedBall (a : ℂ) r, z + a ≠ 0 := by
    intro z hz h0
    rw [mem_closedBall, dist_eq_norm, eq_neg_of_add_eq_zero_left h0, ← neg_add', norm_neg,
      ← ofReal_add, norm_real, Real.norm_of_nonneg (by linarith)] at hz
    linarith
  have hd : DifferentiableOn ℂ h (closedBall (a : ℂ) r) :=
    ((differentiableOn_id.pow 2).const_mul _).div (differentiableOn_id.add_const _) hne
  have hsq : EqOn (fun z => crackStress τ a z ^ 2) (fun z => (z - a)⁻¹ • h z)
      (sphere (a : ℂ) r) := by
    intro z _
    simp only [crackStress_sq, hh, smul_eq_mul]
    rw [show z ^ 2 - (a : ℂ) ^ 2 = (z - a) * (z + a) by ring, div_mul_eq_div_div_swap,
      inv_mul_eq_div]
  have hinv : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (sphere (a : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
      sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne')
  have hint : CircleIntegrable (fun z => (z - a)⁻¹ • h z) a r :=
    (hinv.smul (hd.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr.le
  have hint' : CircleIntegrable (fun z => crackStress τ a z ^ 2) a r :=
    IntervalIntegrable.congr (fun θ _ => (hsq (circleMap_mem_sphere _ hr.le θ)).symm) hint
  have hv : ∮ z in C((a : ℂ), r), (z - a)⁻¹ • h z = (2 * π * I : ℂ) • h a :=
    hd.circleIntegral_sub_inv_smul (mem_ball_self hr)
  rw [riceIntegral_eq_im_circleIntegral mu hint', circleIntegral.integral_congr hr.le hsq, hv]
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h2 : h a = ((τ ^ 2 * a / 2 : ℝ) : ℂ) := by
    simp only [hh]
    push_cast
    field_simp
    ring
  have h3 : ((2 * π * I : ℂ) * ((τ ^ 2 * a / 2 : ℝ) : ℂ)).im = π * τ ^ 2 * a := by
    rw [im_mul_ofReal]
    simp
    ring
  rw [h2, mul_pow, Real.sq_sqrt (by positivity), smul_eq_mul, h3]
  ring

end PhysicsMath.Elasticity.Cracks
