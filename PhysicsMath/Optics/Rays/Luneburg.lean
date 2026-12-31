module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.GradientComp
public import PhysicsMath.Optics.Rays.Basic

/-!
# The Luneburg lens

The ball of radius one with the index `n² = 2 - |x|²`. A ray that enters at the point `a` of the
rim with the unit direction `d` is the ellipse `cos t a + sin t d`; at `t = π/2` it is at the
point `d` of the rim. So all rays of a parallel beam meet in one point.

## Physical assumptions
Geometrical optics in an isotropic medium with the index `n`, as in `Rays/Basic.lean`. Only the
inside of the lens is described. Outside `n = 1`, and since `n = 1` also on the rim, the ray enters
without refraction: its direction at the rim is that of the beam. The parameter is that with
`|r'| = n`.

Not covered: the ray outside the lens, and the images formed by waves.

## Main results
- `isRayOn_luneburgRay`: the ellipses are rays
- `luneburg_focus`: they stay in the ball and arrive at `d`
- `eqOn_luneburgRay`: there is no other ray with these initial data

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics
open scoped RealInnerProductSpace

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The index `n = √(2 - |x|²)` of the Luneburg lens. -/
noncomputable def luneburgIndex (x : E) : ℝ := √(2 - ‖x‖ ^ 2)

/-- The ray `cos t a + sin t d`. -/
noncomputable def luneburgRay (a d : E) (t : ℝ) : E := cos t • a + sin t • d

/-- `∇n = -x/n` inside `|x|² < 2`. -/
theorem hasGradientAt_luneburgIndex {x : E} (hx : ‖x‖ ^ 2 < 2) :
    HasGradientAt luneburgIndex (-(luneburgIndex x)⁻¹ • x) x := by
  have h0 : 0 < 2 - ‖x‖ ^ 2 := by linarith
  have h : HasDerivAt (fun y : ℝ => √(2 - y)) (-1 / (2 * √(2 - ‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    ((hasDerivAt_id (‖x‖ ^ 2)).const_sub 2).sqrt h0.ne'
  have e : -(luneburgIndex x)⁻¹ = 2 * (-1 / (2 * √(2 - ‖x‖ ^ 2))) := by
    rw [luneburgIndex]
    field_simp
  rw [e]
  exact hasGradientAt_comp_norm_sq h

variable {a d : E}

omit [CompleteSpace E] in
/-- `|r|² = 1 + sin 2t ⟨a, d⟩`. -/
theorem norm_sq_luneburgRay (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (t : ℝ) :
    ‖luneburgRay a d t‖ ^ 2 = 1 + sin (2 * t) * ⟪a, d⟫ := by
  rw [luneburgRay, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ha, hd, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, sin_two_mul]
  linear_combination sin_sq_add_cos_sq t

omit [CompleteSpace E] in
private theorem hasDerivAt_luneburgRay (a d : E) (t : ℝ) :
    HasDerivAt (luneburgRay a d) (-(sin t) • a + cos t • d) t :=
  ((hasDerivAt_cos t).smul_const a).add ((hasDerivAt_sin t).smul_const d)

omit [CompleteSpace E] in
private theorem norm_deriv_luneburgRay (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (t : ℝ) :
    ‖deriv (luneburgRay a d) t‖ = luneburgIndex (luneburgRay a d t) := by
  have h : ‖-(sin t) • a + cos t • d‖ ^ 2 = 2 - ‖luneburgRay a d t‖ ^ 2 := by
    rw [norm_sq_luneburgRay ha hd, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, ha, hd, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, sin_two_mul]
    linear_combination sin_sq_add_cos_sq t
  rw [(hasDerivAt_luneburgRay a d t).deriv, luneburgIndex, ← h, sqrt_sq (norm_nonneg _)]

/-- **The rays of the Luneburg lens** are ellipses around the centre. -/
theorem isRayOn_luneburgRay (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    IsRayOn luneburgIndex {t | ‖luneburgRay a d t‖ ^ 2 < 2} (luneburgRay a d) := by
  set s := {t : ℝ | ‖luneburgRay a d t‖ ^ 2 < 2} with hsdef
  have hc : ContDiff ℝ 2 (luneburgRay a d) := by
    unfold luneburgRay
    fun_prop
  have hs : IsOpen s := by
    refine isOpen_lt ?_ continuous_const
    have := hc.continuous
    fun_prop
  have pos : ∀ t ∈ s, 0 < luneburgIndex (luneburgRay a d t) := by
    intro t ht
    have h : ‖luneburgRay a d t‖ ^ 2 < 2 := ht
    exact sqrt_pos.2 (by linarith)
  rw [isRayOn_iff_of_norm_deriv_eq hs hc.contDiffOn
    (fun t ht => (hasGradientAt_luneburgIndex ht).differentiableAt) pos
    (fun t _ => norm_deriv_luneburgRay ha hd t)]
  intro t ht
  have h2 : HasDerivAt (deriv (luneburgRay a d)) (-luneburgRay a d t) t := by
    have e : deriv (luneburgRay a d) = fun t => -(sin t) • a + cos t • d :=
      funext fun t => (hasDerivAt_luneburgRay a d t).deriv
    rw [e]
    refine (((hasDerivAt_sin t).neg.smul_const a).add
      ((hasDerivAt_cos t).smul_const d)).congr_deriv ?_
    rw [luneburgRay, neg_smul, neg_smul, neg_add]
  refine h2.congr_deriv ?_
  rw [(hasGradientAt_luneburgIndex ht).gradient, smul_smul, mul_neg,
    mul_inv_cancel₀ (pos t ht).ne', neg_one_smul]

omit [CompleteSpace E] in
/-- **The focus of the Luneburg lens**: a ray that enters at the rim point `a` with the unit
direction `d`, `⟨a, d⟩ ≤ 0`, stays in the ball and is at the rim point `d` at `t = π/2`. -/
theorem luneburg_focus (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (had : ⟪a, d⟫ ≤ 0) :
    luneburgRay a d 0 = a ∧ deriv (luneburgRay a d) 0 = d ∧ luneburgRay a d (π / 2) = d ∧
      ∀ t ∈ Icc 0 (π / 2), ‖luneburgRay a d t‖ ≤ 1 := by
  refine ⟨by simp [luneburgRay], by simp [(hasDerivAt_luneburgRay a d 0).deriv],
    by simp [luneburgRay], fun t ht => ?_⟩
  have hs : 0 ≤ sin (2 * t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have h : ‖luneburgRay a d t‖ ^ 2 ≤ 1 := by
    rw [norm_sq_luneburgRay ha hd]
    nlinarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- **There is no other ray**: a ray with `|r'| = n` inside the lens that starts at `a` with the
velocity `d` is the ellipse. -/
theorem eqOn_luneburgRay {s : Set ℝ} {r : ℝ → E} (hr : IsRayOn luneburgIndex s r)
    (hs : IsPreconnected s) (hin : ∀ t ∈ s, ‖r t‖ ^ 2 < 2)
    (hv : ∀ t ∈ s, ‖deriv r t‖ = luneburgIndex (r t)) (h0 : (0 : ℝ) ∈ s) (ha : r 0 = a)
    (hd : deriv r 0 = d) : EqOn r (luneburgRay a d) s := by
  have pos : ∀ t ∈ s, 0 < luneburgIndex (r t) := fun t ht =>
    sqrt_pos.2 (by linarith [hin t ht])
  have eq := (isRayOn_iff_of_norm_deriv_eq hr.isOpen hr.contDiffOn hr.differentiableAt pos hv).1 hr
  have flow : ∀ t ∈ s, HasDerivAt (fun t => (r t, deriv r t))
      ((fun w : E × E => (w.2, -w.1)) (r t, deriv r t)) t := by
    intro t ht
    refine (hasDerivAt_of_contDiffOn_two hr.isOpen hr.contDiffOn ht).prodMk
      ((eq t ht).congr_deriv ?_)
    rw [(hasGradientAt_luneburgIndex (hin t ht)).gradient, smul_smul, mul_neg,
      mul_inv_cancel₀ (pos t ht).ne', neg_one_smul]
  have ell : ∀ t, HasDerivAt (fun t => (luneburgRay a d t, -(sin t) • a + cos t • d))
      ((fun w : E × E => (w.2, -w.1)) (luneburgRay a d t, -(sin t) • a + cos t • d)) t := by
    intro t
    refine (hasDerivAt_luneburgRay a d t).prodMk ?_
    refine (((hasDerivAt_sin t).neg.smul_const a).add
      ((hasDerivAt_cos t).smul_const d)).congr_deriv ?_
    rw [luneburgRay, neg_smul, neg_smul, neg_add]
  have hV : ContDiff ℝ 1 (fun w : E × E => (w.2, -w.1)) := contDiff_snd.prodMk contDiff_fst.neg
  have e := eqOn_of_hasDerivAt_contDiffOn isOpen_univ hV.contDiffOn
    hr.isOpen hs (fun t ht => ⟨mem_univ _, flow t ht⟩) (fun t _ => ⟨mem_univ _, ell t⟩) h0
    (by simp [ha, hd, luneburgRay])
  exact fun t ht => congrArg Prod.fst (e ht)

end PhysicsMath.Optics.Rays
