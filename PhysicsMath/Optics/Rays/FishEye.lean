module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.GradientComp
public import PhysicsMath.Optics.Rays.Basic

/-!
# Maxwell's fish-eye

In the medium of index `n = 2/(1 + |x|²)` the rays are the stereographic images of the great
circles of the sphere of one dimension more. The rays from a point `x ≠ 0` meet again at `-x/|x|²`,
after the optical length `π`: the fish-eye images every point sharply. The only exception is the
ray that runs straight away from the centre: it goes to infinity before.

## Physical assumptions
Geometrical optics in an isotropic medium with the index `n`, as in `Rays/Basic.lean`. The medium
fills the whole space, and `n` goes to zero far away, which no material does.

The parameter `t` is the optical length, `n |r'| = 1`; by `IsRayOn.comp` every ray can be given
this parameter.

Not covered: the images formed by waves.

## Main results
- `isRayOn_fishEyeRay`: the stereographic images of great circles are rays with `n |r'| = 1`
- `fishEyeRay_add_pi`: after the optical length `π` they are at `-r/|r|²`
- `exists_greatCircle`: such a ray starts at every point in every direction
- `eqOn_fishEyeRay`: there is no other ray with these initial data

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics
open scoped RealInnerProductSpace

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The index `n = 2/(1 + |x|²)` of Maxwell's fish-eye. -/
noncomputable def fishEyeIndex (x : E) : ℝ := 2 / (1 + ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem fishEyeIndex_pos (x : E) : 0 < fishEyeIndex x :=
  div_pos two_pos (by positivity)

/-- `∇n = -n² x`. -/
theorem hasGradientAt_fishEyeIndex (x : E) :
    HasGradientAt fishEyeIndex (-(fishEyeIndex x ^ 2) • x) x := by
  have h0 : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h : HasDerivAt (fun y : ℝ => 2 / (1 + y)) (-2 / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    refine ((hasDerivAt_const (‖x‖ ^ 2) (2 : ℝ)).div
      ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) h0).congr_deriv ?_
    simp only [id_eq, zero_mul, mul_one, zero_sub]
  have e : -(fishEyeIndex x ^ 2) = 2 * (-2 / (1 + ‖x‖ ^ 2) ^ 2) := by
    rw [fishEyeIndex]
    field_simp
  rw [e]
  exact hasGradientAt_comp_norm_sq h

/-- With the optical length as parameter, `n |r'| = 1`, the ray equation is
`(n² r')' = ∇n/n`. -/
theorem isRayOn_iff_of_optical_length {n : E → ℝ} {s : Set ℝ} {r : ℝ → E} (hs : IsOpen s)
    (hr : ContDiffOn ℝ 2 r s) (hn : ∀ t ∈ s, DifferentiableAt ℝ n (r t))
    (hpos : ∀ t ∈ s, 0 < n (r t)) (hv : ∀ t ∈ s, n (r t) * ‖deriv r t‖ = 1) :
    IsRayOn n s r ↔ ∀ t ∈ s, HasDerivAt (fun u => n (r u) ^ 2 • deriv r u)
      ((n (r t))⁻¹ • gradient n (r t)) t := by
  have hL : ∀ t ∈ s, ‖deriv r t‖ = (n (r t))⁻¹ := fun t ht => eq_inv_of_mul_eq_one_right (hv t ht)
  have hev : ∀ t ∈ s, (fun u => (n (r u) / ‖deriv r u‖) • deriv r u)
      =ᶠ[nhds t] fun u => n (r u) ^ 2 • deriv r u := by
    intro t ht
    filter_upwards [hs.mem_nhds ht] with w hw
    rw [hL w hw, div_inv_eq_mul, sq]
  constructor
  · intro h t ht
    rw [← hL t ht]
    exact (h.equation t ht).congr_of_eventuallyEq (hev t ht).symm
  · intro h
    refine ⟨hs, hr, fun t ht => ?_, hn, fun t ht => ?_⟩
    · rw [← norm_ne_zero_iff, hL t ht]
      exact inv_ne_zero (hpos t ht).ne'
    · rw [hL t ht]
      exact (h t ht).congr_of_eventuallyEq (hev t ht)

/-! ### Great circles -/

/-- A great circle `cos t (p, p_z) + sin t (τ, τ_z)` of the unit sphere in `E × ℝ`, given by two
orthogonal unit vectors. -/
structure IsGreatCircle (p τ : E) (pz τz : ℝ) : Prop where
  /-- The first vector has length one. -/
  unit_p : ‖p‖ ^ 2 + pz ^ 2 = 1
  /-- The second vector has length one. -/
  unit_τ : ‖τ‖ ^ 2 + τz ^ 2 = 1
  /-- The two vectors are orthogonal. -/
  orthogonal : ⟪p, τ⟫ + pz * τz = 0

/-- The height `Q_z(t)` of the point of the circle. -/
noncomputable def circleHeight (pz τz t : ℝ) : ℝ := pz * cos t + τz * sin t

/-- The stereographic image `Q∥/(1 + Q_z)` of the point of the circle. -/
noncomputable def fishEyeRay (p τ : E) (pz τz t : ℝ) : E :=
  (1 + circleHeight pz τz t)⁻¹ • (cos t • p + sin t • τ)

variable {p τ : E} {pz τz : ℝ}

omit [CompleteSpace E] in
/-- The point of the circle is on the sphere. -/
theorem IsGreatCircle.norm_sq (h : IsGreatCircle p τ pz τz) (t : ℝ) :
    ‖cos t • p + sin t • τ‖ ^ 2 = 1 - circleHeight pz τz t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, circleHeight]
  linear_combination cos t ^ 2 * h.unit_p + sin t ^ 2 * h.unit_τ
    + 2 * cos t * sin t * h.orthogonal + sin_sq_add_cos_sq t

omit [CompleteSpace E] in
/-- The index at the point of the ray is `1 + Q_z`. -/
theorem IsGreatCircle.fishEyeIndex_ray (h : IsGreatCircle p τ pz τz) {t : ℝ}
    (ht : 1 + circleHeight pz τz t ≠ 0) :
    fishEyeIndex (fishEyeRay p τ pz τz t) = 1 + circleHeight pz τz t := by
  have e : 1 + ‖fishEyeRay p τ pz τz t‖ ^ 2 = 2 / (1 + circleHeight pz τz t) := by
    rw [fishEyeRay, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h.norm_sq]
    field_simp
    ring
  rw [fishEyeIndex, e, div_div_cancel₀ two_ne_zero]

private theorem hasDerivAt_circleHeight (pz τz t : ℝ) :
    HasDerivAt (circleHeight pz τz) (-(pz * sin t) + τz * cos t) t := by
  refine (((hasDerivAt_cos t).const_mul pz).add ((hasDerivAt_sin t).const_mul τz)).congr_deriv ?_
  ring

omit [CompleteSpace E] in
private theorem hasDerivAt_circlePoint (p τ : E) (t : ℝ) :
    HasDerivAt (fun t => cos t • p + sin t • τ) (-(sin t) • p + cos t • τ) t :=
  ((hasDerivAt_cos t).smul_const p).add ((hasDerivAt_sin t).smul_const τ)

omit [CompleteSpace E] in
/-- The velocity of the ray. -/
theorem hasDerivAt_fishEyeRay (p τ : E) {t : ℝ} (ht : 1 + circleHeight pz τz t ≠ 0) :
    HasDerivAt (fishEyeRay p τ pz τz)
      ((1 + circleHeight pz τz t)⁻¹ ^ 2 • ((1 + circleHeight pz τz t) • (-(sin t) • p + cos t • τ)
        - (-(pz * sin t) + τz * cos t) • (cos t • p + sin t • τ))) t := by
  refine ((((hasDerivAt_circleHeight pz τz t).const_add 1).inv ht).smul
    (hasDerivAt_circlePoint p τ t)).congr_deriv ?_
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1
    rw [Pi.inv_apply]
    field_simp
  · congr 1
    field_simp

omit [CompleteSpace E] in
/-- The optical length is the parameter: `n |r'| = 1`. -/
theorem IsGreatCircle.index_mul_norm_deriv (h : IsGreatCircle p τ pz τz) {t : ℝ}
    (ht : 0 < 1 + circleHeight pz τz t) :
    fishEyeIndex (fishEyeRay p τ pz τz t) * ‖deriv (fishEyeRay p τ pz τz) t‖ = 1 := by
  rw [h.fishEyeIndex_ray ht.ne', (hasDerivAt_fishEyeRay p τ ht.ne').deriv]
  set H := circleHeight pz τz t with hH
  set H' := -(pz * sin t) + τz * cos t with hH'
  have v : ‖(1 + H) • (-(sin t) • p + cos t • τ) - H' • (cos t • p + sin t • τ)‖ ^ 2
      = (1 + H) ^ 2 := by
    have c : IsGreatCircle (cos t • p + sin t • τ) (-(sin t) • p + cos t • τ) H H' := by
      have inner_eq : ⟪cos t • p + sin t • τ, -(sin t) • p + cos t • τ⟫
          = -(cos t * sin t) * ‖p‖ ^ 2 + sin t * cos t * ‖τ‖ ^ 2
            + (cos t ^ 2 - sin t ^ 2) * ⟪p, τ⟫ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm p τ]
        ring
      refine ⟨by rw [h.norm_sq, hH]; ring, ?_, ?_⟩
      · rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hH']
        linear_combination sin t ^ 2 * h.unit_p + cos t ^ 2 * h.unit_τ
          - 2 * sin t * cos t * h.orthogonal + sin_sq_add_cos_sq t
      · rw [inner_eq, hH, hH', circleHeight]
        linear_combination -(cos t * sin t) * h.unit_p + sin t * cos t * h.unit_τ
          + (cos t ^ 2 - sin t ^ 2) * h.orthogonal
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm]
    linear_combination (1 + H) ^ 2 * c.unit_τ + H' ^ 2 * c.unit_p
      - 2 * (1 + H) * H' * c.orthogonal
  have v' := (sq_eq_sq₀ (norm_nonneg _) ht.le).1 v
  rw [norm_smul, v', Real.norm_of_nonneg (sq_nonneg _)]
  field_simp

/-- **The rays of the fish-eye** are the stereographic images of great circles. -/
theorem isRayOn_fishEyeRay (h : IsGreatCircle p τ pz τz) :
    IsRayOn fishEyeIndex {t | 0 < 1 + circleHeight pz τz t} (fishEyeRay p τ pz τz) := by
  set s := {t : ℝ | 0 < 1 + circleHeight pz τz t} with hsdef
  have hs : IsOpen s := by
    refine isOpen_lt continuous_const ?_
    unfold circleHeight
    fun_prop
  have hc : ContDiffOn ℝ 2 (fishEyeRay p τ pz τz) s := by
    have h1 : ContDiff ℝ 2 fun t => 1 + circleHeight pz τz t := by
      unfold circleHeight
      fun_prop
    have h2 : ContDiff ℝ 2 fun t => cos t • p + sin t • τ := by fun_prop
    exact (h1.contDiffOn.inv fun t ht => ne_of_gt ht).smul h2.contDiffOn
  rw [isRayOn_iff_of_optical_length hs hc
    (fun t _ => (hasGradientAt_fishEyeIndex _).differentiableAt)
    (fun t _ => fishEyeIndex_pos _) (fun t ht => h.index_mul_norm_deriv ht)]
  intro t ht
  have ht' : 0 < 1 + circleHeight pz τz t := ht
  have ev : (fun u => fishEyeIndex (fishEyeRay p τ pz τz u) ^ 2 • deriv (fishEyeRay p τ pz τz) u)
      =ᶠ[nhds t] fun u => (1 + circleHeight pz τz u) • (-(sin u) • p + cos u • τ)
        - (-(pz * sin u) + τz * cos u) • (cos u • p + sin u • τ) := by
    filter_upwards [hs.mem_nhds ht] with w hw
    have hw' : 0 < 1 + circleHeight pz τz w := hw
    rw [h.fishEyeIndex_ray hw'.ne', (hasDerivAt_fishEyeRay p τ hw'.ne').deriv, smul_smul,
      ← mul_pow, mul_inv_cancel₀ hw'.ne', one_pow, one_smul]
  have d1 : HasDerivAt (fun u => -(sin u) • p + cos u • τ) (-(cos t • p + sin t • τ)) t := by
    refine (((hasDerivAt_sin t).neg.smul_const p).add
      ((hasDerivAt_cos t).smul_const τ)).congr_deriv ?_
    rw [neg_smul, neg_smul, neg_add]
  have d2 : HasDerivAt (fun u => -(pz * sin u) + τz * cos u) (-(circleHeight pz τz t)) t := by
    refine ((((hasDerivAt_sin t).const_mul pz).neg).add
      ((hasDerivAt_cos t).const_mul τz)).congr_deriv ?_
    rw [circleHeight]
    ring
  have d := (((hasDerivAt_circleHeight pz τz t).const_add 1).smul d1).sub
    (d2.smul (hasDerivAt_circlePoint p τ t))
  refine (d.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [(hasGradientAt_fishEyeIndex _).gradient, smul_smul, h.fishEyeIndex_ray ht'.ne', fishEyeRay,
    smul_smul]
  have c : (1 + circleHeight pz τz t)⁻¹ * -(1 + circleHeight pz τz t) ^ 2
      * (1 + circleHeight pz τz t)⁻¹ = -1 := by
    field_simp
  rw [c, neg_one_smul]
  module

omit [CompleteSpace E] in
/-- **All rays meet again**: after the optical length `π` a ray from `x` is at `-x/|x|²`. -/
theorem IsGreatCircle.fishEyeRay_add_pi (h : IsGreatCircle p τ pz τz) {t : ℝ}
    (h1 : 1 + circleHeight pz τz t ≠ 0) (h2 : 1 - circleHeight pz τz t ≠ 0) :
    fishEyeRay p τ pz τz (t + π)
      = -(‖fishEyeRay p τ pz τz t‖ ^ 2)⁻¹ • fishEyeRay p τ pz τz t := by
  have hH : circleHeight pz τz (t + π) = -circleHeight pz τz t := by
    rw [circleHeight, circleHeight, cos_add_pi, sin_add_pi]
    ring
  have hn : ‖fishEyeRay p τ pz τz t‖ ^ 2
      = (1 - circleHeight pz τz t) / (1 + circleHeight pz τz t) := by
    rw [fishEyeRay, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h.norm_sq]
    field_simp
    ring
  rw [hn, fishEyeRay, fishEyeRay, hH, cos_add_pi, sin_add_pi, neg_smul (cos t),
    neg_smul (sin t), ← neg_add, smul_neg, smul_smul, ← neg_smul]
  congr 1
  field_simp
  rw [← sub_eq_add_neg, div_self h2]

omit [CompleteSpace E] in
/-- **A great circle ray starts at every point in every direction.** -/
theorem exists_greatCircle (x v : E) (hv : ‖v‖ = 1) :
    ∃ (p τ : E) (pz τz : ℝ), IsGreatCircle p τ pz τz ∧ 0 < 1 + circleHeight pz τz 0 ∧
      fishEyeRay p τ pz τz 0 = x ∧
      deriv (fishEyeRay p τ pz τz) 0 = (fishEyeIndex x)⁻¹ • v := by
  have h0 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  set D := (1 + ‖x‖ ^ 2)⁻¹ with hD
  have hD1 : D * (1 + ‖x‖ ^ 2) = 1 := inv_mul_cancel₀ h0.ne'
  set c : ℝ := ⟪x, v⟫ with hc
  set p : E := (2 * D) • x with hp
  set pz : ℝ := (1 - ‖x‖ ^ 2) * D with hpz
  set τ : E := v - (2 * c * D) • x with hτ
  set τz : ℝ := -(2 * c * D) with hτz
  have np : ‖p‖ ^ 2 = 4 * D ^ 2 * ‖x‖ ^ 2 := by
    rw [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have nτ : ‖τ‖ ^ 2 = 1 - 4 * c ^ 2 * D + 4 * c ^ 2 * D ^ 2 * ‖x‖ ^ 2 := by
    rw [hτ, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm, ← hc, hv]
    ring
  have ip : ⟪p, τ⟫ = 2 * D * c - 4 * c * D ^ 2 * ‖x‖ ^ 2 := by
    rw [hp, hτ, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hc]
    ring
  have g : IsGreatCircle p τ pz τz := by
    refine ⟨?_, ?_, ?_⟩
    · rw [np, hpz]
      linear_combination (D * (1 + ‖x‖ ^ 2) + 1) * hD1
    · rw [nτ, hτz]
      linear_combination (4 * c ^ 2 * D) * hD1
    · rw [ip, hpz, hτz]
      linear_combination (-(2 * c * D)) * hD1
  have H0 : circleHeight pz τz 0 = pz := by simp [circleHeight]
  have H1 : 1 + pz = 2 * D := by
    rw [hpz]
    linear_combination -hD1
  have D0 : 0 < D := inv_pos.2 h0
  have pos : 0 < 1 + circleHeight pz τz 0 := by
    rw [H0, H1]
    positivity
  refine ⟨p, τ, pz, τz, g, pos, ?_, ?_⟩
  · rw [fishEyeRay, H0, H1, cos_zero, sin_zero, one_smul, zero_smul, add_zero, hp,
      inv_smul_smul₀ (by positivity)]
  · rw [(hasDerivAt_fishEyeRay p τ pos.ne').deriv, H0, H1]
    have n : (fishEyeIndex x)⁻¹ = (2 * D)⁻¹ := by
      rw [fishEyeIndex, hD, div_eq_mul_inv]
    have a : (2 * D) • τ - τz • p = (2 * D) • v := by
      rw [hτ, hτz, hp]
      module
    simp only [sin_zero, cos_zero, neg_zero, zero_smul, zero_add, one_smul, mul_zero, mul_one,
      add_zero]
    rw [a, n, smul_smul]
    congr 1
    field_simp

/-! ### There is no other ray -/

/-- The equations of the rays in the variables `x` and `q = n² x'`. -/
private noncomputable def fishEyeField (w : E × E) : E × E :=
  ((fishEyeIndex w.1 ^ 2)⁻¹ • w.2, -(fishEyeIndex w.1 • w.1))

omit [CompleteSpace E] in
private theorem contDiff_fishEyeField : ContDiff ℝ 1 (fishEyeField : E × E → E × E) := by
  have hn : ContDiff ℝ 1 fun w : E × E => fishEyeIndex w.1 :=
    contDiff_const.div (contDiff_const.add (contDiff_fst.norm_sq ℝ))
      fun w => by positivity
  have hi : ContDiff ℝ 1 fun w : E × E => (fishEyeIndex w.1 ^ 2)⁻¹ :=
    (hn.pow 2).inv fun w => pow_ne_zero 2 (fishEyeIndex_pos _).ne'
  exact (hi.smul contDiff_snd).prodMk (hn.smul contDiff_fst).neg

/-- **There is no other ray**: a ray with `n |r'| = 1` that agrees with a great circle ray in
position and velocity at one time agrees with it on the whole interval. -/
theorem eqOn_fishEyeRay {s : Set ℝ} {r : ℝ → E} (hr : IsRayOn fishEyeIndex s r)
    (hs : IsPreconnected s) (hv : ∀ t ∈ s, fishEyeIndex (r t) * ‖deriv r t‖ = 1)
    (h : IsGreatCircle p τ pz τz) (hpos : ∀ t ∈ s, 0 < 1 + circleHeight pz τz t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (h0 : r t₀ = fishEyeRay p τ pz τz t₀)
    (h1 : deriv r t₀ = deriv (fishEyeRay p τ pz τz) t₀) : EqOn r (fishEyeRay p τ pz τz) s := by
  have flow : ∀ γ : ℝ → E, IsRayOn fishEyeIndex s γ →
      (∀ t ∈ s, fishEyeIndex (γ t) * ‖deriv γ t‖ = 1) → ∀ t ∈ s,
      HasDerivAt (fun t => (γ t, fishEyeIndex (γ t) ^ 2 • deriv γ t))
        (fishEyeField (γ t, fishEyeIndex (γ t) ^ 2 • deriv γ t)) t := by
    intro γ hγ hγv t ht
    have eq := (isRayOn_iff_of_optical_length hγ.isOpen hγ.contDiffOn hγ.differentiableAt
      (fun t _ => fishEyeIndex_pos _) hγv).1 hγ t ht
    have hd := hasDerivAt_of_contDiffOn_two hγ.isOpen hγ.contDiffOn ht
    have n0 := (fishEyeIndex_pos (γ t)).ne'
    refine (hd.prodMk eq).congr_deriv ?_
    rw [fishEyeField, Prod.mk.injEq]
    refine ⟨(inv_smul_smul₀ (pow_ne_zero 2 n0) _).symm, ?_⟩
    rw [(hasGradientAt_fishEyeIndex _).gradient, smul_smul, ← neg_smul]
    congr 1
    field_simp
  have sub : s ⊆ {t | 0 < 1 + circleHeight pz τz t} := hpos
  have hc : IsRayOn fishEyeIndex s (fishEyeRay p τ pz τz) := by
    have c := isRayOn_fishEyeRay h
    exact ⟨hr.isOpen, c.contDiffOn.mono sub, fun t ht => c.deriv_ne_zero t (sub ht),
      fun t ht => c.differentiableAt t (sub ht), fun t ht => c.equation t (sub ht)⟩
  have e := eqOn_of_hasDerivAt_contDiffOn isOpen_univ (contDiff_fishEyeField (E := E)).contDiffOn
    hr.isOpen hs (fun t ht => ⟨mem_univ _, flow r hr hv t ht⟩)
    (fun t ht => ⟨mem_univ _, flow _ hc (fun t ht => h.index_mul_norm_deriv (sub ht)) t ht⟩) ht₀
    (by simp only [h0, h1])
  exact fun t ht => congrArg Prod.fst (e ht)

end PhysicsMath.Optics.Rays
