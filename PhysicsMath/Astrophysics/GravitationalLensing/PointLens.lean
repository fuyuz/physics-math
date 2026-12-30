module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.ConjugateLinearDeterminant

/-!
# The point lens

A point mass at the distance `D_L` in front of a source at the distance `D_S`, with `D_LS` between
the lens and the source. Light that passes at the angle `θ` from the lens is deflected by
`α = 2 r_s/b`, `b = D_L θ` (`Relativity/ClassicalTests/LightDeflection.lean`), and a source at the
angle `β` is seen at `θ` if `β = θ - α D_LS/D_S`. This is `β = θ - θ_E²/θ` with the Einstein
radius `θ_E² = 2 r_s D_LS/(D_L D_S)`.

A source on the axis, `β = 0`, is seen as a ring of the radius `θ_E`. For `β ≠ 0` there are two
images, one outside and one inside of the ring, with the magnifications `μ₊ + μ₋ = 1` and
`|μ₊| + |μ₋| = (u² + 2)/(u √(u² + 4)) > 1`, `u = |β|/θ_E`. A star that passes the line of sight
brightens and fades along the curve of Paczyński.

## Physical assumptions
- The deflection of light by a point mass to first order in `r_s/b` is derived from the geodesics
  of light (`tendsto_deflectionAngle_impactParameter`).

## Inputs
The approximation of a thin lens and small angles: the lens equation `β = θ - α D_LS/D_S`; and
that gravitational lensing conserves the surface brightness, so that the flux of an image is
magnified by the ratio of its solid angle to that of the source.

## Main results
- `lensEquation_pointLens`
- `lensMap_eq_iff`, `lens_eq_iff_of_ne_zero`, `lens_eq_zero_iff`
- `deriv_lensMap_magnification`, `det_fderiv_planarLensMap`
- `magnification_add`, `abs_magnification_add`
- `one_lt_totalMagnification`, `strictAntiOn_totalMagnification`,
  `tendsto_totalMagnification_atTop`
- `paczynski_symm`, `paczynski_lt_max`

## Not covered
The wave optics of lensing; the validity of the thin lens approximation.

## References
- A. Einstein, *Lens-Like Action of a Star by the Deviation of Light in the Gravitational Field*,
  Science 84, 506 (1936)
- S. Refsdal, *The Gravitational Lens Effect*, Mon. Not. R. Astron. Soc. 128, 295 (1964)
- B. Paczyński, *Gravitational microlensing by the galactic halo*, Astrophys. J. 304, 1 (1986)
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses* (Springer, 1992)
-/

@[expose] public section

open Real Set Filter Complex PhysicsMath.Mathematics
open scoped Topology ComplexConjugate InnerProductSpace

namespace PhysicsMath.Astrophysics.GravitationalLensing

variable {rs DL DS DLS θE θ β b u : ℝ}

/-- The **Einstein radius** `θ_E = √(2 r_s D_LS/(D_L D_S))`. -/
noncomputable def einsteinRadius (rs DL DS DLS : ℝ) : ℝ := √(2 * rs * DLS / (DL * DS))

/-- The lens map in one direction, `θ ↦ β = θ - θ_E²/θ`. -/
noncomputable def lensMap (θE θ : ℝ) : ℝ := θ - θE ^ 2 / θ

/-- **The lens equation of a point mass**: `θ - α D_LS/D_S` with `α = 2 r_s/(D_L θ)` is
`θ - θ_E²/θ`. -/
theorem lensEquation_pointLens (hrs : 0 ≤ rs) (hL : 0 < DL) (hS : 0 < DS) (hLS : 0 ≤ DLS) :
    θ - 2 * rs / (DL * θ) * (DLS / DS) = lensMap (einsteinRadius rs DL DS DLS) θ := by
  have h : 0 ≤ 2 * rs * DLS / (DL * DS) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hrs) hLS) (mul_pos hL hS).le
  rw [lensMap, einsteinRadius, sq_sqrt h]
  ring

/-- The image outside of the Einstein ring (for `β > 0`). -/
noncomputable def imagePlus (θE β : ℝ) : ℝ := (β + √(β ^ 2 + 4 * θE ^ 2)) / 2

/-- The second image. -/
noncomputable def imageMinus (θE β : ℝ) : ℝ := (β - √(β ^ 2 + 4 * θE ^ 2)) / 2

theorem sq_sqrt_images (θE β : ℝ) :
    √(β ^ 2 + 4 * θE ^ 2) ^ 2 = β ^ 2 + 4 * θE ^ 2 := sq_sqrt (by positivity)

theorem abs_lt_sqrt_images (hθE : 0 < θE) (β : ℝ) : |β| < √(β ^ 2 + 4 * θE ^ 2) := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))

theorem imagePlus_pos (hθE : 0 < θE) (β : ℝ) : 0 < imagePlus θE β := by
  have h := (abs_lt.1 (abs_lt_sqrt_images hθE β)).1
  unfold imagePlus
  linarith

theorem imageMinus_neg (hθE : 0 < θE) (β : ℝ) : imageMinus θE β < 0 := by
  have h := (abs_lt.1 (abs_lt_sqrt_images hθE β)).2
  unfold imageMinus
  linarith

/-- `θ₊ θ₋ = -θ_E²`: one image is inside and one outside of the ring. -/
theorem imagePlus_mul_imageMinus (θE β : ℝ) : imagePlus θE β * imageMinus θE β = -θE ^ 2 := by
  unfold imagePlus imageMinus
  linear_combination (-1 / 4 : ℝ) * sq_sqrt_images θE β

/-- For `β > 0` the image `θ₊` is outside and `θ₋` inside of the ring. -/
theorem einstein_lt_imagePlus (hθE : 0 < θE) (hβ : 0 < β) :
    θE < imagePlus θE β ∧ |imageMinus θE β| < θE := by
  have h1 : 2 * θE < √(β ^ 2 + 4 * θE ^ 2) := by
    rw [lt_sqrt (by positivity)]
    nlinarith
  have h2 : θE < imagePlus θE β := by
    unfold imagePlus
    linarith
  refine ⟨h2, ?_⟩
  rw [abs_of_neg (imageMinus_neg hθE β)]
  have h3 := imagePlus_mul_imageMinus θE β
  have h4 := imageMinus_neg hθE β
  have h5 := mul_lt_mul_of_pos_right h2 (neg_pos.2 h4)
  have h6 : θE * -imageMinus θE β < θE * θE := by
    rw [mul_neg (imagePlus θE β), h3, neg_neg, sq] at h5
    exact h5
  exact lt_of_mul_lt_mul_left h6 hθE.le

/-- **The images of a point lens**: for `θ_E > 0` the solutions `θ ≠ 0` of the lens equation are
exactly `θ₊` and `θ₋`. -/
theorem lensMap_eq_iff (hθ : θ ≠ 0) :
    lensMap θE θ = β ↔ θ = imagePlus θE β ∨ θ = imageMinus θE β := by
  have key : (θ - imagePlus θE β) * (θ - imageMinus θE β) = θ * (lensMap θE θ - β) := by
    have h1 := imagePlus_mul_imageMinus θE β
    have h2 : imagePlus θE β + imageMinus θE β = β := by
      unfold imagePlus imageMinus
      ring
    have h3 : θ * lensMap θE θ = θ ^ 2 - θE ^ 2 := by
      rw [lensMap, mul_sub, mul_div_cancel₀ _ hθ]
      ring
    linear_combination h1 - θ * h2 - h3
  rw [← sub_eq_zero (a := θ), ← sub_eq_zero (a := θ), ← mul_eq_zero, key, mul_eq_zero,
    or_iff_right hθ, sub_eq_zero]

/-! ### The images in the plane of the sky -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {θ' β' : E}

/-- **The Einstein ring**: a source on the axis is seen at all directions with `‖θ‖ = θ_E`. -/
theorem lens_eq_zero_iff (hθE : 0 ≤ θE) (hθ : θ' ≠ 0) :
    θ' - (θE ^ 2 / ‖θ'‖ ^ 2) • θ' = 0 ↔ ‖θ'‖ = θE := by
  have hr : 0 < ‖θ'‖ := norm_pos_iff.2 hθ
  have e : θ' - (θE ^ 2 / ‖θ'‖ ^ 2) • θ' = (1 - θE ^ 2 / ‖θ'‖ ^ 2) • θ' := by
    rw [sub_smul, one_smul]
  rw [e, smul_eq_zero, or_iff_left hθ, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'), eq_comm, sq_eq_sq₀ hr.le hθE]

/-- **The two images of a source off the axis** are on the line through the source and the lens, at
`θ₊` and `θ₋`. -/
theorem lens_eq_iff_of_ne_zero (hθE : 0 < θE) (hθ : θ' ≠ 0) (hβ : β' ≠ 0) :
    θ' - (θE ^ 2 / ‖θ'‖ ^ 2) • θ' = β'
      ↔ θ' = (imagePlus θE ‖β'‖ / ‖β'‖) • β' ∨ θ' = (imageMinus θE ‖β'‖ / ‖β'‖) • β' := by
  have hr : 0 < ‖θ'‖ := norm_pos_iff.2 hθ
  have hb : 0 < ‖β'‖ := norm_pos_iff.2 hβ
  have e : θ' - (θE ^ 2 / ‖θ'‖ ^ 2) • θ' = (1 - θE ^ 2 / ‖θ'‖ ^ 2) • θ' := by
    rw [sub_smul, one_smul]
  -- images of the form `(t/‖β‖) β`
  have hline : ∀ t : ℝ, t ≠ 0 → θ' = (t / ‖β'‖) • β' →
      (θ' - (θE ^ 2 / ‖θ'‖ ^ 2) • θ' = β' ↔ lensMap θE t = ‖β'‖) := by
    intro t ht h
    have hn : ‖θ'‖ ^ 2 = t ^ 2 := by
      rw [h, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hb.ne', sq_abs]
    have e2 : (1 - θE ^ 2 / t ^ 2) * (t / ‖β'‖) = lensMap θE t / ‖β'‖ := by
      rw [lensMap]
      field_simp
    rw [e, hn]
    conv_lhs => rw [h, smul_smul, e2]
    constructor
    · intro h1
      have h2 : (lensMap θE t / ‖β'‖ - 1) • β' = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      have h3 := (smul_eq_zero.1 h2).resolve_right hβ
      rwa [sub_eq_zero, div_eq_one_iff_eq hb.ne'] at h3
    · intro h1
      rw [h1, div_self hb.ne', one_smul]
  have hp := (imagePlus_pos hθE ‖β'‖).ne'
  have hm := (imageMinus_neg hθE ‖β'‖).ne
  constructor
  · intro h
    set c := 1 - θE ^ 2 / ‖θ'‖ ^ 2 with hc
    have hcθ : c • θ' = β' := e ▸ h
    have hc0 : c ≠ 0 := fun h0 => hβ (by rw [← hcθ, h0, zero_smul])
    have hθ'eq : θ' = (c⁻¹ * ‖β'‖ / ‖β'‖) • β' := by
      rw [mul_div_cancel_right₀ _ hb.ne', ← hcθ, inv_smul_smul₀ hc0]
    have ht : c⁻¹ * ‖β'‖ ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hb.ne'
    rcases (lensMap_eq_iff ht).1 ((hline _ ht hθ'eq).1 h) with h1 | h1
    · exact Or.inl (h1 ▸ hθ'eq)
    · exact Or.inr (h1 ▸ hθ'eq)
  · rintro (h | h)
    · exact (hline _ hp h).2 ((lensMap_eq_iff hp).2 (Or.inl rfl))
    · exact (hline _ hm h).2 ((lensMap_eq_iff hm).2 (Or.inr rfl))

/-! ### Magnification -/

/-- The **magnification** `μ = 1/(1 - (θ_E/θ)⁴)` of the image at `θ`, with the sign. -/
noncomputable def magnification (θE θ : ℝ) : ℝ := (1 - (θE / θ) ^ 4)⁻¹

theorem hasDerivAt_lensMap (hθ : θ ≠ 0) :
    HasDerivAt (lensMap θE) (1 + θE ^ 2 / θ ^ 2) θ := by
  have h := (hasDerivAt_id θ).sub ((hasDerivAt_const θ (θE ^ 2)).fun_div (hasDerivAt_id θ) hθ)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- **`μ = (θ/β) dθ/dβ`**: the ratio of the solid angles of the image and of the source. A ring
element of the source at `β` of the width `dβ` is seen at `θ` with the width `dθ`. -/
theorem deriv_lensMap_magnification (hθ : θ ≠ 0) :
    θ / lensMap θE θ * (deriv (lensMap θE) θ)⁻¹ = magnification θE θ := by
  rw [(hasDerivAt_lensMap hθ).deriv, magnification, lensMap]
  have h1 : 1 + θE ^ 2 / θ ^ 2 ≠ 0 := by positivity
  have e : 1 - (θE / θ) ^ 4 = (θ - θE ^ 2 / θ) / θ * (1 + θE ^ 2 / θ ^ 2) := by
    field_simp
    ring
  rw [e, mul_inv, inv_div]

/-- The lens map of the plane of the sky, written with complex numbers:
`z ↦ z - θ_E² z/|z|² = z - θ_E²/z̄`. -/
noncomputable def planarLensMap (θE : ℝ) (z : ℂ) : ℂ := z - (θE : ℂ) ^ 2 * (conj z)⁻¹

theorem planarLensMap_eq (θE : ℝ) {z : ℂ} (hz : z ≠ 0) :
    planarLensMap θE z = z - (θE ^ 2 / ‖z‖ ^ 2) • z := by
  have h1 : conj z ≠ 0 := (map_ne_zero _).2 hz
  have h2 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [planarLensMap, real_smul]
  push_cast
  rw [← mul_conj' z]
  field_simp

theorem hasFDerivAt_planarLensMap (θE : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (planarLensMap θE)
      (conjugateLinearMap 1 ((θE : ℂ) ^ 2 * ((conj z) ^ 2)⁻¹)) z := by
  have h1 : conj z ≠ 0 := (map_ne_zero _).2 hz
  have hinv := ((hasDerivAt_inv h1).hasFDerivAt.restrictScalars ℝ).comp z
    (conjCLE.hasFDerivAt (x := z))
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hinv.const_mul ((θE : ℂ) ^ 2))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [conjugateLinearMap_apply]
  ring

/-- **The determinant of the lens map of the plane** is `1 - (θ_E/|θ|)⁴`: the magnification
`μ = 1/det` is the ratio of the solid angles of a small image and of its source. -/
theorem det_fderiv_planarLensMap (θE : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (fderiv ℝ (planarLensMap θE) z).det = 1 - (θE / ‖z‖) ^ 4 := by
  rw [(hasFDerivAt_planarLensMap θE hz).fderiv, det_conjugateLinearMap, norm_one, norm_mul,
    norm_inv, norm_pow, norm_pow, norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private theorem magnification_images (hθE : 0 < θE) (β : ℝ) :
    magnification θE (imagePlus θE β)
        = imagePlus θE β ^ 2 / (β * √(β ^ 2 + 4 * θE ^ 2))
      ∧ magnification θE (imageMinus θE β)
        = -(imageMinus θE β ^ 2 / (β * √(β ^ 2 + 4 * θE ^ 2))) := by
  set w := √(β ^ 2 + 4 * θE ^ 2) with hw
  have hw0 : 0 < w := lt_of_le_of_lt (abs_nonneg β) (abs_lt_sqrt_images hθE β)
  have hw2 : w ^ 2 = β ^ 2 + 4 * θE ^ 2 := sq_sqrt_images θE β
  have hsum : imagePlus θE β + imageMinus θE β = β := by
    unfold imagePlus imageMinus
    ring
  have hdiff : imagePlus θE β - imageMinus θE β = w := by
    unfold imagePlus imageMinus
    rw [← hw]
    ring
  have hprod := imagePlus_mul_imageMinus θE β
  have key : ∀ p q : ℝ, p ≠ 0 → p * q = -θE ^ 2 → magnification θE p
      = p ^ 2 / ((p + q) * (p - q)) := by
    intro p q hp hpq
    have e : 1 - (θE / p) ^ 4 = (p + q) * (p - q) / p ^ 2 := by
      have h1 : θE ^ 4 = p ^ 2 * q ^ 2 := by
        have : (p * q) ^ 2 = (θE ^ 2) ^ 2 := by rw [hpq, neg_sq]
        linear_combination -this
      rw [div_pow, h1]
      field_simp
      ring
    rw [magnification, e, inv_div]
  refine ⟨?_, ?_⟩
  · rw [key _ _ (imagePlus_pos hθE β).ne' hprod, hsum, hdiff]
  · rw [key _ (imagePlus θE β) (imageMinus_neg hθE β).ne (by rw [mul_comm, hprod]),
      add_comm, hsum, show imageMinus θE β - imagePlus θE β = -w by rw [← hdiff]; ring,
      mul_neg, div_neg]

/-- `μ₊ + μ₋ = 1`. -/
theorem magnification_add (hθE : 0 < θE) (hβ : β ≠ 0) :
    magnification θE (imagePlus θE β) + magnification θE (imageMinus θE β) = 1 := by
  obtain ⟨h1, h2⟩ := magnification_images hθE β
  have hw0 : 0 < √(β ^ 2 + 4 * θE ^ 2) :=
    lt_of_le_of_lt (abs_nonneg β) (abs_lt_sqrt_images hθE β)
  have e : imagePlus θE β ^ 2 - imageMinus θE β ^ 2 = β * √(β ^ 2 + 4 * θE ^ 2) := by
    unfold imagePlus imageMinus
    ring
  rw [h1, h2, ← sub_eq_add_neg, div_sub_div_same, e, div_self (mul_ne_zero hβ hw0.ne')]

/-- The **total magnification** `(u² + 2)/(u √(u² + 4))` as a function of `u = |β|/θ_E`. -/
noncomputable def totalMagnification (u : ℝ) : ℝ := (u ^ 2 + 2) / (u * √(u ^ 2 + 4))

/-- **`|μ₊| + |μ₋| = (u² + 2)/(u √(u² + 4))`**, `u = |β|/θ_E`. -/
theorem abs_magnification_add (hθE : 0 < θE) (hβ : β ≠ 0) :
    |magnification θE (imagePlus θE β)| + |magnification θE (imageMinus θE β)|
      = totalMagnification (|β| / θE) := by
  obtain ⟨h1, h2⟩ := magnification_images hθE β
  set w := √(β ^ 2 + 4 * θE ^ 2) with hw
  have hw0 : 0 < w := lt_of_le_of_lt (abs_nonneg β) (abs_lt_sqrt_images hθE β)
  have hsum : imagePlus θE β ^ 2 + imageMinus θE β ^ 2 = β ^ 2 + 2 * θE ^ 2 := by
    unfold imagePlus imageMinus
    rw [← hw]
    have := sq_sqrt_images θE β
    rw [← hw] at this
    linear_combination (1 / 2 : ℝ) * this
  have hu : √((|β| / θE) ^ 2 + 4) = w / θE := by
    have e : (|β| / θE) ^ 2 + 4 = (β ^ 2 + 4 * θE ^ 2) / θE ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
    rw [e, sqrt_div (by positivity), sqrt_sq hθE.le]
  rw [h1, h2, abs_neg, abs_div, abs_div, abs_of_nonneg (sq_nonneg (imagePlus θE β)),
    abs_of_nonneg (sq_nonneg (imageMinus θE β)), abs_mul, abs_of_pos hw0, ← add_div, hsum,
    totalMagnification, hu]
  have := (abs_pos.2 hβ).ne'
  have := hθE.ne'
  have := hw0.ne'
  rw [div_pow, sq_abs]
  field_simp

/-- `A² = 1 + 4/(u² (u² + 4))`. -/
private theorem sq_totalMagnification (hu : 0 < u) :
    totalMagnification u ^ 2 = 1 + 4 / (u ^ 2 * (u ^ 2 + 4)) := by
  have h4 : 0 < u ^ 2 + 4 := by positivity
  rw [totalMagnification, div_pow, mul_pow, sq_sqrt h4.le]
  have := hu.ne'
  have := h4.ne'
  field_simp
  ring

private theorem totalMagnification_pos (hu : 0 < u) : 0 < totalMagnification u :=
  div_pos (by positivity) (mul_pos hu (sqrt_pos.2 (by positivity)))

/-- A lensed source is brighter than without the lens. -/
theorem one_lt_totalMagnification (hu : 0 < u) : 1 < totalMagnification u := by
  have h : 1 < totalMagnification u ^ 2 := by
    rw [sq_totalMagnification hu, lt_add_iff_pos_right]
    positivity
  exact (one_lt_sq_iff₀ (totalMagnification_pos hu).le).1 h

theorem strictAntiOn_totalMagnification : StrictAntiOn totalMagnification (Ioi 0) := by
  intro a (ha : 0 < a) c (hc : 0 < c) hac
  have h2 := pow_lt_pow_left₀ hac ha.le two_ne_zero
  have h : totalMagnification c ^ 2 < totalMagnification a ^ 2 := by
    rw [sq_totalMagnification ha, sq_totalMagnification hc]
    have h3 : a ^ 2 * (a ^ 2 + 4) < c ^ 2 * (c ^ 2 + 4) :=
      mul_lt_mul'' h2 (by linarith) (sq_nonneg a) (by positivity)
    have h4 := div_lt_div_of_pos_left (show (0 : ℝ) < 4 by norm_num)
      (show 0 < a ^ 2 * (a ^ 2 + 4) by positivity) h3
    linarith
  exact (sq_lt_sq₀ (totalMagnification_pos hc).le (totalMagnification_pos ha).le).1 h

/-- The magnification is unbounded for a source that approaches the axis. -/
theorem tendsto_totalMagnification_atTop : Tendsto totalMagnification (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun u : ℝ => (u ^ 2 + 2) / √(u ^ 2 + 4)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : √((0 : ℝ) ^ 2 + 4) = 2 := by
      rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    have h : ContinuousAt (fun u : ℝ => (u ^ 2 + 2) / √(u ^ 2 + 4)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      rw [h0]
      exact two_ne_zero
    have e : ((0 : ℝ) ^ 2 + 2) / √((0 : ℝ) ^ 2 + 4) = 1 := by
      rw [h0]
      norm_num
    exact e ▸ h.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_inv_nhdsGT_zero.atTop_mul_pos one_pos h1).congr fun u => ?_
  rw [totalMagnification]
  ring

/-! ### The light curve -/

/-- The distance from the axis, in Einstein radii, of a source that passes with constant velocity:
`u(t)² = u₀² + ((t - t₀)/t_E)²`. -/
noncomputable def passingDistance (u₀ t₀ tE t : ℝ) : ℝ := √(u₀ ^ 2 + ((t - t₀) / tE) ^ 2)

variable {u₀ t₀ tE t s : ℝ}

/-- **The light curve of Paczyński** is symmetric about `t₀`. -/
theorem paczynski_symm (u₀ t₀ tE s : ℝ) :
    totalMagnification (passingDistance u₀ t₀ tE (t₀ + s))
      = totalMagnification (passingDistance u₀ t₀ tE (t₀ - s)) := by
  have e : ((t₀ + s - t₀) / tE) ^ 2 = ((t₀ - s - t₀) / tE) ^ 2 := by ring
  simp only [passingDistance, e]

/-- **The light curve has its maximum at `t₀`**. -/
theorem paczynski_lt_max (hu : u₀ ≠ 0) (htE : tE ≠ 0) (ht : t ≠ t₀) :
    totalMagnification (passingDistance u₀ t₀ tE t)
      < totalMagnification (passingDistance u₀ t₀ tE t₀) := by
  have h0 : 0 < u₀ ^ 2 := by positivity
  have h1 : 0 < ((t - t₀) / tE) ^ 2 := by
    have := sub_ne_zero.2 ht
    positivity
  have e : passingDistance u₀ t₀ tE t₀ = √(u₀ ^ 2) := by simp [passingDistance]
  refine strictAntiOn_totalMagnification (a := passingDistance u₀ t₀ tE t₀)
    (b := passingDistance u₀ t₀ tE t) ?_ ?_ ?_
  · rw [e]
    exact sqrt_pos.2 h0
  · exact sqrt_pos.2 (add_pos h0 h1)
  · rw [e]
    exact sqrt_lt_sqrt h0.le (lt_add_of_pos_right _ h1)

end PhysicsMath.Astrophysics.GravitationalLensing
