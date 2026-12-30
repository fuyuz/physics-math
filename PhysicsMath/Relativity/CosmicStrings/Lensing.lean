module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.CosmicStrings.Cone

/-!
# The double images made by a cosmic string

A source behind a straight string, at the distance `l` from it, and an observer at the distance `d`
on the opposite side, with the missing angle `D = 2π(1 - α)`, `0 < D < π`. In the coordinates of
`Cone.lean` the observer is at `(ρ, θ) = (d, π)` and the source at `(ρ, θ) = (l, 0)`, where `θ` has
the period `2π`, so the source is at every `θ = 2πk`. A geodesic from the source to the observer
exists for `k = 0` and `k = 1` and for no other `k`: two light rays arrive, one on each side of the
string. The angle between them is `2 arctan(l sin(D/2)/(d + l cos(D/2)))`, which is
`D l/(l + d)` for small `D`. Because space is flat away from the string, the two images are of
equal brightness and undistorted; this is not formalized here.

## Physical assumptions
Light moves on null geodesics (see `General/Basic.lean`); the metric is that of `Spacetime.lean`
with a string of vanishing radius.

## Main definitions
- `IsRayFrom α d l k x`: a geodesic from the source, in the direction `θ = 2πk`, to the observer
- `rayAngle α d x₁ x₂`: the angle at the observer between two rays

## Main results
- `IsRayFrom.eq_zero_or_one`, `exists_null_ray`: there are exactly two images
- `rayAngle_eq`: the angle between them
- `hasDerivAt_imageAngle_zero`: it is `D l/(l + d)` to first order
- `missingAngle_of_mass`: for `Gm/c² = 10⁻⁶` the angle `D` is between `5.1″` and `5.2″`

## Not covered
Sources that are not exactly behind the string, and the finite thickness of the string.

## References
- A. Vilenkin, *Gravitational field of vacuum domain walls and strings*, Phys. Rev. D **23**, 852
  (1981), doi 10.1103/PhysRevD.23.852
- J. R. Gott, *Gravitational lensing effects of vacuum strings: exact solutions*, Astrophys. J.
  **288**, 422 (1985), doi 10.1086/162808
-/

@[expose] public section

open Set Real Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
  PhysicsMath.Relativity.General
open scoped ContDiff Topology Matrix

namespace PhysicsMath.Relativity.CosmicStrings

variable {α d l z : ℝ} {k : ℤ} {x x₁ x₂ : ℝ → Fin 4 → ℝ}

/-- A geodesic that starts at the source `(ρ, θ) = (l, 2πk)` at the parameter `0` and reaches the
observer `(ρ, θ) = (d, π)` at the parameter `1`, in the plane `z = const`. -/
structure IsRayFrom (α d l : ℝ) (k : ℤ) (x : ℝ → Fin 4 → ℝ) : Prop where
  isGeodesic : IsGeodesic (coneMetric α) x
  source_radius : x 0 1 = l
  source_angle : x 0 2 = 2 * π * k
  observer_radius : x 1 1 = d
  observer_angle : x 1 2 = π

/-- **Only two images are possible**: for a missing angle below `π` there is no ray from the source
except for `k = 0` and `k = 1`. -/
theorem IsRayFrom.eq_zero_or_one (h : IsRayFrom α d l k x) (hα : 1 / 2 < α) : k = 0 ∨ k = 1 := by
  have hα0 : 0 < α := one_half_pos.trans hα
  have h1 := IsGeodesic.abs_theta_sub_lt h.isGeodesic hα0.ne' 1 0
  rw [h.observer_angle, h.source_angle, abs_of_pos hα0, lt_div_iff₀ hα0] at h1
  have h2 : |(1 : ℝ) - 2 * k| * α < 1 := by
    have e : π - 2 * π * k = π * (1 - 2 * k) := by ring
    rw [e, abs_mul, abs_of_pos pi_pos, mul_assoc] at h1
    exact lt_of_mul_lt_mul_left (h1.trans_eq (mul_one _).symm) pi_pos.le
  have h3 : |(1 : ℝ) - 2 * k| < 2 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have h4 : |1 - 2 * k| < 2 := by exact_mod_cast h3
  rw [abs_lt] at h4
  omega

/-! #### A straight line of the unrolled plane as a curve on the cone -/

/-- The point of the cone over the straight line `(a + s u, b + s v)` of the unrolled plane, with
`h = a v - b u`, the time `s T` and the height `z`. -/
private noncomputable def linePath (α a b u v θ₀ h T z s : ℝ) : Fin 4 → ℝ :=
  ![s * T, √((a + s * u) ^ 2 + (b + s * v) ^ 2),
    θ₀ + (arctan (((u ^ 2 + v ^ 2) * s + (a * u + b * v)) / h)
      - arctan ((a * u + b * v) / h)) / α, z]

/-- The velocity of `linePath`. -/
private noncomputable def lineVelocity (α a b u v h T s : ℝ) : Fin 4 → ℝ :=
  ![T, ((a + s * u) * u + (b + s * v) * v) / √((a + s * u) ^ 2 + (b + s * v) ^ 2),
    h / (α * √((a + s * u) ^ 2 + (b + s * v) ^ 2) ^ 2), 0]

variable {a b u v θ₀ h T s : ℝ}

/-- A line with `h ≠ 0` does not meet the string. -/
private theorem line_sq_pos (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    0 < (a + s * u) ^ 2 + (b + s * v) ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun hz => h0 ?_
  have h1 : a + s * u = 0 := by nlinarith [sq_nonneg (a + s * u), sq_nonneg (b + s * v)]
  have h2 : b + s * v = 0 := by nlinarith [sq_nonneg (a + s * u), sq_nonneg (b + s * v)]
  rw [hh]
  linear_combination v * h1 - u * h2

/-- Lagrange's identity for the line. -/
private theorem line_lagrange (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    h ^ 2 + ((u ^ 2 + v ^ 2) * s + (a * u + b * v)) ^ 2
      = (u ^ 2 + v ^ 2) * √((a + s * u) ^ 2 + (b + s * v) ^ 2) ^ 2 := by
  rw [sq_sqrt (line_sq_pos hh h0 s).le, hh]
  ring

private theorem hasDerivAt_add_mul (p q s : ℝ) : HasDerivAt (fun s => p + s * q) q s := by
  simpa using ((hasDerivAt_id s).mul_const q).const_add p

private theorem hasDerivAt_lineRadius (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => √((a + s * u) ^ 2 + (b + s * v) ^ 2))
      (((a + s * u) * u + (b + s * v) * v) / √((a + s * u) ^ 2 + (b + s * v) ^ 2)) s := by
  have hsq := line_sq_pos hh h0 s
  refine ((((hasDerivAt_add_mul a u s).fun_pow 2).add
    ((hasDerivAt_add_mul b v s).fun_pow 2)).sqrt hsq.ne').congr_deriv ?_
  have := (sqrt_pos.2 hsq).ne'
  simp only [Pi.add_apply]
  push_cast
  field_simp

private theorem hasDerivAt_lineAngle (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => θ₀ + (arctan (((u ^ 2 + v ^ 2) * s + (a * u + b * v)) / h)
      - arctan ((a * u + b * v) / h)) / α)
      (h / (α * √((a + s * u) ^ 2 + (b + s * v) ^ 2) ^ 2)) s := by
  have key := line_lagrange hh h0 s
  have hr := (sqrt_pos.2 (line_sq_pos hh h0 s)).ne'
  set c := a * u + b * v
  set V := u ^ 2 + v ^ 2
  set ρ := √((a + s * u) ^ 2 + (b + s * v) ^ 2)
  have h1 := (((((hasDerivAt_id s).const_mul V).add_const c).div_const h).arctan.sub_const
    (arctan (c / h))).div_const α |>.const_add θ₀
  refine h1.congr_deriv ?_
  have hV0 : V ≠ 0 := fun hz => by
    rw [hz, zero_mul, zero_mul, zero_add] at key
    exact h0 (by nlinarith [sq_nonneg h, sq_nonneg c])
  have e : 1 + ((V * s + c) / h) ^ 2 = V * ρ ^ 2 / h ^ 2 := by
    rw [← key]
    field_simp
  simp only [id_eq]
  rw [e]
  field_simp

private theorem hasDerivAt_linePath (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    HasDerivAt (linePath α a b u v θ₀ h T z) (lineVelocity α a b u v h T s) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((hasDerivAt_id s).mul_const T).congr_deriv (one_mul T)
  · exact hasDerivAt_lineRadius hh h0 s
  · exact hasDerivAt_lineAngle hh h0 s
  · exact hasDerivAt_const _ _

private theorem contDiff_linePath (hh : h = a * v - b * u) (h0 : h ≠ 0) :
    ContDiff ℝ 2 (linePath α a b u v θ₀ h T z) := by
  have hρc : ContDiff ℝ 2 fun s => √((a + s * u) ^ 2 + (b + s * v) ^ 2) := by
    refine ContDiff.sqrt ?_ fun s => (line_sq_pos hh h0 s).ne'
    fun_prop
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_id.mul contDiff_const
  · exact hρc
  · exact contDiff_const.add
      ((((contDiff_const.mul contDiff_id).add contDiff_const).div_const h).arctan.sub
        contDiff_const |>.div_const α)
  · exact contDiff_const

/-- `linePath` satisfies the geodesic equation of the cone. -/
private theorem hasDerivAt_lineVelocity (hα : α ≠ 0) (hh : h = a * v - b * u) (h0 : h ≠ 0) (s : ℝ) :
    HasDerivAt (lineVelocity α a b u v h T)
      (-geodesicTerm (coneMetric α) (linePath α a b u v θ₀ h T z s)
        (lineVelocity α a b u v h T s)) s := by
  have hr := (sqrt_pos.2 (line_sq_pos hh h0 s)).ne'
  have dρ := hasDerivAt_lineRadius hh h0 s
  have hm : linePath α a b u v θ₀ h T z s ∈ stringDomain fun r => α * r := mul_ne_zero hα hr
  have hd1 : deriv (fun r : ℝ => α * r) = fun _ => α :=
    funext fun r => ((hasDerivAt_id r).const_mul α).deriv.trans (mul_one α)
  rw [coneMetric, geodesicTerm_stringMetric (contDiff_coneProfile α) hm, hd1]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hasDerivAt_const s T).congr_deriv (by simp [lineVelocity])
  · have hn : HasDerivAt (fun s => (a + s * u) * u + (b + s * v) * v) (u ^ 2 + v ^ 2) s :=
      (((hasDerivAt_add_mul a u s).mul_const u).add
        ((hasDerivAt_add_mul b v s).mul_const v)).congr_deriv (by ring)
    refine (hn.fun_div dρ hr).congr_deriv ?_
    have hl : (u ^ 2 + v ^ 2) * √((a + s * u) ^ 2 + (b + s * v) ^ 2) ^ 2
        - ((a + s * u) * u + (b + s * v) * v) ^ 2 = h ^ 2 := by
      rw [← line_lagrange hh h0 s]
      ring
    simp only [Fin.mk_one, Fin.isValue, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      linePath, lineVelocity, Matrix.cons_val]
    generalize √((a + s * u) ^ 2 + (b + s * v) ^ 2) = ρ at hr hl ⊢
    field_simp
    linear_combination hl
  · refine ((hasDerivAt_const s h).fun_div ((dρ.fun_pow 2).const_mul α)
      (mul_ne_zero hα (pow_ne_zero 2 hr))).congr_deriv ?_
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.neg_apply, linePath, lineVelocity,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize √((a + s * u) ^ 2 + (b + s * v) ^ 2) = ρ at hr ⊢
    push_cast
    field_simp
    ring
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [lineVelocity])

/-- The length of the velocity of `linePath`: `T² - (u² + v²)`, as in the unrolled plane. -/
private theorem lineVelocity_dotProduct (hα : α ≠ 0) (hh : h = a * v - b * u) (h0 : h ≠ 0)
    (s : ℝ) :
    lineVelocity α a b u v h T s ⬝ᵥ ((coneMetric α).toFun (linePath α a b u v θ₀ h T z s)
      *ᵥ lineVelocity α a b u v h T s) = T ^ 2 - (u ^ 2 + v ^ 2) := by
  have hr := (sqrt_pos.2 (line_sq_pos hh h0 s)).ne'
  have hlag : ((a + s * u) * u + (b + s * v) * v) ^ 2 + h ^ 2
      = (u ^ 2 + v ^ 2) * √((a + s * u) ^ 2 + (b + s * v) ^ 2) ^ 2 := by
    rw [sq_sqrt (line_sq_pos hh h0 s).le, hh]
    ring
  rw [coneMetric, stringMetric_toFun]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, stringDiagonal, linePath,
    lineVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination -hlag

/-- A straight line of the unrolled plane that does not meet the string is a geodesic. -/
private theorem exists_geodesic_of_line (hα : α ≠ 0) (hh : h = a * v - b * u) (h0 : h ≠ 0) :
    ∃ x : ℝ → Fin 4 → ℝ, IsGeodesic (coneMetric α) x ∧
      (∀ s, x s 0 = s * T ∧ x s 1 = √((a + s * u) ^ 2 + (b + s * v) ^ 2) ∧
        x s 2 = θ₀ + (arctan (((u ^ 2 + v ^ 2) * s + (a * u + b * v)) / h)
          - arctan ((a * u + b * v) / h)) / α ∧ x s 3 = z) ∧
      (∀ s, deriv x s 0 = T ∧
        deriv x s 1 = ((a + s * u) * u + (b + s * v) * v) / x s 1 ∧
        deriv x s 2 = h / (α * x s 1 ^ 2) ∧ deriv x s 3 = 0) ∧
      ∀ s, deriv x s ⬝ᵥ ((coneMetric α).toFun (x s) *ᵥ deriv x s) = T ^ 2 - (u ^ 2 + v ^ 2) := by
  have hdx : deriv (linePath α a b u v θ₀ h T z) = lineVelocity α a b u v h T :=
    funext fun s => (hasDerivAt_linePath hh h0 s).deriv
  have hm : ∀ s, linePath α a b u v θ₀ h T z s ∈ stringDomain fun r => α * r := fun s =>
    mul_ne_zero hα (sqrt_pos.2 (line_sq_pos hh h0 s)).ne'
  refine ⟨linePath α a b u v θ₀ h T z, ⟨contDiff_linePath hh h0, hm, fun s => ?_⟩,
    fun s => ⟨rfl, rfl, rfl, rfl⟩, fun s => ?_, fun s => ?_⟩
  · rw [hdx]
    exact hasDerivAt_lineVelocity hα hh h0 s
  · rw [hdx]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hdx]
    exact lineVelocity_dotProduct hα hh h0 s

/-- A geodesic from the source that starts towards the observer's point of the unrolled plane
arrives at the angle `π`. -/
private theorem angle_at_observer (hg : IsGeodesic (coneMetric α) x) (hα : 1 / 2 < α) (hα1 : α < 1)
    (hd : 0 < d) (hl : 0 < l) (hk : k = 0 ∨ k = 1) (h0r : x 0 1 = l) (h0θ : x 0 2 = 2 * π * k)
    (h1r : x 1 1 = d)
    (hr' : l * deriv x 0 1 = l * cos (α * (2 * π * k)) * (d * cos (α * π)
          - l * cos (α * (2 * π * k)))
        + l * sin (α * (2 * π * k)) * (d * sin (α * π) - l * sin (α * (2 * π * k))))
    (hθ' : α * l ^ 2 * deriv x 0 2 = l * cos (α * (2 * π * k)) * (d * sin (α * π)
          - l * sin (α * (2 * π * k)))
        - l * sin (α * (2 * π * k)) * (d * cos (α * π) - l * cos (α * (2 * π * k)))) :
    x 1 2 = π := by
  have hα0 : 0 < α := one_half_pos.trans hα
  set φ := α * (2 * π * k) with hφ
  set a := l * cos φ with ha
  set b := l * sin φ with hb
  set u := d * cos (α * π) - a with hu
  set v := d * sin (α * π) - b with hv
  have hun : unrolled α x 1 = (a + u, b + v) := by
    have hPV : unrolled α x 0 = (a, b) := by
      rw [unrolled, h0r, h0θ, ← hφ, ha, hb]
    have hV : unrolledVelocity α x 0 = (u, v) := by
      have h1 : deriv x 0 1 = (a * u + b * v) / l := by
        rw [← hr', mul_div_cancel_left₀ _ hl.ne']
      have h2 : α * x 0 1 * deriv x 0 2 = (a * v - b * u) / l := by
        rw [← hθ', h0r]
        have := hl.ne'
        field_simp
      have hcs := sin_sq_add_cos_sq φ
      rw [unrolledVelocity, h0θ, ← hφ, h1, h2]
      have := hl.ne'
      refine Prod.ext ?_ ?_
      · rw [ha, hb]
        field_simp
        linear_combination u * hcs
      · rw [ha, hb]
        field_simp
        linear_combination v * hcs
    rw [(IsGeodesic.unrolled_eq hg hα0.ne' 1).1, hPV, hV, one_smul, Prod.mk_add_mk]
  have hau : a + u = d * cos (α * π) := by rw [hu]; ring
  have hbv : b + v = d * sin (α * π) := by rw [hv]; ring
  rw [unrolled, h1r, hau, hbv] at hun
  have hc : cos (α * x 1 2) = cos (α * π) := mul_left_cancel₀ hd.ne' (congrArg Prod.fst hun)
  have hs : sin (α * x 1 2) = sin (α * π) := mul_left_cancel₀ hd.ne' (congrArg Prod.snd hun)
  have hcos : cos (α * x 1 2 - α * π) = 1 := by
    rw [cos_sub, hc, hs]
    linear_combination sin_sq_add_cos_sq (α * π)
  have hbound : |α * x 1 2 - α * π| < 2 * π := by
    have h1 := IsGeodesic.abs_theta_sub_lt hg hα0.ne' 1 0
    rw [h0θ, abs_of_pos hα0, lt_div_iff₀ hα0] at h1
    have h2 : |α * x 1 2 - φ| < π := by
      rw [hφ, ← mul_sub, abs_mul, abs_of_pos hα0, mul_comm]
      exact h1
    have h3 : |φ - α * π| < π := by
      have h4 : α * π < π := mul_lt_of_lt_one_left pi_pos hα1
      have h5 : |φ - α * π| = α * π := by
        have h6 : 0 < α * π := mul_pos hα0 pi_pos
        rcases hk with rfl | rfl
        · rw [hφ, Int.cast_zero, mul_zero, mul_zero, zero_sub, abs_neg, abs_of_pos h6]
        · rw [hφ, Int.cast_one, show α * (2 * π * 1) - α * π = α * π by ring, abs_of_pos h6]
      rwa [h5]
    calc |α * x 1 2 - α * π| ≤ |α * x 1 2 - φ| + |φ - α * π| := abs_sub_le _ _ _
      _ < 2 * π := by linarith
  have hz := (cos_eq_one_iff_of_lt_of_lt (abs_lt.1 hbound).1 (abs_lt.1 hbound).2).1 hcos
  rw [sub_eq_zero] at hz
  exact mul_left_cancel₀ hα0.ne' hz

/-- **The two images exist**: for `k = 0` and `k = 1` there is a light ray, a null geodesic, from
the source to the observer. -/
theorem exists_null_ray (hα : 1 / 2 < α) (hα1 : α < 1) (hd : 0 < d) (hl : 0 < l)
    (hk : k = 0 ∨ k = 1) (z : ℝ) :
    ∃ x, IsRayFrom α d l k x ∧ (∀ s, x s 3 = z) ∧ 0 < deriv x 0 0 ∧
      ∀ s, deriv x s ⬝ᵥ ((coneMetric α).toFun (x s) *ᵥ deriv x s) = 0 := by
  have hα0 : 0 < α := one_half_pos.trans hα
  have hsin : 0 < sin (α * π) := by
    refine sin_pos_of_pos_of_lt_pi (mul_pos hα0 pi_pos) ?_
    exact mul_lt_of_lt_one_left pi_pos hα1
  set φ := α * (2 * π * k) with hφ
  set a := l * cos φ with ha
  set b := l * sin φ with hb
  set u := d * cos (α * π) - a with hu
  set v := d * sin (α * π) - b with hv
  set h := a * v - b * u with hh
  have h0 : h ≠ 0 := by
    have hhsin : h = l * d * sin (α * π - φ) := by
      rw [hh, hu, hv, ha, hb, sin_sub]
      ring
    have hgap : sin (α * π - φ) ≠ 0 := by
      rcases hk with rfl | rfl
      · rw [hφ, Int.cast_zero, mul_zero, mul_zero, sub_zero]
        exact hsin.ne'
      · rw [hφ, Int.cast_one, show α * π - α * (2 * π * 1) = -(α * π) by ring, sin_neg]
        exact neg_ne_zero.2 hsin.ne'
    rw [hhsin]
    exact mul_ne_zero (mul_pos hl hd).ne' hgap
  have huv : 0 < u ^ 2 + v ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun hz => h0 ?_
    have h1 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have h2 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    rw [hh, h1, h2]
    ring
  obtain ⟨x, hg, hx, hx', hnull⟩ := exists_geodesic_of_line hα0.ne' (θ₀ := 2 * π * k)
    (T := √(u ^ 2 + v ^ 2)) (z := z) hh h0
  have hrad0 : x 0 1 = l := by
    rw [(hx 0).2.1, ← sqrt_sq hl.le]
    congr 1
    rw [ha, hb]
    linear_combination l ^ 2 * sin_sq_add_cos_sq φ
  have hrad1 : x 1 1 = d := by
    rw [(hx 1).2.1, ← sqrt_sq hd.le]
    congr 1
    rw [hu, hv]
    linear_combination d ^ 2 * sin_sq_add_cos_sq (α * π)
  have hang0 : x 0 2 = 2 * π * k := by
    rw [(hx 0).2.2.1]
    simp
  have hang1 : x 1 2 = π := by
    refine angle_at_observer hg hα hα1 hd hl hk hrad0 hang0 hrad1 ?_ ?_
    · rw [(hx' 0).2.1, hrad0, mul_div_cancel₀ _ hl.ne', zero_mul, zero_mul, add_zero, add_zero]
    · rw [(hx' 0).2.2.1, hrad0]
      change _ = h
      have := hα0.ne'
      have := hl.ne'
      field_simp
  refine ⟨x, ⟨hg, hrad0, hang0, hrad1, hang1⟩, fun s => (hx s).2.2.2, ?_, fun s => ?_⟩
  · rw [(hx' 0).1]
    exact sqrt_pos.2 huv
  · rw [hnull, sq_sqrt huv.le, sub_self]

/-! ### The angle between the images -/

/-- The cosine of the **angle** at the observer between the spatial directions of two rays, from the
spatial part of the metric there. -/
noncomputable def rayCos (α d : ℝ) (x₁ x₂ : ℝ → Fin 4 → ℝ) : ℝ :=
  (deriv x₁ 1 1 * deriv x₂ 1 1 + (α * d) ^ 2 * deriv x₁ 1 2 * deriv x₂ 1 2)
    / (√(deriv x₁ 1 1 ^ 2 + (α * d) ^ 2 * deriv x₁ 1 2 ^ 2)
      * √(deriv x₂ 1 1 ^ 2 + (α * d) ^ 2 * deriv x₂ 1 2 ^ 2))

/-- The angle at the observer between two rays. -/
noncomputable def rayAngle (α d : ℝ) (x₁ x₂ : ℝ → Fin 4 → ℝ) : ℝ := arccos (rayCos α d x₁ x₂)

/-- The angle `2 arctan(l sin(D/2)/(d + l cos(D/2)))` between the two images, for the missing angle
`D`. -/
noncomputable def imageAngle (d l D : ℝ) : ℝ := 2 * arctan (l * sin (D / 2) / (d + l * cos (D / 2)))

/-- The velocity of a ray at the observer, in the unrolled plane. -/
private theorem IsRayFrom.velocity (h : IsRayFrom α d l k x) (hα : α ≠ 0) :
    unrolledVelocity α x 1
      = (d * cos (α * π) - l * cos (α * (2 * π * k)),
          d * sin (α * π) - l * sin (α * (2 * π * k))) := by
  obtain ⟨hP, hV, -⟩ := IsGeodesic.unrolled_eq h.isGeodesic hα 1
  rw [one_smul] at hP
  rw [hV, eq_sub_of_add_eq' hP.symm, unrolled, unrolled, h.observer_radius, h.observer_angle,
    h.source_radius, h.source_angle, Prod.mk_sub_mk]

/-- **The angle between the two images** is `2 arctan(l sin(D/2)/(d + l cos(D/2)))`. -/
theorem rayAngle_eq (h₁ : IsRayFrom α d l 0 x₁) (h₂ : IsRayFrom α d l 1 x₂) (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hd : 0 < d) (hl : 0 < l) :
    rayAngle α d x₁ x₂ = imageAngle d l (2 * π * (1 - α)) := by
  have hα0 : 0 < α := one_half_pos.trans hα
  set D := 2 * π * (1 - α) with hD
  have hD0 : 0 ≤ D / 2 := by
    rw [hD]
    have := mul_nonneg pi_pos.le (sub_nonneg.2 hα1)
    linarith
  have hD1 : D / 2 < π / 2 := by
    rw [hD]
    nlinarith [pi_pos]
  have hc : 0 ≤ cos (D / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hD1.le⟩
  have hs : 0 ≤ sin (D / 2) := sin_nonneg_of_nonneg_of_le_pi hD0 (by linarith [pi_pos])
  set p := d + l * cos (D / 2) with hp
  set q := l * sin (D / 2) with hq
  have hp0 : 0 < p := add_pos_of_pos_of_nonneg hd (mul_nonneg hl.le hc)
  have hq0 : 0 ≤ q := mul_nonneg hl.le hs
  have eD : α * π = π - D / 2 := by rw [hD]; ring
  have eD' : α * (2 * π * ((1 : ℤ) : ℝ)) = 2 * π - D := by rw [hD]; push_cast; ring
  have hcos : cos (α * π) = -cos (D / 2) := by rw [eD, cos_pi_sub]
  have hsin : sin (α * π) = sin (D / 2) := by rw [eD, sin_pi_sub]
  -- the metric product of two velocities is the Euclidean product in the unrolled plane
  have dot : ∀ {x y : ℝ → Fin 4 → ℝ} {i j : ℤ}, IsRayFrom α d l i x → IsRayFrom α d l j y →
      deriv x 1 1 * deriv y 1 1 + (α * d) ^ 2 * deriv x 1 2 * deriv y 1 2
        = (unrolledVelocity α x 1).1 * (unrolledVelocity α y 1).1
          + (unrolledVelocity α x 1).2 * (unrolledVelocity α y 1).2 := by
    intro x y i j hx hy
    simp only [unrolledVelocity, hx.observer_radius, hx.observer_angle, hy.observer_radius,
      hy.observer_angle]
    linear_combination -(deriv x 1 1 * deriv y 1 1 + (α * d) ^ 2 * deriv x 1 2 * deriv y 1 2)
      * sin_sq_add_cos_sq (α * π)
  have sq' : ∀ {x : ℝ → Fin 4 → ℝ} {i : ℤ}, IsRayFrom α d l i x →
      deriv x 1 1 ^ 2 + (α * d) ^ 2 * deriv x 1 2 ^ 2
        = (unrolledVelocity α x 1).1 * (unrolledVelocity α x 1).1
          + (unrolledVelocity α x 1).2 * (unrolledVelocity α x 1).2 := fun hx => by
    rw [← dot hx hx]
    ring
  have e11 : deriv x₁ 1 1 ^ 2 + (α * d) ^ 2 * deriv x₁ 1 2 ^ 2 = p ^ 2 + q ^ 2 := by
    rw [sq' h₁, h₁.velocity hα0.ne', Int.cast_zero, mul_zero, mul_zero, cos_zero, sin_zero, hcos,
      hsin, hp, hq]
    linear_combination (d ^ 2 - l ^ 2) * sin_sq_add_cos_sq (D / 2)
  have e22 : deriv x₂ 1 1 ^ 2 + (α * d) ^ 2 * deriv x₂ 1 2 ^ 2 = p ^ 2 + q ^ 2 := by
    rw [sq' h₂, h₂.velocity hα0.ne', eD', cos_two_pi_sub, sin_two_pi_sub, hcos, hsin, hp, hq]
    have h2 : D = 2 * (D / 2) := by ring
    rw [h2, cos_two_mul', sin_two_mul, ← h2]
    linear_combination (d ^ 2 + 2 * d * l * cos (D / 2)
      + l ^ 2 * (sin (D / 2) ^ 2 + cos (D / 2) ^ 2)) * sin_sq_add_cos_sq (D / 2)
  have e12 : deriv x₁ 1 1 * deriv x₂ 1 1 + (α * d) ^ 2 * deriv x₁ 1 2 * deriv x₂ 1 2
      = p ^ 2 - q ^ 2 := by
    rw [dot h₁ h₂, h₁.velocity hα0.ne', h₂.velocity hα0.ne', eD', cos_two_pi_sub,
      sin_two_pi_sub, hcos, hsin, Int.cast_zero, mul_zero, mul_zero, cos_zero, sin_zero, hp, hq]
    have h2 : D = 2 * (D / 2) := by ring
    rw [h2, cos_two_mul', sin_two_mul, ← h2]
    linear_combination (d ^ 2 + d * l * cos (D / 2)) * sin_sq_add_cos_sq (D / 2)
  have hsum : 0 < p ^ 2 + q ^ 2 := by positivity
  have hcosψ : cos (2 * arctan (q / p)) = (p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2) := by
    rw [cos_two_mul, cos_sq_arctan]
    have := hp0.ne'
    have := hsum.ne'
    field_simp
    ring
  have h0 : 0 ≤ arctan (q / p) := arctan_nonneg.2 (div_nonneg hq0 hp0.le)
  have h1 := arctan_lt_pi_div_two (q / p)
  rw [rayAngle, rayCos, e11, e22, e12, mul_self_sqrt hsum.le, ← hcosψ,
    arccos_cos (by linarith) (by linarith), imageAngle]

/-- **For a small missing angle** the angle between the images is `D l/(l + d)`. -/
theorem hasDerivAt_imageAngle_zero (hdl : d + l ≠ 0) :
    HasDerivAt (imageAngle d l) (l / (l + d)) 0 := by
  have h2 : HasDerivAt (fun D : ℝ => D / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have h0 : d + l * cos (0 / 2) ≠ 0 := by simpa using hdl
  have h := (((h2.sin.const_mul l).fun_div ((h2.cos.const_mul l).const_add d) h0).arctan.const_mul
    2)
  refine h.congr_deriv ?_
  simp only [zero_div, sin_zero, cos_zero, mul_zero, zero_div, mul_one]
  rw [add_comm l d]
  field_simp
  ring

/-- **A string with `Gm/c² = 10⁻⁶`** has a missing angle `8πGm/c²` between `5.1″` and `5.2″`. -/
theorem missingAngle_of_mass :
    51 / 10 * (π / (180 * 3600)) < 8 * π * (1 / 10 ^ 6) ∧
      8 * π * (1 / 10 ^ 6) < 52 / 10 * (π / (180 * 3600)) := by
  have := pi_pos
  constructor <;> linarith

end PhysicsMath.Relativity.CosmicStrings
