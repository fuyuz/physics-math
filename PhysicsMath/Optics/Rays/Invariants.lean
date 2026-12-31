module

public import PhysicsMath.Mathematics.GradientComp
public import PhysicsMath.Optics.Rays.Basic

/-!
# Conserved quantities along light rays

A symmetry of the index gives a quantity that is constant along every ray. In a layered medium
this is Snell's law `n sin θ = const`, which also gives the turning point of a mirage; in a
medium with spherical symmetry it is Bouguer's invariant `n r sin φ`.

## Physical assumptions
Geometrical optics in an isotropic medium with the index `n`, as in `Rays/Basic.lean`.

Not covered: reflection at the turning point as a wave.

## Main results
- `IsRayOn.inner_momentum_eq`: the conservation law for a symmetry `x ↦ Ax + b`
- `IsRayOn.snell`, `IsRayOn.turningPoint_iff`: layered media
- `IsRayOn.bouguer`: spherical symmetry
- `isRayOn_parabola`: for `n²` linear in the height the rays are parabolas

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped RealInnerProductSpace

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : E → ℝ} {s : Set ℝ} {r : ℝ → E}

/-- The optical momentum `p = n r'/|r'|` of a ray. -/
noncomputable def rayMomentum (n : E → ℝ) (r : ℝ → E) (t : ℝ) : E :=
  (n (r t) / ‖deriv r t‖) • deriv r t

/-- **Noether's theorem for rays**: if the index does not change under the infinitesimal motions
`x ↦ Ax + b` with skew `A`, then `⟨p, Ar + b⟩` is constant along the ray. -/
theorem IsRayOn.inner_momentum_eq (h : IsRayOn n s r) (hs : IsPreconnected s) (A : E →L[ℝ] E)
    (b : E) (hA : ∀ v, ⟪v, A v⟫ = 0) (hn : ∀ t ∈ s, ⟪gradient n (r t), A (r t) + b⟫ = 0)
    {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    ⟪rayMomentum n r t, A (r t) + b⟫ = ⟪rayMomentum n r u, A (r u) + b⟫ := by
  have hd : ∀ t ∈ s, HasDerivAt (fun t => ⟪rayMomentum n r t, A (r t) + b⟫) 0 t := by
    intro t ht
    have hr := hasDerivAt_of_contDiffOn_two h.isOpen h.contDiffOn ht
    have hp : HasDerivAt (rayMomentum n r) (‖deriv r t‖ • gradient n (r t)) t := h.equation t ht
    refine (hp.inner ℝ ((A.hasFDerivAt.comp_hasDerivAt t hr).add_const b)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [rayMomentum, real_inner_smul_left, real_inner_smul_left, hA, hn t ht, mul_zero,
      mul_zero, add_zero]
  exact h.isOpen.is_const_of_deriv_eq_zero hs
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv)
    ht hu

omit [CompleteSpace E] in
/-- `|p| = n` for a regular curve in a medium with `n ≥ 0`. -/
theorem norm_rayMomentum {t : ℝ} (hn : 0 ≤ n (r t)) (hr : deriv r t ≠ 0) :
    ‖rayMomentum n r t‖ = n (r t) := by
  rw [rayMomentum, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hn,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hr)]

/-! ### Layered media -/

/-- The component of `p` along the layers, for layers that are orthogonal to the unit vector
`e`. Its length is `n sin θ`. -/
noncomputable def horizontalMomentum (e : E) (n : E → ℝ) (r : ℝ → E) (t : ℝ) : E :=
  rayMomentum n r t - ⟪e, rayMomentum n r t⟫ • e

/-- **Snell's law in a layered medium**: if `∇n` is everywhere parallel to `e`, the component of
`p` along the layers is constant: `n sin θ = const`. -/
theorem IsRayOn.snell (h : IsRayOn n s r) (hs : IsPreconnected s) {e : E} (he : ‖e‖ = 1)
    (hn : ∀ t ∈ s, ∃ c : ℝ, gradient n (r t) = c • e) {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    horizontalMomentum e n r t = horizontalMomentum e n r u := by
  have key : ∀ v : E, ⟪e, v⟫ = 0 → ⟪rayMomentum n r t, v⟫ = ⟪rayMomentum n r u, v⟫ := by
    intro v hv
    have := h.inner_momentum_eq hs 0 v (by simp) (fun w hw => ?_) ht hu
    · simpa using this
    obtain ⟨c, hc⟩ := hn w hw
    rw [hc, zero_apply, zero_add, real_inner_smul_left, hv, mul_zero]
  have perp : ∀ w : ℝ, ⟪e, horizontalMomentum e n r w⟫ = 0 := by
    intro w
    rw [horizontalMomentum, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  have hd : ⟪e, horizontalMomentum e n r t - horizontalMomentum e n r u⟫ = 0 := by
    rw [inner_sub_right, perp, perp, sub_zero]
  have h0 : ⟪horizontalMomentum e n r t - horizontalMomentum e n r u,
      horizontalMomentum e n r t - horizontalMomentum e n r u⟫ = 0 := by
    have k := key _ hd
    have c : ∀ w : ℝ, ⟪horizontalMomentum e n r w,
        horizontalMomentum e n r t - horizontalMomentum e n r u⟫
        = ⟪rayMomentum n r w, horizontalMomentum e n r t - horizontalMomentum e n r u⟫ := by
      intro w
      conv_lhs => arg 2; rw [horizontalMomentum]
      rw [inner_sub_left, real_inner_smul_left, hd, mul_zero, sub_zero]
    rw [inner_sub_left, c, c, k, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **The turning point of a mirage**: a ray runs along the layers exactly where the index equals
the constant `n sin θ`. -/
theorem IsRayOn.turningPoint_iff (h : IsRayOn n s r) {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ s)
    (hn : 0 < n (r t)) :
    ⟪e, deriv r t⟫ = 0 ↔ ‖horizontalMomentum e n r t‖ = n (r t) := by
  have hr := h.deriv_ne_zero t ht
  have pyth : ‖horizontalMomentum e n r t‖ ^ 2
      = n (r t) ^ 2 - ⟪e, rayMomentum n r t⟫ ^ 2 := by
    rw [horizontalMomentum, norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm, norm_rayMomentum hn.le hr]
    ring
  have hp : ⟪e, rayMomentum n r t⟫ = 0 ↔ ⟪e, deriv r t⟫ = 0 := by
    rw [rayMomentum, real_inner_smul_right, mul_eq_zero,
      or_iff_right (div_ne_zero hn.ne' (norm_ne_zero_iff.2 hr))]
  rw [← hp, ← sq_eq_sq₀ (norm_nonneg _) hn.le, pyth, sub_eq_self, pow_eq_zero_iff two_ne_zero]

/-! ### Spherical symmetry -/

/-- **Bouguer's invariant**: if `∇n` is radial, `|r|²|p|² - ⟨r, p⟩² = (n r sin φ)²` is
constant. -/
theorem IsRayOn.bouguer (h : IsRayOn n s r) (hs : IsPreconnected s)
    (hn : ∀ t ∈ s, ∃ c : ℝ, gradient n (r t) = c • r t) {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    ‖r t‖ ^ 2 * n (r t) ^ 2 - ⟪r t, rayMomentum n r t⟫ ^ 2
      = ‖r u‖ ^ 2 * n (r u) ^ 2 - ⟪r u, rayMomentum n r u⟫ ^ 2 := by
  have hd : ∀ t ∈ s, HasDerivAt
      (fun t => ‖r t‖ ^ 2 * n (r t) ^ 2 - ⟪r t, rayMomentum n r t⟫ ^ 2) 0 t := by
    intro t ht
    have hr := hasDerivAt_of_contDiffOn_two h.isOpen h.contDiffOn ht
    have hp : HasDerivAt (rayMomentum n r) (‖deriv r t‖ • gradient n (r t)) t := h.equation t ht
    have hnr := (h.differentiableAt t ht).hasFDerivAt.comp_hasDerivAt t hr
    have h0 := h.deriv_ne_zero t ht
    refine ((hr.norm_sq.mul (hnr.pow 2)).sub ((hr.inner ℝ hp).pow 2)).congr_deriv ?_
    obtain ⟨c, hc⟩ := hn t ht
    have hf : fderiv ℝ n (r t) (deriv r t) = c * ⟪r t, deriv r t⟫ := by
      rw [← inner_gradient, hc, real_inner_smul_left]
    have h0' := norm_ne_zero_iff.2 h0
    simp only [Function.comp_apply, Pi.pow_apply, hf, hc, rayMomentum, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have unit := mul_inv_cancel₀ h0'
    field_simp
    linear_combination (-(2 * ⟪r t, deriv r t⟫ * n (r t) * (‖r t‖ ^ 2 * c + n (r t)))) * unit
  exact h.isOpen.is_const_of_deriv_eq_zero hs
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv)
    ht hu

/-! ### A linear profile of `n²` -/

/-- The index with `n² = n₀² + a⟨e, x⟩`. -/
noncomputable def linearSqIndex (n₀ a : ℝ) (e x : E) : ℝ := √(n₀ ^ 2 + a * ⟪e, x⟫)

/-- **Parabolic rays**: for `n²` linear in the height, the parabola
`r₀ + t v + (a t²/4) e` with `|v| = n(r₀)` is a ray. -/
theorem isRayOn_parabola {n₀ a : ℝ} {e r₀ v : E} (he : ‖e‖ = 1)
    (hv : ‖v‖ ^ 2 = n₀ ^ 2 + a * ⟪e, r₀⟫) :
    IsRayOn (linearSqIndex n₀ a e)
      {t : ℝ | 0 < n₀ ^ 2 + a * ⟪e, r₀ + t • v + (a * t ^ 2 / 4) • e⟫}
      (fun t => r₀ + t • v + (a * t ^ 2 / 4) • e) := by
  set r : ℝ → E := fun t => r₀ + t • v + (a * t ^ 2 / 4) • e with hr
  set s := {t : ℝ | 0 < n₀ ^ 2 + a * ⟪e, r t⟫} with hsdef
  have hc : ContDiff ℝ 2 r := by
    rw [hr]
    fun_prop
  have hs : IsOpen s := by
    refine isOpen_lt continuous_const ?_
    have := hc.continuous
    fun_prop
  have hd : ∀ t, HasDerivAt r (v + (a * t / 2) • e) t := by
    intro t
    have h1 := ((hasDerivAt_id t).smul_const v).const_add r₀
    have h2 := ((((hasDerivAt_id t).pow 2).const_mul a).div_const 4).smul_const e
    refine (h1.add h2).congr_deriv ?_
    simp only [one_smul, Nat.cast_ofNat, id_eq, Nat.add_one_sub_one, pow_one, mul_one]
    congr 2
    ring
  have hd' : deriv r = fun t => v + (a * t / 2) • e := funext fun t => (hd t).deriv
  have grad : ∀ t ∈ s, HasGradientAt (linearSqIndex n₀ a e)
      ((a / (2 * linearSqIndex n₀ a e (r t))) • e) (r t) := by
    intro t ht
    have h1 : HasDerivAt (fun y => √(n₀ ^ 2 + a * y)) (a / (2 * √(n₀ ^ 2 + a * ⟪e, r t⟫)))
        ⟪e, r t⟫ := by
      simpa using (((hasDerivAt_id ⟪e, r t⟫).const_mul a).const_add (n₀ ^ 2)).sqrt ht.ne'
    exact hasGradientAt_comp_inner h1
  have sq : ∀ t ∈ s, ‖deriv r t‖ = linearSqIndex n₀ a e (r t) := by
    intro t ht
    rw [linearSqIndex, ← Real.sqrt_sq (norm_nonneg (deriv r t))]
    congr 1
    rw [hd']
    simp only [hr, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, he, hv,
      real_inner_comm e v]
    ring
  have hpos : ∀ t ∈ s, 0 < linearSqIndex n₀ a e (r t) := fun t ht => Real.sqrt_pos.2 ht
  rw [isRayOn_iff_of_norm_deriv_eq hs hc.contDiffOn
    (fun t ht => (grad t ht).differentiableAt) hpos sq]
  intro t ht
  have h2 : HasDerivAt (deriv r) ((a / 2) • e) t := by
    rw [hd']
    have := ((((hasDerivAt_id t).const_mul a).div_const 2).smul_const e).const_add v
    simpa using this
  refine h2.congr_deriv ?_
  rw [(grad t ht).gradient, smul_smul]
  congr 1
  field_simp [(hpos t ht).ne']

end PhysicsMath.Optics.Rays
