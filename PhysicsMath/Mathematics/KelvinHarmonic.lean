module

public import PhysicsMath.Mathematics.SolidHarmonicOrthogonality

/-!
# The harmonic function `P(x)/|x|^{2l+1}`

For a solid harmonic `P` of degree `l` in three variables, `P(x) |x|^{-(2l+1)}` is harmonic away
from the origin (the Kelvin transform). Also: a nonzero homogeneous polynomial does not vanish on
a whole sphere. Pure analysis; no physical assumption is used.

## Main results
- `exists_hasDerivAt_kelvin`: the sum of the second derivatives along the axes vanishes
- `exists_norm_eq_polyFun_ne_zero`
-/

@[expose] public section

open MvPolynomial
open scoped Topology

namespace PhysicsMath.Mathematics

variable {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} {x : ℝ³} {a : ℝ}

private theorem hasDerivAt_norm_line {y : ℝ³} (hy : y ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖y + t • unitVec i‖) (y i / ‖y‖) 0 := by
  have hc : HasDerivAt (fun t : ℝ => y + t • unitVec i) (unitVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec i)).const_add y
  have h0 : y + (0 : ℝ) • unitVec i = y := by simp
  have h := hc.norm_sq.sqrt (by rw [h0]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  rw [h0] at h
  have e : (fun t : ℝ => √(‖y + t • unitVec i‖ ^ 2)) = fun t => ‖y + t • unitVec i‖ :=
    funext fun t => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_deriv ?_
  have h1 : inner ℝ y (unitVec i) = y i := by
    simp [unitVec, EuclideanSpace.inner_single_right]
  rw [h1, mul_div_mul_left _ _ two_ne_zero]

private theorem hasDerivAt_coord_line (y : ℝ³) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (y + t • unitVec i) i) 1 0 := by
  have e : (fun t : ℝ => (y + t • unitVec i) i) = fun t => y i + t := by
    funext t
    simp [unitVec]
  rw [e]
  exact (hasDerivAt_id (0 : ℝ)).const_add (y i)

private theorem hasDerivAt_inv_pow_norm {y : ℝ³} (hy : y ≠ 0) (i : Fin 3) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (((‖y + t • unitVec i‖ ^ n)⁻¹ : ℝ) : ℂ))
      (-(n : ℂ) * y i * (((‖y‖ ^ (n + 2))⁻¹ : ℝ) : ℂ)) 0 := by
  have h0 : y + (0 : ℝ) • unitVec i = y := by simp
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h := ((hasDerivAt_norm_line hy i).pow n).inv
    (by simp only [Pi.pow_apply, h0]; exact pow_ne_zero n hr)
  refine h.ofReal_comp.congr_deriv ?_
  simp only [Pi.pow_apply, h0]
  have hr' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  push_cast
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **The Kelvin transform is harmonic**: along each axis through `x ≠ 0`, the function
`P(y)/|y|^{2l+1}` has a first derivative near `x` with a derivative at `x`, and these second
derivatives sum to zero. -/
theorem exists_hasDerivAt_kelvin (hp : IsSolidHarmonic l p) (hx : x ≠ 0) :
    ∃ (u' : Fin 3 → ℝ → ℂ) (u'' : Fin 3 → ℂ),
      (∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
        (fun s : ℝ => polyFun p (x + s • unitVec i)
          * (((‖x + s • unitVec i‖ ^ (2 * l + 1))⁻¹ : ℝ) : ℂ)) (u' i t) t) ∧
      (∀ i, HasDerivAt (u' i) (u'' i) 0) ∧ ∑ i, u'' i = 0 := by
  set n := 2 * l + 1 with hn
  -- the first derivative at a point
  set D : Fin 3 → ℝ³ → ℂ := fun i y =>
    polyFun (pderiv i p) y * (((‖y‖ ^ n)⁻¹ : ℝ) : ℂ)
      + polyFun p y * (-(n : ℂ) * y i * (((‖y‖ ^ (n + 2))⁻¹ : ℝ) : ℂ)) with hD
  have first : ∀ (i : Fin 3) (y : ℝ³), y ≠ 0 → HasDerivAt
      (fun s : ℝ => polyFun p (y + s • unitVec i) * (((‖y + s • unitVec i‖ ^ n)⁻¹ : ℝ) : ℂ))
      (D i y) 0 := by
    intro i y hy
    have h0 : y + (0 : ℝ) • unitVec i = y := by simp
    have h := (hasLineDerivAt_polyFun p y i).mul (hasDerivAt_inv_pow_norm hy i n)
    rw [h0] at h
    exact h
  have second : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => D i (x + t • unitVec i))
      (polyFun (pderiv i (pderiv i p)) x * (((‖x‖ ^ n)⁻¹ : ℝ) : ℂ)
        + 2 * (polyFun (pderiv i p) x * (-(n : ℂ) * x i * (((‖x‖ ^ (n + 2))⁻¹ : ℝ) : ℂ)))
        + polyFun p x * (-(n : ℂ) * (((‖x‖ ^ (n + 2))⁻¹ : ℝ) : ℂ)
          + (n : ℂ) * (n + 2) * (x i) ^ 2 * (((‖x‖ ^ (n + 4))⁻¹ : ℝ) : ℂ))) 0 := by
    intro i
    have h0 : x + (0 : ℝ) • unitVec i = x := by simp
    have h1 := (hasLineDerivAt_polyFun (pderiv i p) x i).mul (hasDerivAt_inv_pow_norm hx i n)
    have h2 := (hasLineDerivAt_polyFun p x i).mul
      (((hasDerivAt_coord_line x i).ofReal_comp.const_mul (-(n : ℂ))).mul
        (hasDerivAt_inv_pow_norm hx i (n + 2)))
    have h := h1.add h2
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, h0]
    push_cast
    ring
  refine ⟨fun i t => D i (x + t • unitVec i), _, fun i => ?_, second, ?_⟩
  · have hcont : Continuous fun t : ℝ => x + t • unitVec i := by fun_prop
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • unitVec i ≠ 0 :=
      hcont.continuousAt.eventually_ne (by simpa using hx)
    filter_upwards [hne] with t ht
    have h := first i _ ht
    have e : (fun s : ℝ => polyFun p (x + t • unitVec i + s • unitVec i)
          * (((‖x + t • unitVec i + s • unitVec i‖ ^ n)⁻¹ : ℝ) : ℂ))
        = fun s => (fun r => polyFun p (x + r • unitVec i)
          * (((‖x + r • unitVec i‖ ^ n)⁻¹ : ℝ) : ℂ)) (t + s) := by
      funext s
      simp only [add_smul, add_assoc]
    rw [e] at h
    have h' := HasDerivAt.comp_sub_const t t (by rwa [sub_self] :
      HasDerivAt (fun s => (fun r => polyFun p (x + r • unitVec i)
        * (((‖x + r • unitVec i‖ ^ n)⁻¹ : ℝ) : ℂ)) (t + s)) (D i (x + t • unitVec i)) (t - t))
    simpa only [add_sub_cancel] using h'
  · have hr : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have hlap : ∑ i, polyFun (pderiv i (pderiv i p)) x = 0 := by
      have h := congrArg (eval fun j => (x j : ℂ)) hp.laplacian_eq_zero
      simpa [polyFun, map_sum] using h
    have heuler := sum_coord_mul_polyFun_pderiv hp.isHomogeneous x
    have hsq : ∑ i, (x i : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
      exact_mod_cast sum_coord_sq x
    have hnl : (n : ℂ) = 2 * l + 1 := by
      rw [hn]
      push_cast
      ring
    have e4 : (((‖x‖ ^ (n + 4))⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2
        = (((‖x‖ ^ (n + 2))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [pow_add _ n 4, pow_add _ n 2]
      field_simp
    simp only [Fin.sum_univ_three] at hlap heuler hsq ⊢
    linear_combination (((‖x‖ ^ n)⁻¹ : ℝ) : ℂ) * hlap
      - 2 * (n : ℂ) * (((‖x‖ ^ (n + 2))⁻¹ : ℝ) : ℂ) * heuler
      + polyFun p x * (n : ℂ) * (n + 2) * (((‖x‖ ^ (n + 4))⁻¹ : ℝ) : ℂ) * hsq
      + polyFun p x * (n : ℂ) * (n + 2) * e4
      + polyFun p x * (n : ℂ) * (((‖x‖ ^ (n + 2))⁻¹ : ℝ) : ℂ) * hnl

/-- A nonzero homogeneous polynomial does not vanish on the whole sphere of radius `a > 0`. -/
theorem exists_norm_eq_polyFun_ne_zero (hp : p.IsHomogeneous l) (h0 : p ≠ 0) (hl : l ≠ 0)
    (ha : 0 < a) : ∃ x : ℝ³, ‖x‖ = a ∧ polyFun p x ≠ 0 := by
  by_contra h
  have h' : ∀ x : ℝ³, ‖x‖ = a → polyFun p x = 0 := fun x hx =>
    not_not.mp fun hne => h ⟨x, hx, hne⟩
  refine h0 (funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun z hz => ?_)
  have hz' : ∀ i, ∃ r : ℝ, (r : ℂ) = z i := fun i => hz i (Set.mem_univ i)
  choose r hr using hz'
  set y : ℝ³ := WithLp.toLp 2 r with hy
  have e : eval z p = polyFun p y := by
    rw [polyFun]
    congr 2
    funext i
    exact (hr i).symm
  rw [e, map_zero]
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [hy0, ← zero_smul ℝ (0 : ℝ³), polyFun_smul hp, Complex.ofReal_zero, zero_pow hl, zero_mul]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have e' : y = (‖y‖ / a) • ((a / ‖y‖) • y) := by
      rw [smul_smul, div_mul_div_cancel₀ ha.ne', div_self hn, one_smul]
    rw [e', polyFun_smul hp, h' ((a / ‖y‖) • y), mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]

end PhysicsMath.Mathematics
