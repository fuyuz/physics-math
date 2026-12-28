module

public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The Laplacian of a radial function

For `f(x) = u(|x|)` on `Fin d → ℝ` with the Euclidean length `|x|`, away from the origin
`∂_i f = u'(r) x_i / r` and `Δ f = u''(r) + (d - 1) u'(r) / r`. Pure analysis; no physical
assumption is used.

## Main results
- `partialDeriv_comp_radius`, `laplacian_comp_radius`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {x : Fin d → ℝ} {u u' : ℝ → ℝ} {a : ℝ}

theorem hasFDerivAt_radius (hx : x ≠ 0) :
    HasFDerivAt (radius (d := d))
      ((radius x)⁻¹ • ∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
      x := by
  have h : HasFDerivAt (radiusSq (d := d))
      (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
    unfold radiusSq
    refine HasFDerivAt.fun_sum fun i _ => ?_
    refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      (x := x)).pow 2).congr_fderiv ?_
    simp
  refine (h.sqrt (radiusSq_pos hx).ne').congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ?_
  have hr : √(radiusSq x) ≠ 0 := (Real.sqrt_pos.2 (radiusSq_pos hx)).ne'
  rw [radius]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- `∂_i u(|x|) = u'(|x|) x_i / |x|` away from the origin. -/
theorem partialDeriv_comp_radius (hx : x ≠ 0) (hu : HasDerivAt u a (radius x)) (i : Fin d) :
    partialDeriv i (fun y => u (radius y)) x = a * (x i / radius x) := by
  have h : HasFDerivAt (fun y => u (radius y)) (a • ((radius x)⁻¹
      • ∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) x :=
    hu.comp_hasFDerivAt x (hasFDerivAt_radius hx)
  rw [partialDeriv, h.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The Laplacian of a radial function**: `Δ u(r) = u'' + (d - 1) u' / r` away from the
origin. -/
theorem laplacian_comp_radius (hx : x ≠ 0)
    (hu : ∀ᶠ r in 𝓝 (radius x), HasDerivAt u (u' r) r) (hu' : HasDerivAt u' a (radius x)) :
    laplacian (fun y => u (radius y)) x = a + (d - 1) * u' (radius x) / radius x := by
  have hr : 0 < radius x := radius_pos hx
  have hi : ∀ i : Fin d, partialDeriv i (partialDeriv i fun y => u (radius y)) x
      = a * (x i ^ 2 / radius x ^ 2)
        + u' (radius x) * ((radius x)⁻¹ - x i ^ 2 / radius x ^ 3) := by
    intro i
    have he : (partialDeriv i fun y => u (radius y))
        =ᶠ[𝓝 x] fun y => u' (radius y) * (y i * (radius y)⁻¹) := by
      filter_upwards [continuous_radius.continuousAt.eventually hu, isOpen_ne.mem_nhds hx]
        with y hy hy0
      rw [partialDeriv_comp_radius hy0 hy i, div_eq_mul_inv]
    have h1 : HasFDerivAt (fun y => u' (radius y)) (a • ((radius x)⁻¹
        • ∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) x :=
      hu'.comp_hasFDerivAt x (hasFDerivAt_radius hx)
    have h4 : HasFDerivAt (fun y : Fin d → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
    have h2 := h4.mul ((hasDerivAt_inv hr.ne').comp_hasFDerivAt x (hasFDerivAt_radius hx))
    have h3 : fderiv ℝ (fun y => u' (radius y) * (y i * (radius y)⁻¹)) x = _ := (h1.mul h2).fderiv
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv, h3]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  have hsum : ∑ i, x i ^ 2 = radius x ^ 2 := (radius_sq x).symm
  simp only [laplacian, hi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsum]
  have := hr.ne'
  field_simp

end PhysicsMath.Mathematics
