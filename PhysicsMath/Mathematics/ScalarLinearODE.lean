module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear differential equations for one unknown with constant coefficients

Pure analysis; no physical assumption is used.

## Main results
- `eq_cexp_mul_of_hasDerivAt`: `u' = z u` for a complex `u`
- `eq_of_hasDerivWithinAt_affine`: `p' = β - γ p` for a real `p` at times `t ≥ 0`
- `tendsto_of_hasDerivWithinAt_affine`: `p → a/k` if `p' = a - k p` with `k > 0`
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The solution of `u' = z u` is `u t = e^{tz} u 0`. -/
theorem eq_cexp_mul_of_hasDerivAt {u : ℝ → ℂ} {z : ℂ} (hu : ∀ t, HasDerivAt u (z * u t) t)
    (t : ℝ) : u t = Complex.exp (t * z) * u 0 := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)) * u s) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)))
        (Complex.exp (-(s * z)) * -z) s := by
      have h := ((hasDerivAt_id (s : ℂ)).mul_const z).neg.cexp.comp_ofReal
      simpa using h
    exact (h1.mul (hu s)).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  rw [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The solution of `p' = β - γ p` with `β = γ q` is `q + (p 0 - q) e^{-γt}`. -/
theorem eq_of_hasDerivWithinAt_affine {p : ℝ → ℝ} {β γ q : ℝ} (hq : β = γ * q)
    (hp : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (β - γ * p t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    p t = q + (p 0 - q) * Real.exp (-(γ * t)) := by
  set g : ℝ → ℝ := fun s => (p s - q) * Real.exp (γ * s) with hg
  have hgd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs => by
    have he : HasDerivWithinAt (fun s => Real.exp (γ * s)) (Real.exp (γ * s) * γ) (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul γ).exp.hasDerivWithinAt
    refine (((hp s hs).sub_const q).mul he).congr_deriv ?_
    rw [hq]
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := g)
    (fun s hs => ((hgd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hgd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at h
  rw [← h, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one,
    add_sub_cancel]

/-- A solution of `y' = a - k y` with `k > 0` tends to `a/k`. -/
theorem tendsto_of_hasDerivWithinAt_affine {p : ℝ → ℝ} {a k : ℝ} (hk : 0 < k)
    (hp : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (a - k * p t) (Ici 0) t) :
    Tendsto p atTop (𝓝 (a / k)) := by
  have h : Tendsto (fun t => a / k + (p 0 - a / k) * exp (-(k * t))) atTop
      (𝓝 (a / k + (p 0 - a / k) * 0)) :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).const_mul
      _).const_add _
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_of_hasDerivWithinAt_affine (mul_div_cancel₀ a hk.ne').symm hp ht).symm

end PhysicsMath.Mathematics
