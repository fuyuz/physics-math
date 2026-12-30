module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SineBasis

/-!
# Products of sines and cosines in a rectangle

Functions `u(x) v(y)` in the plane, their partial derivatives, and the integrals of `sin²` and
`cos²` over a whole number of half waves. No physical assumption is used.

## Main definitions
- `separated u v`: `(x, y) ↦ u(x) v(y)`
- `sinWave q`, `cosWave q`: `s ↦ sin qs`, `s ↦ cos qs`, with complex values

## Main results
- `partialDeriv_zero_separated`, `partialDeriv_one_separated`
- `integral_sin_sq_eq_ite`, `integral_cos_sq_eq_ite`
-/

@[expose] public section

open scoped Real

namespace PhysicsMath.Mathematics

/-- The product `u(x) v(y)`. -/
def separated (u v : ℝ → ℂ) (p : Fin 2 → ℝ) : ℂ :=
  u (p 0) * v (p 1)

/-- `sin qs` with complex values. -/
noncomputable def sinWave (q : ℝ) (s : ℝ) : ℂ :=
  Real.sin (q * s)

/-- `cos qs` with complex values. -/
noncomputable def cosWave (q : ℝ) (s : ℝ) : ℂ :=
  Real.cos (q * s)

theorem contDiff_sinWave (q : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sinWave q) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem contDiff_cosWave (q : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (cosWave q) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem hasDerivAt_sinWave (q s : ℝ) : HasDerivAt (sinWave q) (q * cosWave q s) s := by
  have h := ((Real.hasDerivAt_sin (q * s)).comp s ((hasDerivAt_id' s).const_mul q)).ofReal_comp
  refine h.congr_deriv ?_
  simp only [cosWave]
  push_cast
  ring

theorem hasDerivAt_cosWave (q s : ℝ) : HasDerivAt (cosWave q) (-q * sinWave q s) s := by
  have h := ((Real.hasDerivAt_cos (q * s)).comp s ((hasDerivAt_id' s).const_mul q)).ofReal_comp
  refine h.congr_deriv ?_
  simp only [sinWave]
  push_cast
  ring

theorem deriv_sinWave (q : ℝ) : deriv (sinWave q) = fun s => q * cosWave q s :=
  funext fun s => (hasDerivAt_sinWave q s).deriv

theorem deriv_cosWave (q : ℝ) : deriv (cosWave q) = fun s => -q * sinWave q s :=
  funext fun s => (hasDerivAt_cosWave q s).deriv

theorem contDiff_separated {u v : ℝ → ℂ} {n : WithTop ℕ∞} (hu : ContDiff ℝ n u)
    (hv : ContDiff ℝ n v) : ContDiff ℝ n (separated u v) :=
  (hu.comp (contDiff_pi.1 contDiff_id (0 : Fin 2))).mul
    (hv.comp (contDiff_pi.1 contDiff_id (1 : Fin 2)))

private theorem partialDeriv_comp_apply {u : ℝ → ℂ} {p : Fin 2 → ℝ} {j : Fin 2}
    (hu : DifferentiableAt ℝ u (p j)) (i : Fin 2) :
    partialDeriv i (fun q => u (q j)) p = if i = j then deriv u (p j) else 0 := by
  have h := hu.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) j p)
  rw [partialDeriv, show (fun q : Fin 2 → ℝ => u (q j)) = u ∘ fun q => q j from rfl, h.fderiv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem partialDeriv_zero_separated {u v : ℝ → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    partialDeriv 0 (separated u v) = separated (deriv u) v := by
  funext p
  have h1 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ => u (q 0)) p :=
    (hu _).comp p (differentiableAt_apply 0 p)
  have h2 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ => v (q 1)) p :=
    (hv _).comp p (differentiableAt_apply 1 p)
  unfold separated
  rw [partialDeriv_mul h1 h2, partialDeriv_comp_apply (hu _), partialDeriv_comp_apply (hv _)]
  simp

theorem partialDeriv_one_separated {u v : ℝ → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    partialDeriv 1 (separated u v) = separated u (deriv v) := by
  funext p
  have h1 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ => u (q 0)) p :=
    (hu _).comp p (differentiableAt_apply 0 p)
  have h2 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ => v (q 1)) p :=
    (hv _).comp p (differentiableAt_apply 1 p)
  unfold separated
  rw [partialDeriv_mul h1 h2, partialDeriv_comp_apply (hu _), partialDeriv_comp_apply (hv _)]
  simp

/-- `∫_0^a sin²(mπx/a) dx = a/2` for `m ≠ 0`. -/
theorem integral_sin_sq_halfWaves {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..a, Real.sin (m * π / a * x) ^ 2 = a / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h := integral_sin_mul_sin ha n n
  rw [ite_eq_left rfl] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : ((n.succ : ℕ) : ℝ) * π / a * x = ((n : ℝ) + 1) * π * x / a := by
    push_cast
    ring
  simp only [e, sq]

/-- `∫_0^a sin²(mπx/a) dx`, which vanishes for `m = 0`. -/
theorem integral_sin_sq_eq_ite {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ x in (0 : ℝ)..a, Real.sin (m * π / a * x) ^ 2 = if m = 0 then 0 else a / 2 := by
  split_ifs with hm
  · simp [hm]
  · exact integral_sin_sq_halfWaves ha hm

theorem integral_cos_sq_eq_ite {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ x in (0 : ℝ)..a, Real.cos (m * π / a * x) ^ 2 = if m = 0 then a else a / 2 := by
  have h : ∫ x in (0 : ℝ)..a, Real.cos (m * π / a * x) ^ 2
      = a - ∫ x in (0 : ℝ)..a, Real.sin (m * π / a * x) ^ 2 := by
    simp only [Real.cos_sq']
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [h, integral_sin_sq_eq_ite ha]
  split_ifs <;> ring

end PhysicsMath.Mathematics
