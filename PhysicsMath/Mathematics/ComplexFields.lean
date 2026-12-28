module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# Complex valued fields

Facts about complex valued functions on `Fin d → ℝ` that the theory of superconductivity uses:
conjugation, integration by parts, expansions of `‖·‖²`, an inequality for the triple product, and
two derivatives. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_conj`, `integral_partialDeriv_mul_complex`
- `abs_sum_im_le`: `2 |∑ n_k Im(v̄ v)_k| ≤ ∑ ‖v_i‖²` for a unit vector `n`
- `partialDeriv_comp_first`, `hasDerivAt_tanh_mul`
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.Mathematics

variable {d : ℕ} {φ χ : (Fin d → ℝ) → ℂ}

/-- The real inner product `Re(z̄ w)` of two complex numbers. -/
def reInner (z w : ℂ) : ℝ :=
  (conj z * w).re

theorem reInner_eq (z w : ℂ) : reInner z w = z.re * w.re + z.im * w.im := by
  simp [reInner, Complex.mul_re]

theorem reInner_comm (z w : ℂ) : reInner z w = reInner w z := by
  rw [reInner_eq, reInner_eq]
  ring

theorem sq_norm_add_smul_add_smul (p r s : ℂ) (ε : ℝ) :
    ‖p + ε • r + ε ^ 2 • s‖ ^ 2 = ‖p‖ ^ 2 + ε * (2 * reInner p r)
      + ε ^ 2 * (‖r‖ ^ 2 + 2 * reInner p s) + ε ^ 3 * (2 * reInner r s) + ε ^ 4 * ‖s‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, reInner_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem sq_norm_add_smul (p r : ℂ) (ε : ℝ) :
    ‖p + ε • r‖ ^ 2 = ‖p‖ ^ 2 + ε * (2 * reInner p r) + ε ^ 2 * ‖r‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, reInner_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem partialDeriv_conj {x : (Fin d → ℝ)} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    partialDeriv i (fun y => conj (φ y)) x = conj (partialDeriv i φ x) := by
  have h : HasFDerivAt (fun y => conj (φ y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hφ.hasFDerivAt
  simp [partialDeriv, h.fderiv]

/-- Integration by parts for complex functions, the first one with compact support. -/
theorem integral_partialDeriv_mul_complex (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hχ : ContDiff ℝ 1 χ) (i : Fin d) :
    ∫ x, φ x * partialDeriv i χ x = -∫ x, partialDeriv i φ x * χ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := Pi.single i 1)
    (f := φ) (g := χ)
    (((continuous_partialDeriv hφ).mul hχ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hφs).mul_right)
    ((hφ.continuous.mul (continuous_partialDeriv hχ)).integrable_of_hasCompactSupport
      hφs.mul_right)
    ((hφ.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hφs.mul_right)
    (fun x _ => hφ.differentiable one_ne_zero x) (fun x _ => hχ.differentiable one_ne_zero x)

theorem hasCompactSupport_conj (hφ : HasCompactSupport φ) :
    HasCompactSupport fun x => conj (φ x) :=
  hφ.comp_left (g := fun z => conj z) (map_zero _)

/-- Powers of the modulus of a continuous function with compact support are integrable. -/
theorem integrable_norm_pow {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : Continuous f)
    (hs : HasCompactSupport f) {n : ℕ} (hn : n ≠ 0) : Integrable fun x => ‖f x‖ ^ n :=
  Continuous.integrable_of_hasCompactSupport (f := fun x => ‖f x‖ ^ n) (by fun_prop)
    (hs.comp_left (g := fun z : ℂ => ‖z‖ ^ n) (by rw [norm_zero, zero_pow hn]))

/-- `2 |n·(a × b)| ≤ |a|² + |b|²` for a unit vector `n`, in the form used for `v = a + ib`. -/
theorem abs_sum_im_le (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (v : Fin 3 → ℂ) :
    2 * |n 0 * (conj (v 1) * v 2).im + n 1 * (conj (v 2) * v 0).im
        + n 2 * (conj (v 0) * v 1).im| ≤ ∑ i, ‖v i‖ ^ 2 := by
  simp only [Fin.sum_univ_three] at hn ⊢
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, neg_mul]
  set a0 := (v 0).re
  set a1 := (v 1).re
  set a2 := (v 2).re
  set b0 := (v 0).im
  set b1 := (v 1).im
  set b2 := (v 2).im
  set c0 := a1 * b2 + -(b1 * a2) with hc0
  set c1 := a2 * b0 + -(b2 * a0) with hc1
  set c2 := a0 * b1 + -(b0 * a1) with hc2
  have hcs : (n 0 * c0 + n 1 * c1 + n 2 * c2) ^ 2 ≤ c0 ^ 2 + c1 ^ 2 + c2 ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => n i) (![c0, c1, c2])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    rwa [hn, one_mul] at h
  have hlag : c0 ^ 2 + c1 ^ 2 + c2 ^ 2
      ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
    have h : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2)
        = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 := by
      simp only [hc0, hc1, hc2]
      ring
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  set P := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 with hP
  set Q := b0 ^ 2 + b1 ^ 2 + b2 ^ 2 with hQ
  have hsum : a0 * a0 + b0 * b0 + (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) = P + Q := by
    simp only [hP, hQ]
    ring
  have hPQ : 0 ≤ P + Q := by positivity
  have h4 : (2 * (n 0 * c0 + n 1 * c1 + n 2 * c2)) ^ 2 ≤ (P + Q) ^ 2 := by
    nlinarith [sq_nonneg (P - Q)]
  rw [hsum, ← abs_two, ← abs_mul]
  exact abs_le_of_sq_le_sq h4 hPQ

theorem hasDerivAt_tanh_mul (a k t : ℝ) :
    HasDerivAt (fun s => a * Real.tanh (s * k))
      (a * k * (1 - Real.tanh (t * k) ^ 2)) t := by
  have hc : Real.cosh (t * k) ≠ 0 := (Real.cosh_pos _).ne'
  have hu : HasDerivAt (fun s : ℝ => s * k) k t := by
    simpa using (hasDerivAt_id t).mul_const k
  have h := (hu.sinh.div hu.cosh hc).const_mul a
  have he : (fun s => a * Real.tanh (s * k))
      = fun s => a * ((fun s => Real.sinh (s * k)) / fun s => Real.cosh (s * k)) s := by
    funext s
    rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [he]
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The derivative of a function of the first coordinate only. -/
theorem partialDeriv_comp_first {f : ℝ → ℂ} {x : Fin 3 → ℝ} {f' : ℂ} (hf : HasDerivAt f f' (x 0))
    (i : Fin 3) : partialDeriv i (fun y : Fin 3 → ℝ => f (y 0)) x = if i = 0 then f' else 0 := by
  have h := hf.hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have he : (fun y : Fin 3 → ℝ => f (y 0))
      = f ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 := by
    funext y
    rw [Function.comp_apply, ContinuousLinearMap.proj_apply]
  rw [partialDeriv, he, h.fderiv]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi, hi.symm]

end PhysicsMath.Mathematics
