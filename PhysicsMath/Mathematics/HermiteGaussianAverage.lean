module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# Gaussian averages of Hermite polynomials

For `ρ² + σ² = 1` and a standard Gaussian variable `z`,
`E[He_n (ρ x + σ z)] = ρ^n He_n(x)`: the Hermite polynomials are the eigenfunctions of the
Ornstein–Uhlenbeck semigroup (Mehler). Pure mathematics; no physical assumption is used.

## Main results
- `integrable_eval_gaussianReal`: polynomials are integrable against the normal distribution
- `integral_hermite_mul_add`: the identity above
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial

namespace PhysicsMath.Mathematics

/-- A polynomial is integrable against the standard normal distribution. -/
theorem integrable_eval_gaussianReal (p : ℝ[X]) :
    Integrable (fun z => p.eval z) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    refine Integrable.const_mul ?_ a
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
    refine h.mono' (by fun_prop) (.of_forall fun z => ?_)
    simp

/-- A polynomial in an affine function of the Gaussian variable is integrable. -/
theorem integrable_eval_affine_gaussianReal (p : ℝ[X]) (a b : ℝ) :
    Integrable (fun z => p.eval (a + b * z)) (gaussianReal 0 1) := by
  refine (integrable_eval_gaussianReal (p.comp (C a + C b * X))).congr (.of_forall fun z => ?_)
  simp [eval_comp]

/-- `E[He_n (ρ x + σ z)] = ρ^n He_n(x)` for a standard Gaussian `z` and `ρ² + σ² = 1`. -/
theorem integral_hermite_mul_add {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (n : ℕ) (x : ℝ) :
    ∫ z, ((hermite n).map (Int.castRingHom ℝ)).eval (ρ * x + σ * z) ∂gaussianReal 0 1
      = ρ ^ n * ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  set H : ℕ → ℝ[X] := fun n => (hermite n).map (Int.castRingHom ℝ) with hH
  have hd : ∀ n, derivative (H (n + 1)) = C ((n : ℝ) + 1) * H n := fun n => by
    simp only [hH]
    rw [derivative_map, derivative_hermite]
    simp
  have hrec : ∀ n y, (H (n + 2)).eval y
      = y * (H (n + 1)).eval y - ((n : ℝ) + 1) * (H n).eval y := fun n y => by
    have h1 : H (n + 2) = X * H (n + 1) - derivative (H (n + 1)) := by
      simp [hH, derivative_map]
    rw [h1, hd, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
  have hint : ∀ p : ℝ[X], Integrable (fun z => p.eval (ρ * x + σ * z)) (gaussianReal 0 1) :=
    fun p => integrable_eval_affine_gaussianReal p _ _
  have key : ∀ n, ∫ z, (H n).eval (ρ * x + σ * z) ∂gaussianReal 0 1
      = ρ ^ n * (H n).eval x := fun n => by
    induction n using Nat.twoStepInduction with
    | zero => simp [hH]
    | one =>
      have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
        simpa using integrable_eval_gaussianReal X
      simp only [hH, hermite_one, Polynomial.map_X, eval_X]
      rw [integral_add (integrable_const _) (hz.const_mul σ)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [integral_const_mul, integral_id_gaussianReal]
      simp
    | more n ih0 ih1 =>
      -- integration by parts for the term with `z`
      have hz : Integrable (fun z => z * (H (n + 1)).eval (ρ * x + σ * z)) (gaussianReal 0 1) := by
        have := integrable_eval_gaussianReal (X * (H (n + 1)).comp (C (ρ * x) + C σ * X))
        refine this.congr (.of_forall fun z => ?_)
        simp [eval_comp]
      have hibp : ∫ z, z * (H (n + 1)).eval (ρ * x + σ * z) ∂gaussianReal 0 1
          = σ * ((n : ℝ) + 1) * ∫ z, (H n).eval (ρ * x + σ * z) ∂gaussianReal 0 1 := by
        have hder : ∀ z, HasDerivAt (fun z => (H (n + 1)).eval (ρ * x + σ * z))
            (σ * ((n : ℝ) + 1) * (H n).eval (ρ * x + σ * z)) z := fun z => by
          have h1 := (((hasDerivAt_id z).const_mul σ).const_add (ρ * x))
          have h2 := ((H (n + 1)).hasDerivAt (ρ * x + σ * z)).comp z h1
          refine h2.congr_deriv ?_
          rw [hd, eval_mul, eval_C]
          ring
        rw [integral_mul_gaussianReal_of_hasDerivAt hder (hint _) hz ((hint _).const_mul _),
          integral_const_mul]
      have h1 : ∫ z, (H (n + 2)).eval (ρ * x + σ * z) ∂gaussianReal 0 1
          = ρ * x * ∫ z, (H (n + 1)).eval (ρ * x + σ * z) ∂gaussianReal 0 1
            + σ * (∫ z, z * (H (n + 1)).eval (ρ * x + σ * z) ∂gaussianReal 0 1)
            - ((n : ℝ) + 1) * ∫ z, (H n).eval (ρ * x + σ * z) ∂gaussianReal 0 1 := by
        have e : (fun z => (H (n + 2)).eval (ρ * x + σ * z))
            = fun z => ρ * x * (H (n + 1)).eval (ρ * x + σ * z)
              + σ * (z * (H (n + 1)).eval (ρ * x + σ * z))
              - ((n : ℝ) + 1) * (H n).eval (ρ * x + σ * z) := by
          funext z
          rw [hrec]
          ring
        have i1 := (hint (H (n + 1))).const_mul (ρ * x)
        have i2 := hz.const_mul σ
        have i3 := (hint (H n)).const_mul ((n : ℝ) + 1)
        rw [e, integral_sub (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul,
          integral_const_mul, integral_const_mul]
      rw [h1, hibp, ih0, ih1, hrec]
      have hσ : σ ^ 2 = 1 - ρ ^ 2 := by linarith
      linear_combination (((n : ℝ) + 1) * ρ ^ n * (H n).eval x) * hσ
  simpa only [hH] using key n

end PhysicsMath.Mathematics
