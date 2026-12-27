module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import PhysicsMath.Mathematics.GaussianSchwartz
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Basic

/-!
# Stationary states of the harmonic oscillator

The ground state `φ₀ = (√π ℓ)^{-1/2} e^{-x²/(2ℓ²)}` is annihilated by `a`, and
`φₙ₊₁ = a† φₙ/√(n+1)`. Then `a†a φₙ = n φₙ`, so `φₙ` has the energy `ħω (n + 1/2)`, and
`φₙ(x) = Heₙ(√2 x/ℓ) φ₀(x)/√n!` with the Hermite polynomials `Heₙ` of Mathlib (the
probabilists' convention).

## Physical input
The oscillator of `HarmonicOscillator/Basic.lean`.

## Main definitions
- `eigenfunction o n`, `energy o n`

## Main results
- `loweringOp_eigenfunction_zero`, `loweringOp_eigenfunction_succ`, `raisingOp_eigenfunction`
- `hamiltonianOp_eigenfunction`: `H φₙ = ħω (n + 1/2) φₙ`
- `orthonormal_eigenfunction`
- `eigenfunction_apply`: the Hermite functions

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.3
-/

@[expose] public section

open MeasureTheory SchwartzMap Polynomial
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open Mathematics

variable (o : Oscillator)

/-- The exponent `1/(2ℓ²)` of the ground state is positive. -/
theorem gaussianExponent_pos : 0 < 1 / (2 * o.length ^ 2) := by
  have := o.length_pos
  positivity

/-- The ground state `(√π ℓ)^{-1/2} e^{-x²/(2ℓ²)}`. -/
noncomputable def groundState : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (Real.sqrt Real.pi * o.length) : ℂ))⁻¹ • polyGaussian (gaussianExponent_pos o) 1

/-- The `n`-th stationary state, obtained from the ground state with the raising operator. -/
noncomputable def eigenfunction : ℕ → 𝓢(ℝ, ℂ)
  | 0 => groundState o
  | n + 1 => ((Real.sqrt (n + 1) : ℂ))⁻¹ • raisingOp o (eigenfunction n)

/-- The energy `ħω (n + 1/2)` of the `n`-th stationary state. -/
noncomputable def energy (n : ℕ) : ℝ := o.hbar * o.freq * (n + 1 / 2)

/-- The values of the ground state: a Gaussian. -/
theorem groundState_apply (x : ℝ) :
    groundState o x = ((Real.sqrt (Real.sqrt Real.pi * o.length) : ℂ))⁻¹
      * Complex.exp (-(x ^ 2 / (2 * o.length ^ 2) : ℝ)) := by
  rw [groundState, smul_apply, polyGaussian_apply, eval_one, one_mul, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The derivative of `P(x) e^{-x²/(2ℓ²)}`. -/
theorem derivOp_polyGaussian {c : ℝ} (hc : 0 < c) (P : ℂ[X]) :
    derivOp (polyGaussian hc P) = polyGaussian hc (gaussianDerivPoly c P) := by
  ext x
  exact (hasDerivAt_polyGaussianFun c P x).deriv

/-- `x` multiplies the polynomial factor by `X`. -/
theorem positionOp_polyGaussian {c : ℝ} (hc : 0 < c) (P : ℂ[X]) :
    positionOp (polyGaussian hc P) = polyGaussian hc (X * P) := by
  ext x
  rw [positionOp_apply, polyGaussian_apply, polyGaussian_apply, eval_mul, eval_X, mul_assoc]

private theorem length_ne_zero' : ((o.length : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr o.length_pos.ne'

private theorem two_mul_exponent :
    (2 * ((1 / (2 * o.length ^ 2) : ℝ) : ℂ)) = ((o.length : ℂ) ^ 2)⁻¹ := by
  have := length_ne_zero' o
  push_cast
  field_simp

/-- **The ground state is annihilated by the lowering operator.** -/
theorem loweringOp_groundState : loweringOp o (groundState o) = 0 := by
  have hl := length_ne_zero' o
  have key : ((o.length : ℂ))⁻¹ • positionOp (polyGaussian (gaussianExponent_pos o) 1)
      + (o.length : ℂ) • derivOp (polyGaussian (gaussianExponent_pos o) 1) = 0 := by
    rw [positionOp_polyGaussian, derivOp_polyGaussian, ← map_smul, ← map_smul, ← map_add,
      ← map_zero (polyGaussian (gaussianExponent_pos o))]
    congr 1
    rw [gaussianDerivPoly, derivative_one, two_mul_exponent, zero_sub, mul_one, mul_one,
      smul_neg, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul,
      show (o.length : ℂ) * ((o.length : ℂ) ^ 2)⁻¹ = (o.length : ℂ)⁻¹ by field_simp,
      add_neg_cancel]
  rw [groundState, loweringOp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, map_smul, smul_comm (o.length : ℂ)⁻¹,
    smul_comm (o.length : ℂ), ← smul_add, key, smul_zero, smul_zero]

/-- The lowering operator annihilates `φ₀`. -/
theorem loweringOp_eigenfunction_zero : loweringOp o (eigenfunction o 0) = 0 :=
  loweringOp_groundState o

private theorem sqrt_succ_ne_zero (n : ℕ) : ((Real.sqrt (n + 1) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

private theorem sqrt_succ_sq (n : ℕ) : ((Real.sqrt (n + 1) : ℂ)) ^ 2 = n + 1 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

/-- `a† φₙ = √(n+1) φₙ₊₁`. -/
theorem raisingOp_eigenfunction (n : ℕ) :
    raisingOp o (eigenfunction o n) = (Real.sqrt (n + 1) : ℂ) • eigenfunction o (n + 1) := by
  rw [eigenfunction, smul_inv_smul₀ (sqrt_succ_ne_zero n)]

/-- `a φₙ₊₁ = √(n+1) φₙ`. -/
theorem loweringOp_eigenfunction_succ (n : ℕ) :
    loweringOp o (eigenfunction o (n + 1)) = (Real.sqrt (n + 1) : ℂ) • eigenfunction o n := by
  have step : ∀ (n : ℕ) (k : ℂ), raisingOp o (loweringOp o (eigenfunction o n))
      = k • eigenfunction o n → k = n → loweringOp o (eigenfunction o (n + 1))
        = (Real.sqrt (n + 1) : ℂ) • eigenfunction o n := by
    intro n k h hk
    have hc := lowering_raising o (eigenfunction o n)
    rw [sub_eq_iff_eq_add, h] at hc
    rw [eigenfunction, map_smul, hc, hk]
    have hs := sqrt_succ_ne_zero n
    have hs2 := sqrt_succ_sq n
    match_scalars
    field_simp
    linear_combination -hs2
  induction n with
  | zero =>
    refine step 0 0 ?_ (by simp)
    rw [loweringOp_eigenfunction_zero, map_zero, zero_smul]
  | succ n ih =>
    refine step (n + 1) (n + 1) ?_ (by push_cast; rfl)
    rw [ih, map_smul, raisingOp_eigenfunction, smul_smul, ← sq, sqrt_succ_sq]

/-- **The number operator** `a†a` has the eigenvalue `n` on `φₙ`. -/
theorem raisingOp_loweringOp_eigenfunction (n : ℕ) :
    raisingOp o (loweringOp o (eigenfunction o n)) = (n : ℂ) • eigenfunction o n := by
  cases n with
  | zero => rw [loweringOp_eigenfunction_zero, map_zero, Nat.cast_zero, zero_smul]
  | succ n =>
    rw [loweringOp_eigenfunction_succ, map_smul, raisingOp_eigenfunction, smul_smul, ← sq,
      sqrt_succ_sq, Nat.cast_succ]

/-- **Stationary states**: `H φₙ = ħω (n + 1/2) φₙ`. -/
theorem hamiltonianOp_eigenfunction (n : ℕ) :
    hamiltonianOp o (eigenfunction o n) = (energy o n : ℂ) • eigenfunction o n := by
  rw [hamiltonianOp_eq, raisingOp_loweringOp_eigenfunction, ← add_smul, smul_smul, energy]
  congr 1
  push_cast
  ring

/-- The ground state is normalized. -/
theorem norm_toL2_groundState : ‖toL2 (groundState o)‖ = 1 := by
  have hl := o.length_pos
  have hpos : 0 < Real.sqrt Real.pi * o.length :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hl
  have h : ⟪toL2 (groundState o), toL2 (groundState o)⟫_ℂ = 1 := by
    have hpt : ∀ x : ℝ, conj (groundState o x) * groundState o x
        = (((Real.sqrt Real.pi * o.length)⁻¹
            * Real.exp (-(1 / o.length ^ 2) * x ^ 2) : ℝ) : ℂ) := by
      intro x
      have hsq : Real.sqrt (Real.sqrt Real.pi * o.length) ^ 2
          = Real.sqrt Real.pi * o.length := Real.sq_sqrt hpos.le
      have he : Real.exp (-(x ^ 2 / (2 * o.length ^ 2)))
          * Real.exp (-(x ^ 2 / (2 * o.length ^ 2)))
          = Real.exp (-(1 / o.length ^ 2) * x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [groundState_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← he]
      conv_rhs => rw [← hsq]
      rw [← inv_pow]
      ring
    have hint : ∫ x : ℝ, Real.exp (-(1 / o.length ^ 2) * x ^ 2)
        = Real.sqrt Real.pi * o.length := by
      rw [integral_gaussian, div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hl.le]
    rw [inner_toL2]
    simp only [hpt]
    rw [integral_complex_ofReal, integral_const_mul, hint, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one]
  rw [@norm_eq_sqrt_re_inner ℂ, h, RCLike.one_re, Real.sqrt_one]

/-- The stationary states are normalized. -/
theorem norm_toL2_eigenfunction (n : ℕ) : ‖toL2 (eigenfunction o n)‖ = 1 := by
  induction n with
  | zero => exact norm_toL2_groundState o
  | succ n ih =>
    have h : ⟪toL2 (raisingOp o (eigenfunction o n)), toL2 (raisingOp o (eigenfunction o n))⟫_ℂ
        = (n + 1 : ℂ) := by
      have hc := lowering_raising o (eigenfunction o n)
      rw [sub_eq_iff_eq_add, raisingOp_loweringOp_eigenfunction] at hc
      rw [inner_raisingOp, hc, map_add, map_smul, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, ih]
      simp [add_comm]
    have hn : ‖toL2 (raisingOp o (eigenfunction o n))‖ = Real.sqrt (n + 1) := by
      rw [@norm_eq_sqrt_re_inner ℂ, h]
      norm_cast
    rw [eigenfunction, map_smul, norm_smul, hn, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀]
    exact Real.sqrt_ne_zero'.mpr (by positivity)

/-- **The stationary states are orthonormal.** -/
theorem orthonormal_eigenfunction : Orthonormal ℂ fun n => toL2 (eigenfunction o n) := by
  refine ⟨norm_toL2_eigenfunction o, fun m n hmn => ?_⟩
  have h : ⟪toL2 (hamiltonianOp o (eigenfunction o m)), toL2 (eigenfunction o n)⟫_ℂ
      = ⟪toL2 (eigenfunction o m), toL2 (hamiltonianOp o (eigenfunction o n))⟫_ℂ :=
    inner_hamiltonianOp o _ _
  rw [hamiltonianOp_eigenfunction, hamiltonianOp_eigenfunction, map_smul, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  refine (mul_eq_mul_right_iff.mp h).resolve_left fun he => hmn ?_
  have he' : energy o m = energy o n := Complex.ofReal_injective he
  have := mul_left_cancel₀ (mul_pos o.hbar_pos o.freq_pos).ne' he'
  exact_mod_cast add_right_cancel this

/-- The polynomial `Heₙ(√2 x/ℓ)`. -/
noncomputable def hermitePoly (n : ℕ) : ℂ[X] :=
  ((hermite n).map (Int.castRingHom ℂ)).comp (C ((Real.sqrt 2 : ℂ) / o.length) * X)

/-- Raising the polynomial `Heₙ(√2x/ℓ)` gives `Heₙ₊₁(√2x/ℓ)`. -/
theorem raisingOp_hermitePoly (n : ℕ) :
    raisingOp o (polyGaussian (gaussianExponent_pos o) (hermitePoly o n))
      = polyGaussian (gaussianExponent_pos o) (hermitePoly o (n + 1)) := by
  have hl := length_ne_zero' o
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [raisingOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, positionOp_polyGaussian, derivOp_polyGaussian, ← map_smul, ← map_smul,
    ← map_sub, ← map_smul]
  congr 1
  refine Polynomial.funext fun x => ?_
  have hd : (derivative (hermitePoly o n)).eval x
      = ((Real.sqrt 2 : ℂ) / o.length) * (((derivative (hermite n)).map
          (Int.castRingHom ℂ)).eval (((Real.sqrt 2 : ℂ) / o.length) * x)) := by
    rw [hermitePoly, derivative_comp, derivative_map, derivative_C_mul_X, eval_mul, eval_C,
      eval_comp, eval_mul, eval_C, eval_X]
  have hrec : (hermitePoly o (n + 1)).eval x
      = ((Real.sqrt 2 : ℂ) / o.length) * x * (hermitePoly o n).eval x
        - (((derivative (hermite n)).map (Int.castRingHom ℂ)).eval
            (((Real.sqrt 2 : ℂ) / o.length) * x)) := by
    simp only [hermitePoly, hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, eval_comp, eval_sub, eval_mul, eval_X, eval_C]
  simp only [eval_smul, eval_sub, gaussianDerivPoly, eval_mul, eval_C, eval_X, smul_eq_mul,
    two_mul_exponent, hd, hrec]
  field_simp
  linear_combination (-(x * eval x (hermitePoly o n))) * hs2

/-- **The Hermite functions**: `φₙ = Heₙ(√2x/ℓ) φ₀/√n!`. -/
theorem eigenfunction_eq_hermite (n : ℕ) :
    eigenfunction o n
      = (((Real.sqrt n.factorial : ℂ))⁻¹
          * ((Real.sqrt (Real.sqrt Real.pi * o.length) : ℂ))⁻¹)
        • polyGaussian (gaussianExponent_pos o) (hermitePoly o n) := by
  induction n with
  | zero =>
    have : hermitePoly o 0 = 1 := by simp [hermitePoly]
    rw [eigenfunction, groundState, this]
    simp
  | succ n ih =>
    rw [eigenfunction, ih, map_smul, raisingOp_hermitePoly, smul_smul, ← mul_assoc]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_succ,
      Complex.ofReal_mul, mul_inv]

/-- The values of the stationary states. -/
theorem eigenfunction_apply (n : ℕ) (x : ℝ) :
    eigenfunction o n x = ((Real.sqrt n.factorial : ℂ))⁻¹
      * (aeval (Real.sqrt 2 * x / o.length) (hermite n) : ℝ) * groundState o x := by
  have h : (hermitePoly o n).eval (x : ℂ)
      = ((aeval (Real.sqrt 2 * x / o.length) (hermite n) : ℝ) : ℂ) := by
    have h2 := aeval_algHom_apply (Complex.ofRealHom.toIntAlgHom)
      (Real.sqrt 2 * x / o.length) (hermite n)
    change aeval ((Real.sqrt 2 * x / o.length : ℝ) : ℂ) (hermite n)
      = ((aeval (Real.sqrt 2 * x / o.length) (hermite n) : ℝ) : ℂ) at h2
    rw [← h2, hermitePoly, eval_comp, eval_mul, eval_C, eval_X, eval_map, aeval_def,
      algebraMap_int_eq]
    congr 1
    push_cast
    ring
  rw [eigenfunction_eq_hermite, groundState, smul_apply, smul_apply, polyGaussian_apply,
    polyGaussian_apply, h, eval_one]
  simp only [smul_eq_mul]
  ring

end PhysicsMath.QuantumMechanics.HarmonicOscillator
