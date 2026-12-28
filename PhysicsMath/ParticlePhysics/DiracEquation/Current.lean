module

public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.SpaceTime.Minkowski.Causal

/-!
# The conserved current

`j^μ = ψ̄ γ^μ ψ` with `ψ̄ = ψ† γ⁰`. For a solution of the Dirac equation `∂_μ j^μ = 0`; its time
component `j⁰ = ψ† ψ` is never negative, and `j` is never spacelike. This is what allows `j⁰` to
be read as a probability density, unlike the density of the Klein–Gordon equation.

## Physical assumptions
The Dirac equation `SolvesDirac`, for the conservation law only. The positivity statements are
algebra.

## Conventions
As in `Equation.lean`. `j` is given by its contravariant components; it is the number current. The
electric current that couples to `A_μ` is `q j^μ`.

## Main definitions
- `current γ ψ`: `j^μ`

## Main results
- `SolvesDirac.current_conservation`: `∂_μ j^μ = 0`
- `current_zero_eq`: `j⁰ = ∑ |ψ_a|²`
- `minkowski_current_nonneg`: `j · j ≥ 0`
- `current_futureDirected_causal`: for `ψ ≠ 0`, `j` is timelike or lightlike and future-directed

## What is not covered
The interpretation of the negative energy solutions, which needs the quantized field.

## References
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.4
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ComplexConjugate

variable {m : Type*} [Fintype m]

/-- The current `j^μ = ψ† γ⁰ γ^μ ψ` at every event. The expression is real for gamma matrices with
`(γ⁰γ^μ)† = γ⁰γ^μ`. -/
def current (γ : Fin 4 → Matrix m m ℂ) (ψ : SpinorField m) (x : FourVector) : FourVector :=
  fun μ => (star (ψ x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ ψ x)).re

variable {γ : Fin 4 → Matrix m m ℂ} {M q : ℝ} {A : Potential} {ψ : SpinorField m}
  {x : FourVector}

/-- `∂_μ Re (ψ† K ψ) = 2 Re (ψ† K ∂_μ ψ)` for a Hermitian matrix `K`. -/
theorem partialDeriv_re_bilinear {K : Matrix m m ℂ} (hK : Kᴴ = K)
    (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    partialDeriv μ (fun y => (star (ψ y) ⬝ᵥ (K *ᵥ ψ y)).re) x
      = 2 * (star (ψ x) ⬝ᵥ (K *ᵥ partialDeriv μ ψ x)).re := by
  have hKψ := differentiableAt_mulVec_const K hψ
  rw [partialDeriv_re (differentiableAt_star_dotProduct hψ hKψ),
    partialDeriv_star_dotProduct hψ hKψ, partialDeriv_mulVec_const _ hψ, Complex.add_re,
    re_star_dotProduct_mulVec_comm K (partialDeriv μ ψ x), hK, two_mul]

variable [DecidableEq m]

/-- **The density is `ψ† ψ`.** -/
theorem current_zero (h : IsClifford γ) (ψ : SpinorField m) (x : FourVector) :
    current γ ψ x 0 = (star (ψ x) ⬝ᵥ ψ x).re := by
  rw [current, h.gamma_zero_mul_self, one_mulVec]

/-- The density is `∑ |ψ_a|²`. -/
theorem current_zero_eq (h : IsClifford γ) (ψ : SpinorField m) (x : FourVector) :
    current γ ψ x 0 = ∑ a, ‖ψ x a‖ ^ 2 := by
  rw [current_zero h, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- The density is never negative. -/
theorem current_zero_nonneg (h : IsClifford γ) (ψ : SpinorField m) (x : FourVector) :
    0 ≤ current γ ψ x 0 := by
  rw [current_zero_eq h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The density vanishes exactly where the field does. -/
theorem current_zero_eq_zero_iff (h : IsClifford γ) (ψ : SpinorField m) (x : FourVector) :
    current γ ψ x 0 = 0 ↔ ψ x = 0 := by
  rw [current_zero_eq h, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, funext_iff]
  simp

/-- **Conservation of the current**: `∂_μ j^μ = 0` for every solution of the Dirac equation, in
any electromagnetic potential. -/
theorem SolvesDirac.current_conservation (h : SolvesDirac γ M q A ψ) (hγ : IsGammaFamily γ)
    (x : FourVector) : ∑ μ, partialDeriv μ (fun y => current γ ψ y μ) x = 0 := by
  have h1 : ∀ μ, partialDeriv μ (fun y => current γ ψ y μ) x
      = 2 * (star (ψ x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ partialDeriv μ ψ x)).re := fun μ =>
    partialDeriv_re_bilinear (hγ.conjTranspose_zero_mul μ) (h.differentiable x) μ
  have h2 : ∑ μ, γ μ *ᵥ partialDeriv μ ψ x
      = (-(I * M)) • ψ x - ∑ μ, (I * (q * A x μ : ℝ)) • (γ μ *ᵥ ψ x) := by
    rw [eq_sub_iff_add_eq, ← h.sum_gamma_covD x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [covD, mulVec_add, mulVec_smul]
  have h3 : ∑ μ, (γ 0 * γ μ) *ᵥ partialDeriv μ ψ x
      = (-(I * M)) • (γ 0 *ᵥ ψ x) - ∑ μ, (I * (q * A x μ : ℝ)) • ((γ 0 * γ μ) *ᵥ ψ x) := by
    have := congrArg (fun v => γ 0 *ᵥ v) h2
    simpa only [mulVec_sum, mulVec_sub, mulVec_smul, mulVec_mulVec] using this
  have hreal : ∀ N : Matrix m m ℂ, Nᴴ = N → ∀ r : ℝ,
      ((I * r) * (star (ψ x) ⬝ᵥ (N *ᵥ ψ x))).re = 0 := by
    intro N hN r
    rw [Complex.mul_re, im_star_dotProduct_mulVec_of_isHermitian hN]
    simp
  rw [Finset.sum_congr rfl fun μ _ => h1 μ, ← Finset.mul_sum, ← Complex.re_sum,
    ← dotProduct_sum, h3, dotProduct_sub, dotProduct_smul, dotProduct_sum, Complex.sub_re,
    Complex.re_sum, smul_eq_mul, neg_mul, Complex.neg_re,
    hreal _ hγ.conjTranspose_gamma_zero]
  simp only [dotProduct_smul, smul_eq_mul, hreal _ (hγ.conjTranspose_zero_mul _),
    Finset.sum_const_zero, neg_zero, sub_zero, mul_zero]

/-- The component of `j` along a unit vector `n` is not larger than the density. -/
theorem sum_mul_current_le (hγ : IsGammaFamily γ) (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1)
    (ψ : SpinorField m) (x : FourVector) :
    ∑ i, n i * current γ ψ x i.succ ≤ current γ ψ x 0 := by
  set v : FourVector := Fin.cons 0 n with hv
  set N : Matrix m m ℂ := -(γ 0 * slash γ v) with hN
  have hNsum : N = ∑ i : Fin 3, (n i : ℂ) • (γ 0 * γ i.succ) := by
    have hm : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
      fin_cases i <;> simp [metricSign]
    rw [hN, slash, Fin.sum_univ_succ]
    simp only [hv, Fin.cons_zero, Fin.cons_succ, mul_zero, ofReal_zero, zero_smul, zero_add, hm,
      neg_mul, one_mul, ofReal_neg, neg_smul, Finset.sum_neg_distrib, Matrix.mul_neg, neg_neg,
      Matrix.mul_sum, Matrix.mul_smul]
  have hNh : Nᴴ = N := by
    rw [hNsum, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, hγ.conjTranspose_zero_mul, Complex.star_def, conj_ofReal]
  have hanti : slash γ v * γ 0 = -(γ 0 * slash γ v) := by
    rw [slash, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [hv]
    · rw [hγ.mul_eq_neg hμ]
  have hvv : minkowski v v = -1 := by
    rw [minkowski_apply]
    rw [Fin.sum_univ_three] at hn
    have h1 : v 1 = n 0 := rfl
    have h2 : v 2 = n 1 := rfl
    have h3 : v 3 = n 2 := rfl
    have h0 : v 0 = 0 := rfl
    rw [h0, h1, h2, h3]
    linear_combination -hn
  have hNN : N * N = 1 := by
    rw [hN, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (slash γ v), hanti,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (γ 0) (γ 0),
      hγ.gamma_zero_mul_self, Matrix.one_mul, hγ.slash_mul_self, hvv, ofReal_neg, ofReal_one,
      neg_smul, one_smul, neg_neg]
  -- `(1 - N)/2` is an orthogonal projection, hence positive
  have hpos : 0 ≤ (star (ψ x) ⬝ᵥ ((1 - N) *ᵥ ψ x)).re := by
    have hsq : (1 - N)ᴴ * (1 - N) = (2 : ℂ) • (1 - N) := by
      rw [conjTranspose_sub, conjTranspose_one, hNh, sub_mul, mul_sub, mul_sub, hNN]
      simp only [Matrix.one_mul, Matrix.mul_one]
      module
    have h0 : 0 ≤ (star ((1 - N) *ᵥ ψ x) ⬝ᵥ ((1 - N) *ᵥ ψ x)).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ => ?_
      rw [Pi.star_apply, Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re]
      exact normSq_nonneg _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hsq, smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re] at h0
    norm_num at h0 ⊢
    exact h0
  have hexp : (star (ψ x) ⬝ᵥ (N *ᵥ ψ x)).re = ∑ i, n i * current γ ψ x i.succ := by
    rw [hNsum, sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, current]
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hexp,
    ← current_zero hγ.toIsClifford] at hpos
  exact sub_nonneg.1 hpos

/-- **The current is never spacelike**: `j · j ≥ 0`. -/
theorem minkowski_current_nonneg (hγ : IsGammaFamily γ) (ψ : SpinorField m) (x : FourVector) :
    0 ≤ minkowski (current γ ψ x) (current γ ψ x) := by
  set j := current γ ψ x with hj
  have hsq : j 1 ^ 2 + j 2 ^ 2 + j 3 ^ 2 ≤ j 0 ^ 2 := by
    set S := j 1 ^ 2 + j 2 ^ 2 + j 3 ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    rcases eq_or_lt_of_le hS0 with h0 | h0
    · rw [← h0]
      exact sq_nonneg _
    have hr : √S ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have hrr : √S ^ 2 = S := Real.sq_sqrt hS0
    have hn : ∑ i : Fin 3, (j i.succ / √S) ^ 2 = 1 := by
      simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_pow, hrr]
      rw [← add_div, ← add_div, show Fin.succ (2 : Fin 3) = 3 by decide, ← hS, div_self h0.ne']
    have h1 := sum_mul_current_le hγ _ hn ψ x
    rw [← hj] at h1
    have h2 : ∑ i : Fin 3, j i.succ / √S * j i.succ = √S := by
      simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show Fin.succ (2 : Fin 3) = 3 by decide, div_mul_eq_mul_div, ← pow_two]
      rw [← add_div, ← add_div, ← hS, div_eq_iff hr, ← pow_two, hrr]
    rw [h2] at h1
    rw [← hrr]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [minkowski_apply]
  linear_combination hsq

/-- Where the field does not vanish, the current is a **future-directed** timelike or lightlike
vector. -/
theorem current_futureDirected_causal (hγ : IsGammaFamily γ) (h : ψ x ≠ 0) :
    IsFutureDirected (current γ ψ x)
      ∧ (IsTimelike (current γ ψ x) ∨ IsLightlike (current γ ψ x)) := by
  have h0 : 0 < current γ ψ x 0 :=
    lt_of_le_of_ne (current_zero_nonneg hγ.toIsClifford ψ x)
      (Ne.symm fun e => h ((current_zero_eq_zero_iff hγ.toIsClifford ψ x).1 e))
  refine ⟨h0, ?_⟩
  rcases eq_or_lt_of_le (minkowski_current_nonneg hγ ψ x) with e | e
  · exact Or.inr ⟨fun hz => h0.ne' (by rw [hz, Pi.zero_apply]), e.symm⟩
  · exact Or.inl e

end PhysicsMath.ParticlePhysics.DiracEquation
