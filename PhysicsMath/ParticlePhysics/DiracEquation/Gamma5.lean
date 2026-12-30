module

public import PhysicsMath.ParticlePhysics.DiracEquation.Algebra

/-!
# The matrix `γ⁵` and the dimension of the representations

`γ⁵ = i γ⁰γ¹γ²γ³` squares to one, anticommutes with every `γ^μ` and is Hermitian. With it the
dimension of every representation of the Clifford relations is a multiple of four, so that Dirac's
matrices cannot be `2 × 2` or `3 × 3`. Pure algebra; nothing is assumed about nature.

## Main definitions
- `gamma5`
- `chiralPlus`, `chiralMinus`: the projections `(1 ± γ⁵)/2` on the two chiralities

## Main results
- `IsClifford.gamma5_mul_self`, `gamma_mul_gamma5`, `IsGammaFamily.conjTranspose_gamma5`
- `IsClifford.slash_mul_gamma5`: `p̸ γ⁵ = -γ⁵ p̸`
- `IsClifford.four_dvd_card`: the dimension is a multiple of `4`
- `IsDiracFamily.four_dvd_card`: the same for Dirac's matrices `α`, `β`

## What is not covered
That a representation of dimension four exists is shown in `Representations.lean`; that all
representations of dimension four are equivalent (Pauli's theorem) is not proved.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.4
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1, 3
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def gamma5 (γ : Fin 4 → Matrix m m ℂ) : Matrix m m ℂ := I • (γ 0 * γ 1 * γ 2 * γ 3)

/-- The projection `(1 + γ⁵)/2` on the right-handed part. -/
noncomputable def chiralPlus (γ : Fin 4 → Matrix m m ℂ) : Matrix m m ℂ :=
  (2 : ℂ)⁻¹ • (1 + gamma5 γ)

/-- The projection `(1 - γ⁵)/2` on the left-handed part. -/
noncomputable def chiralMinus (γ : Fin 4 → Matrix m m ℂ) : Matrix m m ℂ :=
  (2 : ℂ)⁻¹ • (1 - gamma5 γ)

namespace IsClifford

variable {γ : Fin 4 → Matrix m m ℂ}

/-- `γ^μ γ⁵ = -γ⁵ γ^μ`. -/
theorem gamma_mul_gamma5 (h : IsClifford γ) (μ : Fin 4) :
    γ μ * gamma5 γ = -(gamma5 γ * γ μ) := by
  have swap : ∀ i j : Fin 4, i ≠ j → ∀ X, γ i * (γ j * X) = -(γ j * (γ i * X)) := by
    intro i j hij X
    rw [← Matrix.mul_assoc, h.mul_eq_neg hij, Matrix.neg_mul, Matrix.mul_assoc]
  have h10 := h.mul_eq_neg (show (1 : Fin 4) ≠ 0 by decide)
  have h20 := h.mul_eq_neg (show (2 : Fin 4) ≠ 0 by decide)
  have h21 := h.mul_eq_neg (show (2 : Fin 4) ≠ 1 by decide)
  have h30 := h.mul_eq_neg (show (3 : Fin 4) ≠ 0 by decide)
  have h31 := h.mul_eq_neg (show (3 : Fin 4) ≠ 1 by decide)
  have h32 := h.mul_eq_neg (show (3 : Fin 4) ≠ 2 by decide)
  have s10 := swap 1 0 (by decide)
  have s20 := swap 2 0 (by decide)
  have s21 := swap 2 1 (by decide)
  have s30 := swap 3 0 (by decide)
  have s31 := swap 3 1 (by decide)
  have s32 := swap 3 2 (by decide)
  rw [gamma5, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_assoc, h30,
      h31, h32, s10, s20, s21, s30, s31, s32, Matrix.mul_neg, neg_neg]

/-- `(γ⁵)² = 1`. -/
theorem gamma5_mul_self (h : IsClifford γ) : gamma5 γ * gamma5 γ = 1 := by
  have h3 : gamma5 γ = -(γ 3 * (I • (γ 0 * γ 1 * γ 2))) := by
    have swap : γ 3 * (γ 0 * γ 1 * γ 2) = -(γ 0 * γ 1 * γ 2 * γ 3) := by
      rw [Matrix.mul_assoc (γ 0) (γ 1) (γ 2), ← Matrix.mul_assoc (γ 3),
        h.mul_eq_neg (show (3 : Fin 4) ≠ 0 by decide), Matrix.neg_mul,
        Matrix.mul_assoc (γ 0) (γ 3), ← Matrix.mul_assoc (γ 3),
        h.mul_eq_neg (show (3 : Fin 4) ≠ 1 by decide), Matrix.neg_mul,
        Matrix.mul_assoc (γ 1) (γ 3), h.mul_eq_neg (show (3 : Fin 4) ≠ 2 by decide)]
      simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [Matrix.mul_smul, swap, smul_neg, neg_neg, gamma5]
  have hsq : ∀ i : Fin 4, ∀ X, γ i * (γ i * X) = (metricSign i : ℂ) • X := by
    intro i X
    rw [← Matrix.mul_assoc, h.mul_self, Matrix.smul_mul, Matrix.one_mul]
  have swap : ∀ i j : Fin 4, i ≠ j → ∀ X, γ i * (γ j * X) = -(γ j * (γ i * X)) := by
    intro i j hij X
    rw [← Matrix.mul_assoc, h.mul_eq_neg hij, Matrix.neg_mul, Matrix.mul_assoc]
  have h10 := h.mul_eq_neg (show (1 : Fin 4) ≠ 0 by decide)
  have h20 := h.mul_eq_neg (show (2 : Fin 4) ≠ 0 by decide)
  have h21 := h.mul_eq_neg (show (2 : Fin 4) ≠ 1 by decide)
  have h30 := h.mul_eq_neg (show (3 : Fin 4) ≠ 0 by decide)
  have h31 := h.mul_eq_neg (show (3 : Fin 4) ≠ 1 by decide)
  have h32 := h.mul_eq_neg (show (3 : Fin 4) ≠ 2 by decide)
  have s10 := swap 1 0 (by decide)
  have s20 := swap 2 0 (by decide)
  have s21 := swap 2 1 (by decide)
  have s30 := swap 3 0 (by decide)
  have s31 := swap 3 1 (by decide)
  have s32 := swap 3 2 (by decide)
  have m0 : (metricSign 0 : ℂ) = 1 := by simp [metricSign]
  have m1 : (metricSign 1 : ℂ) = -1 := by simp [metricSign]
  have m2 : (metricSign 2 : ℂ) = -1 := by simp [metricSign]
  have m3 : (metricSign 3 : ℂ) = -1 := by simp [metricSign]
  have key : γ 0 * γ 1 * γ 2 * γ 3 * (γ 0 * γ 1 * γ 2 * γ 3) = -1 := by
    simp only [Matrix.mul_assoc, s10, s20, s21, s30, s31, s32,
      h.mul_self, m0, m1, m2, m3, Matrix.mul_neg, neg_neg,
      neg_smul, one_smul, Matrix.mul_one]
  rw [gamma5, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I, key, neg_smul, one_smul,
    neg_neg]

/-- **The dimension of every representation of the Clifford relations is a multiple of four.** -/
theorem four_dvd_card (h : IsClifford γ) : 4 ∣ Fintype.card m := by
  set S : Matrix m m ℂ := I • (γ 1 * γ 2) with hS
  set B : Matrix m m ℂ := γ 0 with hB
  have h21 := h.mul_eq_neg (show (2 : Fin 4) ≠ 1 by decide)
  have h10 := h.mul_eq_neg (show (1 : Fin 4) ≠ 0 by decide)
  have h20 := h.mul_eq_neg (show (2 : Fin 4) ≠ 0 by decide)
  have h31 := h.mul_eq_neg (show (3 : Fin 4) ≠ 1 by decide)
  have h32 := h.mul_eq_neg (show (3 : Fin 4) ≠ 2 by decide)
  have h30 := h.mul_eq_neg (show (3 : Fin 4) ≠ 0 by decide)
  have h11 : γ 1 * γ 1 = -1 := by
    rw [h.mul_self]
    simp [metricSign]
  have h22 : γ 2 * γ 2 = -1 := by
    rw [h.mul_self]
    simp [metricSign]
  have hBB : B * B = 1 := h.gamma_zero_mul_self
  have hSS : S * S = 1 := by
    have h12 : γ 1 * γ 2 * (γ 1 * γ 2) = -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ 2), h21, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc (γ 1), h22]
      simp [h11]
    rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I, h12, neg_smul, one_smul,
      neg_neg]
  have hBS : B * S = S * B := by
    rw [hS, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      h.mul_eq_neg (show (0 : Fin 4) ≠ 1 by decide), Matrix.neg_mul, Matrix.mul_assoc,
      h.mul_eq_neg (show (0 : Fin 4) ≠ 2 by decide), Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have h1S : γ 1 * S = -(S * γ 1) := by
    rw [hS, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_assoc (γ 1) (γ 2), h21,
      Matrix.mul_neg, neg_neg]
  have h3S : γ 3 * S = S * γ 3 := by
    rw [hS, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h31, Matrix.neg_mul,
      Matrix.mul_assoc, h32, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have trB : B.trace = 0 := h.trace_eq_zero 0
  have trS : S.trace = 0 :=
    trace_eq_zero_of_anticomm (U := γ 1) (c := -1) (neg_ne_zero.2 one_ne_zero)
      (by rw [h11, neg_smul, one_smul]) h1S
  have trBS : (B * S).trace = 0 := by
    refine trace_eq_zero_of_anticomm (U := γ 3) (c := -1) (neg_ne_zero.2 one_ne_zero)
      (by rw [h.mul_self]; simp [metricSign]) ?_
    rw [← Matrix.mul_assoc, hB, h30, Matrix.neg_mul, Matrix.mul_assoc, h3S, Matrix.mul_assoc]
  have hidem : ∀ X : Matrix m m ℂ, X * X = 1 → (1 + X) * (1 + X) = (2 : ℂ) • (1 + X) := by
    intro X hX
    rw [add_mul, mul_add, mul_add, hX]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  have hcomm : Commute (1 + S) (1 + B) :=
    ((Commute.one_left _).add_left ((Commute.one_right S).add_right hBS.symm))
  set P : Matrix m m ℂ := (4 : ℂ)⁻¹ • ((1 + B) * (1 + S)) with hP
  have hPP : P * P = P := by
    have h4 : (1 + B) * (1 + S) * ((1 + B) * (1 + S)) = (4 : ℂ) • ((1 + B) * (1 + S)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 + S), hcomm.eq, Matrix.mul_assoc (1 + B),
        ← Matrix.mul_assoc (1 + B) (1 + B), hidem B hBB, hidem S hSS, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      norm_num
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, h4, inv_smul_smul₀ ((by norm_num : (4 : ℂ) ≠ 0))]
  have htr : P.trace = (4 : ℂ)⁻¹ * Fintype.card m := by
    rw [hP, trace_smul, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, trace_add, trace_add, trace_add, trace_one, trS, trB, trBS, add_zero,
      add_zero, add_zero, smul_eq_mul]
  rw [trace_eq_finrank_range_of_mul_self hPP] at htr
  refine ⟨Module.finrank ℂ (LinearMap.range P.mulVecLin), ?_⟩
  have h4 : (Fintype.card m : ℂ) = 4 * Module.finrank ℂ (LinearMap.range P.mulVecLin) := by
    rw [htr, mul_inv_cancel_left₀ ((by norm_num : (4 : ℂ) ≠ 0))]
  exact_mod_cast h4

/-- `p̸ γ⁵ = -γ⁵ p̸`. -/
theorem slash_mul_gamma5 (h : IsClifford γ) (p : FourVector) :
    slash γ p * gamma5 γ = -(gamma5 γ * slash γ p) := by
  rw [slash, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, h.gamma_mul_gamma5, smul_neg]

end IsClifford

/-- `γ⁵` is Hermitian. -/
theorem IsGammaFamily.conjTranspose_gamma5 {γ : Fin 4 → Matrix m m ℂ} (h : IsGammaFamily γ) :
    (gamma5 γ)ᴴ = gamma5 γ := by
  have m0 : (metricSign 0 : ℂ) = 1 := by simp [metricSign]
  have m1 : (metricSign 1 : ℂ) = -1 := by simp [metricSign]
  have m2 : (metricSign 2 : ℂ) = -1 := by simp [metricSign]
  have m3 : (metricSign 3 : ℂ) = -1 := by simp [metricSign]
  have swap : ∀ i j : Fin 4, i ≠ j → ∀ X, γ i * (γ j * X) = -(γ j * (γ i * X)) := by
    intro i j hij X
    rw [← Matrix.mul_assoc, h.mul_eq_neg hij, Matrix.neg_mul, Matrix.mul_assoc]
  have h10 := h.mul_eq_neg (show (1 : Fin 4) ≠ 0 by decide)
  have h20 := h.mul_eq_neg (show (2 : Fin 4) ≠ 0 by decide)
  have h21 := h.mul_eq_neg (show (2 : Fin 4) ≠ 1 by decide)
  have h30 := h.mul_eq_neg (show (3 : Fin 4) ≠ 0 by decide)
  have h31 := h.mul_eq_neg (show (3 : Fin 4) ≠ 1 by decide)
  have h32 := h.mul_eq_neg (show (3 : Fin 4) ≠ 2 by decide)
  have s10 := swap 1 0 (by decide)
  have s20 := swap 2 0 (by decide)
  have s21 := swap 2 1 (by decide)
  have s30 := swap 3 0 (by decide)
  have s31 := swap 3 1 (by decide)
  have s32 := swap 3 2 (by decide)
  have h3 : (γ 0 * γ 1 * γ 2 * γ 3)ᴴ = -(γ 0 * γ 1 * γ 2 * γ 3) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, h.conjTranspose_eq,
      h.conjTranspose_eq, h.conjTranspose_eq, h.conjTranspose_eq, m0, m1, m2, m3]
    simp only [neg_smul, one_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      h10, h21, h32, s20, s30, s31]
  rw [gamma5, conjTranspose_smul, h3, Complex.star_def, conj_I, neg_smul_neg]

/-- **Dirac's matrices need a multiple of four dimensions.** -/
theorem IsDiracFamily.four_dvd_card {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ}
    (h : IsDiracFamily α β) : 4 ∣ Fintype.card m :=
  (isDiracFamily_iff_isClifford.1 h).four_dvd_card

end PhysicsMath.ParticlePhysics.DiracEquation
