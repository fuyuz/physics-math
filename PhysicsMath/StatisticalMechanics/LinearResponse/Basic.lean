module

public import Mathlib.Algebra.Lie.OfAssociative
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs

/-!
# Free evolution, energy levels and the response function

The system without the force has the time-independent Hamiltonian `H₀`. This file contains the
definitions that the other files of this directory share, and their algebra in the energy basis.
Nothing is assumed.

## Main definitions
- `freeEvolution ħ H₀ z X`: `X(z) = e^{iH₀z/ħ} X e^{-iH₀z/ħ}`, for complex times `z`
- `elem H₀ X m n`: the matrix element `⟨m|X|n⟩` in the energy basis
- `responseFunction ħ H₀ ρ B A t`: `χ_BA(t) = (i/ħ) ⟨[B(t), A]⟩` in the state `ρ`

## Main results
- `norm_tr_densityOperator_mul_le`: `|Tr (ρ X)| ≤ ‖X‖`
- `tr_mul_freeEvolution`: a state that commutes with `H₀` is stationary
- `elem_freeEvolution`: `⟨m|X(z)|n⟩ = e^{i(E_m - E_n)z/ħ} ⟨m|X|n⟩`

## Restriction
The Hilbert space is finite-dimensional.
-/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (H₀ : Observable H)

/-! ### Traces -/

omit [CompleteSpace H] in
/-- `|Tr (ρ X)| ≤ ‖X‖`: no expectation value exceeds the norm of the operator. -/
theorem norm_tr_densityOperator_mul_le (ρ : DensityOperator H) (X : H →L[ℂ] H) :
    ‖tr (ρ.op * X)‖ ≤ ‖X‖ := by
  rw [tr_mul_comm, tr_eq_sum_inner ρ.eigenvectorBasis]
  have h : ∀ i, ‖⟪ρ.eigenvectorBasis i, (X * ρ.op) (ρ.eigenvectorBasis i)⟫_ℂ‖
      ≤ ρ.eigenvalues i * ‖X‖ := by
    intro i
    rw [mul_apply_eq_comp, ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (ρ.eigenvalues_nonneg i)]
    refine mul_le_mul_of_nonneg_left ?_ (ρ.eigenvalues_nonneg i)
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _)).trans ?_
    rw [ρ.eigenvectorBasis.norm_eq_one, one_mul, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [← Finset.sum_mul, ρ.sum_eigenvalues, one_mul]

/-! ### Free evolution -/

/-- The observable `X` at the (possibly complex) time `z` in the Heisenberg picture of `H₀`:
`e^{iH₀z/ħ} X e^{-iH₀z/ħ}`. -/
noncomputable def freeEvolution (z : ℂ) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  exp ((Complex.I * z / ħ) • (H₀ : H →L[ℂ] H)) * X
    * exp ((-(Complex.I * z / ħ)) • (H₀ : H →L[ℂ] H))

omit [FiniteDimensional ℂ H] in
/-- `e^{aX} e^{bX} = e^{(a+b)X}`. -/
theorem exp_smul_mul_exp_smul (X : H →L[ℂ] H) (a b : ℂ) :
    exp (a • X) * exp (b • X) = exp ((a + b) • X) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [add_smul, exp_add_of_commute (((Commute.refl X).smul_left a).smul_right b)]

omit [FiniteDimensional ℂ H] in
theorem freeEvolution_zero (X : H →L[ℂ] H) : freeEvolution ħ H₀ 0 X = X := by
  simp [freeEvolution]

omit [FiniteDimensional ℂ H] in
/-- `X(z + w) = (X(w))(z)`. -/
theorem freeEvolution_add (z w : ℂ) (X : H →L[ℂ] H) :
    freeEvolution ħ H₀ (z + w) X = freeEvolution ħ H₀ z (freeEvolution ħ H₀ w X) := by
  have h1 : (Complex.I * (z + w) / ħ : ℂ) = Complex.I * z / ħ + Complex.I * w / ħ := by ring
  have h2 : (-(Complex.I * (z + w) / ħ) : ℂ)
      = -(Complex.I * w / ħ) + -(Complex.I * z / ħ) := by ring
  rw [freeEvolution, h2, h1, ← exp_smul_mul_exp_smul, ← exp_smul_mul_exp_smul]
  simp only [freeEvolution, mul_assoc]

omit [FiniteDimensional ℂ H] in
/-- `(X Y)(z) = X(z) Y(z)`. -/
theorem freeEvolution_mul (z : ℂ) (X Y : H →L[ℂ] H) :
    freeEvolution ħ H₀ z (X * Y)
      = freeEvolution ħ H₀ z X * freeEvolution ħ H₀ z Y := by
  have h : exp ((-(Complex.I * z / ħ)) • (H₀ : H →L[ℂ] H))
      * exp ((Complex.I * z / ħ) • (H₀ : H →L[ℂ] H)) = 1 := by
    rw [exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, exp_zero]
  simp only [freeEvolution, mul_assoc]
  rw [← mul_assoc (exp ((-(Complex.I * z / ħ)) • (H₀ : H →L[ℂ] H)))
    (exp ((Complex.I * z / ħ) • (H₀ : H →L[ℂ] H))), h, one_mul]

omit [FiniteDimensional ℂ H] in
theorem freeEvolution_sub (z : ℂ) (X Y : H →L[ℂ] H) :
    freeEvolution ħ H₀ z (X - Y) = freeEvolution ħ H₀ z X - freeEvolution ħ H₀ z Y := by
  simp only [freeEvolution, mul_sub, sub_mul]

omit [FiniteDimensional ℂ H] in
theorem freeEvolution_lie (z : ℂ) (X Y : H →L[ℂ] H) :
    freeEvolution ħ H₀ z ⁅X, Y⁆
      = ⁅freeEvolution ħ H₀ z X, freeEvolution ħ H₀ z Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, freeEvolution_sub, freeEvolution_mul, freeEvolution_mul]

omit [FiniteDimensional ℂ H] in
/-- **A state that commutes with `H₀` is stationary**: `Tr (ρ X(z)) = Tr (ρ X)`. -/
theorem tr_mul_freeEvolution {ρ : H →L[ℂ] H} (hρ : Commute ρ (H₀ : H →L[ℂ] H)) (z : ℂ)
    (X : H →L[ℂ] H) : tr (ρ * freeEvolution ħ H₀ z X) = tr (ρ * X) := by
  set U := exp ((Complex.I * z / ħ) • (H₀ : H →L[ℂ] H))
  set V := exp ((-(Complex.I * z / ħ)) • (H₀ : H →L[ℂ] H)) with hV
  have hVU : V * U = 1 := by
    rw [exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, exp_zero]
  have hVρ : Commute V ρ := by
    rw [hV]
    exact (hρ.symm.smul_left _).exp_left
  rw [freeEvolution, mul_assoc U, ← mul_assoc ρ, tr_mul_comm, mul_assoc, ← mul_assoc V,
    hVρ.eq, mul_assoc ρ, hVU, mul_one, tr_mul_comm]

omit [FiniteDimensional ℂ H] in
/-- For a real time the two exponentials are adjoint to each other. -/
theorem star_exp_free (t : ℝ) :
    star (exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)))
      = exp ((-(Complex.I * t / ħ)) • (H₀ : H →L[ℂ] H)) := by
  rw [star_exp, star_smul, selfAdjoint.star_val_eq, Complex.star_def, map_div₀, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, neg_div]

omit [FiniteDimensional ℂ H] in
/-- At real times the free evolution commutes with the adjoint. -/
theorem star_freeEvolution (t : ℝ) (X : H →L[ℂ] H) :
    star (freeEvolution ħ H₀ t X) = freeEvolution ħ H₀ t (star X) := by
  have h := congrArg star (star_exp_free ħ H₀ t)
  rw [star_star] at h
  rw [freeEvolution, star_mul, star_mul, star_exp_free, ← h, ← mul_assoc]
  rfl

omit [FiniteDimensional ℂ H] in
/-- At real times an observable stays an observable. -/
theorem isSelfAdjoint_freeEvolution (t : ℝ) (A : Observable H) :
    IsSelfAdjoint (freeEvolution ħ H₀ t (A : H →L[ℂ] H)) := by
  rw [isSelfAdjoint_iff, star_freeEvolution, selfAdjoint.star_val_eq]

omit [FiniteDimensional ℂ H] in
/-- At real times the free evolution preserves the norm. -/
theorem norm_freeEvolution (t : ℝ) (X : H →L[ℂ] H) : ‖freeEvolution ħ H₀ t X‖ = ‖X‖ := by
  have hu : exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)) ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, star_exp_free, exp_smul_mul_exp_smul, exp_smul_mul_exp_smul,
      neg_add_cancel, add_neg_cancel, zero_smul, exp_zero]
    exact ⟨rfl, rfl⟩
  rw [freeEvolution, ← star_exp_free, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

omit [FiniteDimensional ℂ H] in
/-- The free evolution is an entire function of the time. -/
theorem differentiable_freeEvolution (X : H →L[ℂ] H) :
    Differentiable ℂ fun z => freeEvolution ħ H₀ z X := by
  have h : ∀ c : ℂ, Differentiable ℂ fun z : ℂ => exp ((c * z) • (H₀ : H →L[ℂ] H)) :=
    fun c z => (hasDerivAt_exp_smul_const (𝕂 := ℂ) (H₀ : H →L[ℂ] H) (c * z)).differentiableAt.comp
      z ((differentiableAt_id).const_mul c)
  have h1 : (fun z => freeEvolution ħ H₀ z X) = fun z =>
      exp ((Complex.I / ħ * z) • (H₀ : H →L[ℂ] H)) * X
        * exp ((-(Complex.I / ħ) * z) • (H₀ : H →L[ℂ] H)) := by
    funext z
    rw [freeEvolution]
    ring_nf
  rw [h1]
  exact ((h _).mul_const X).mul (h _)

omit [FiniteDimensional ℂ H] in
theorem continuous_freeEvolution_ofReal {X : ℝ → H →L[ℂ] H} (hX : Continuous X) :
    Continuous fun t : ℝ => freeEvolution ħ H₀ t (X t) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have := NormedSpace.exp_continuous (𝔸 := H →L[ℂ] H)
  unfold freeEvolution
  fun_prop

/-! ### The response function -/

/-- The **response function** `χ_BA(t) = (i/ħ) ⟨[B(t), A]⟩` in the state `ρ`: the change of
`⟨B⟩` a time `t` after a short kick that couples to `A`, per strength of the kick. It is defined as
the real part; for observables nothing is lost, see `ofReal_responseFunction`. -/
noncomputable def responseFunction (ρ : DensityOperator H) (B A : H →L[ℂ] H) (t : ℝ) : ℝ :=
  (Complex.I / ħ * tr (ρ.op * ⁅freeEvolution ħ H₀ t B, A⁆)).re

/-- `(i/ħ) ⟨[B(t), A]⟩` is real. -/
theorem ofReal_responseFunction (ρ : DensityOperator H) (B A : Observable H) (t : ℝ) :
    (responseFunction ħ H₀ ρ (B : H →L[ℂ] H) (A : H →L[ℂ] H) t : ℂ)
      = Complex.I / ħ * tr (ρ.op * ⁅freeEvolution ħ H₀ t (B : H →L[ℂ] H), (A : H →L[ℂ] H)⁆) := by
  refine Complex.conj_eq_iff_re.mp ?_
  set X := freeEvolution ħ H₀ t (B : H →L[ℂ] H)
  have hX : star X = X := isSelfAdjoint_freeEvolution ħ H₀ t B
  have h : conj (tr (ρ.op * ⁅X, (A : H →L[ℂ] H)⁆)) = -tr (ρ.op * ⁅X, (A : H →L[ℂ] H)⁆) := by
    rw [← tr_star, star_mul, ρ.isPositive.isSelfAdjoint.star_eq, Ring.lie_def, star_sub,
      star_mul, star_mul, hX, selfAdjoint.star_val_eq, tr_mul_comm,
      ← neg_sub (X * (A : H →L[ℂ] H)), mul_neg]
    simp [tr]
  rw [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, h]
  ring

theorem continuous_responseFunction (ρ : DensityOperator H) (B A : H →L[ℂ] H) :
    Continuous (responseFunction ħ H₀ ρ B A) := by
  have h := continuous_freeEvolution_ofReal ħ H₀ (X := fun _ => B) continuous_const
  have htr : Continuous (tr : (H →L[ℂ] H) → ℂ) := by
    have b := stdOrthonormalBasis ℂ H
    have : (tr : (H →L[ℂ] H) → ℂ) = fun X => ∑ i, ⟪b i, X (b i)⟫_ℂ :=
      funext (tr_eq_sum_inner b)
    rw [this]
    fun_prop
  unfold responseFunction
  simp only [Ring.lie_def]
  fun_prop

/-- The response function of a finite system is bounded: `|χ_BA(t)| ≤ 2 ‖A‖ ‖B‖ / |ħ|`. -/
theorem abs_responseFunction_le (ħ : ℝ) (H₀ : Observable H) (ρ : DensityOperator H)
    (B A : H →L[ℂ] H) (t : ℝ) :
    |responseFunction ħ H₀ ρ B A t| ≤ 2 * ‖A‖ * ‖B‖ / |ħ| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_tr_densityOperator_mul_le _ _).trans ?_) (abs_nonneg _)
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le (freeEvolution ħ H₀ t B) A
  have h2 := norm_mul_le A (freeEvolution ħ H₀ t B)
  rw [norm_freeEvolution] at h1 h2
  nlinarith

/-! ### Matrix elements in the energy basis -/

/-- The matrix element `⟨m|X|n⟩` in the energy basis of `H₀`. -/
noncomputable def elem (X : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) : ℂ :=
  ⟪energyBasis H₀ m, X (energyBasis H₀ n)⟫_ℂ

theorem tr_eq_sum_elem (X : H →L[ℂ] H) : tr X = ∑ m, elem H₀ X m m :=
  tr_eq_sum_inner (energyBasis H₀) X

theorem elem_mul (X Y : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) :
    elem H₀ (X * Y) m n = ∑ k, elem H₀ X m k * elem H₀ Y k n := by
  simp only [elem, mul_apply_eq_comp]
  conv_lhs => rw [← (energyBasis H₀).sum_repr' (Y (energyBasis H₀ n))]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem tr_mul_eq_sum_elem (X Y : H →L[ℂ] H) :
    tr (X * Y) = ∑ m, ∑ n, elem H₀ X m n * elem H₀ Y n m := by
  rw [tr_eq_sum_elem H₀]
  exact Finset.sum_congr rfl fun m _ => elem_mul H₀ X Y m m

/-- The matrix of an observable is Hermitian. -/
theorem conj_elem (A : Observable H) (m n : Fin (Module.finrank ℂ H)) :
    conj (elem H₀ (A : H →L[ℂ] H) m n) = elem H₀ (A : H →L[ℂ] H) n m := by
  rw [elem, elem, inner_conj_symm]
  exact A.2.isSymmetric _ _

theorem exp_smul_apply_energyBasis (c : ℂ) (n : Fin (Module.finrank ℂ H)) :
    exp (c • (H₀ : H →L[ℂ] H)) (energyBasis H₀ n)
      = Complex.exp (c * energies H₀ n) • energyBasis H₀ n :=
  exp_apply_of_apply_eq_smul <| by rw [smul_apply, apply_energyBasis, smul_smul]

/-- `⟨m|X(z)|n⟩ = e^{i(E_m - E_n)z/ħ} ⟨m|X|n⟩`. -/
theorem elem_freeEvolution (z : ℂ) (X : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) :
    elem H₀ (freeEvolution ħ H₀ z X) m n
      = Complex.exp (Complex.I * z / ħ * ((energies H₀ m : ℂ) - energies H₀ n))
        * elem H₀ X m n := by
  have h1 : elem H₀ (freeEvolution ħ H₀ z X) m n
      = Complex.exp (Complex.I * z / ħ * energies H₀ m)
        * Complex.exp (-(Complex.I * z / ħ) * energies H₀ n) * elem H₀ X m n := by
    rw [elem, elem, freeEvolution, mul_apply_eq_comp, mul_apply_eq_comp,
      exp_smul_apply_energyBasis, map_smul, map_smul, inner_smul_right]
    set c : ℂ := Complex.I * z / ħ
    set v := X (energyBasis H₀ n)
    have h : ⟪energyBasis H₀ m, exp (c • (H₀ : H →L[ℂ] H)) v⟫_ℂ
        = Complex.exp (c * energies H₀ m) * ⟪energyBasis H₀ m, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_exp, star_smul, selfAdjoint.star_val_eq, exp_smul_apply_energyBasis,
        inner_smul_left, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.star_def,
        Complex.conj_conj]
    rw [h]
    ring
  rw [h1, ← Complex.exp_add]
  ring_nf

end PhysicsMath.StatisticalMechanics.LinearResponse
