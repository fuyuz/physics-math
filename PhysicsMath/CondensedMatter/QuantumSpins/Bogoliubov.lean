module

public import PhysicsMath.Mathematics.LogMeanInequality
public import PhysicsMath.Mathematics.WeightedCommutator
public import PhysicsMath.QuantumMechanics.Entropy.GibbsMatrix

/-!
# Bogoliubov's inequality

For the canonical state of a finite system with the Hamiltonian `H` and all operators `A`, `C`,

  `|⟨[C, A]⟩|² ≤ (β/2) ⟨A A† + A† A⟩ ⟨[[C, H], C†]⟩`.

This file also collects elementary properties of the expectation value in this state.

## Physical assumptions
None beyond the input of `QuantumMechanics/Entropy/GibbsMatrix`: thermal equilibrium is described
by the Gibbs state (`k_B = 1`).

## Main results
- `bogoliubov_inequality`
- `thermalExpectation_le_of_posSemidef`: `⟨X⟩ ≤ c` if `X ≤ c`

## References
- N. D. Mermin, H. Wagner, *Absence of ferromagnetism or antiferromagnetism in one- or
  two-dimensional isotropic Heisenberg models*, Phys. Rev. Lett. 17, 1133 (1966)
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 4
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M X Y : Matrix ι ι ℂ} {β c : ℝ}

/-- The probability of the `i`-th eigenstate of `M` in the canonical state. -/
noncomputable def gibbsWeight (hM : M.IsHermitian) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-β * hM.eigenvalues i) / ∑ j, Real.exp (-β * hM.eigenvalues j)

omit [Nonempty ι] in
/-- The weights are not negative. -/
theorem gibbsWeight_nonneg (hM : M.IsHermitian) (β : ℝ) (i : ι) : 0 ≤ gibbsWeight hM β i :=
  div_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- The weights add up to one. -/
theorem sum_gibbsWeight (hM : M.IsHermitian) (β : ℝ) : ∑ i, gibbsWeight hM β i = 1 := by
  simp only [gibbsWeight, ← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

omit [Nonempty ι] in
/-- The Hamiltonian is diagonal in its eigenbasis. -/
private theorem eq_conj_diagonal (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ)
      * diagonal (fun i => (hM.eigenvalues i : ℂ))
      * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-- The expectation value in the eigenbasis of the Hamiltonian. -/
theorem thermalExpectation_eq_weightedTrace (hM : M.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    thermalExpectation M hM β X
      = weightedTrace (gibbsWeight hM β)
        (star (hM.eigenvectorUnitary : Matrix ι ι ℂ) * X * hM.eigenvectorUnitary) := by
  rw [thermalExpectation_conj_diagonal hM.eigenvectorUnitary.2 hM (eq_conj_diagonal hM),
    weightedTrace, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [gibbsWeight, Complex.ofReal_div, Complex.ofReal_sum, div_mul_eq_mul_div]

/-- The expectation value is additive. -/
theorem thermalExpectation_add (hM : M.IsHermitian) (β : ℝ) (X Y : Matrix ι ι ℂ) :
    thermalExpectation M hM β (X + Y)
      = thermalExpectation M hM β X + thermalExpectation M hM β Y := by
  simp only [thermalExpectation_eq_weightedTrace, weightedTrace, mul_add, add_mul,
    Matrix.add_apply, sum_add_distrib]

/-- The expectation value is homogeneous. -/
theorem thermalExpectation_smul (hM : M.IsHermitian) (β : ℝ) (a : ℂ) (X : Matrix ι ι ℂ) :
    thermalExpectation M hM β (a • X) = a * thermalExpectation M hM β X := by
  simp only [thermalExpectation_eq_weightedTrace, weightedTrace, mul_smul_comm, smul_mul_assoc,
    Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The expectation value of a sum. -/
theorem thermalExpectation_sum (hM : M.IsHermitian) (β : ℝ) {κ : Type*} (s : Finset κ)
    (X : κ → Matrix ι ι ℂ) :
    thermalExpectation M hM β (∑ k ∈ s, X k) = ∑ k ∈ s, thermalExpectation M hM β (X k) :=
  map_sum (AddMonoidHom.mk' (thermalExpectation M hM β) (thermalExpectation_add hM β)) X s

/-- `⟨1⟩ = 1`. -/
theorem thermalExpectation_one (hM : M.IsHermitian) (β : ℝ) : thermalExpectation M hM β 1 = 1 := by
  rw [thermalExpectation_eq_weightedTrace, mul_one,
    Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2, weightedTrace]
  simp only [one_apply_eq, mul_one, ← Complex.ofReal_sum, sum_gibbsWeight, Complex.ofReal_one]

/-- The expectation value of a positive semidefinite matrix is not negative. -/
theorem thermalExpectation_nonneg (hM : M.IsHermitian) (β : ℝ) (hX : X.PosSemidef) :
    0 ≤ thermalExpectation M hM β X := by
  rw [thermalExpectation_eq_weightedTrace]
  refine sum_nonneg fun i _ => mul_nonneg (Complex.zero_le_real.2 (gibbsWeight_nonneg hM β i)) ?_
  exact (hX.conjTranspose_mul_mul_same _).diag_nonneg

/-- **A bound of an observable bounds its expectation value**: if `X ≤ c`, then `⟨X⟩ ≤ c`. -/
theorem thermalExpectation_le_of_posSemidef (hM : M.IsHermitian) (β : ℝ)
    (hX : ((c : ℂ) • 1 - X).PosSemidef) : (thermalExpectation M hM β X).re ≤ c := by
  have h := thermalExpectation_nonneg hM β hX
  rw [sub_eq_add_neg, ← neg_one_smul ℂ X, thermalExpectation_add, thermalExpectation_smul,
    thermalExpectation_smul, thermalExpectation_one, Complex.nonneg_iff] at h
  have h1 := h.1
  simp only [mul_one, neg_one_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h1
  linarith

/-- The canonical weights of two levels differ by at most `β/2` times their sum times the
difference of the energies, in the form that is used in Bogoliubov's inequality. -/
private theorem gibbsWeight_sub_sq_le (hM : M.IsHermitian) (hβ : 0 ≤ β) (i j : ι) :
    0 ≤ (gibbsWeight hM β i - gibbsWeight hM β j) * (hM.eigenvalues j - hM.eigenvalues i)
      ∧ (gibbsWeight hM β i - gibbsWeight hM β j) ^ 2
        ≤ β / 2 * (gibbsWeight hM β i + gibbsWeight hM β j)
          * ((gibbsWeight hM β i - gibbsWeight hM β j)
            * (hM.eigenvalues j - hM.eigenvalues i)) := by
  have hZ : 0 < ∑ k, Real.exp (-β * hM.eigenvalues k) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hw : ∀ k, 0 < gibbsWeight hM β k := fun k => div_pos (Real.exp_pos _) hZ
  constructor
  · have key : ∀ k l, hM.eigenvalues k ≤ hM.eigenvalues l →
        gibbsWeight hM β l ≤ gibbsWeight hM β k := fun k l h =>
      div_le_div_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 hβ))) hZ.le
    rcases le_total (hM.eigenvalues i) (hM.eigenvalues j) with h | h
    · exact mul_nonneg (sub_nonneg.2 (key i j h)) (sub_nonneg.2 h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (key j i h)) (sub_nonpos.2 h)
  have h := two_mul_sq_sub_div_add_le (hw i) (hw j)
  have hlog : Real.log (gibbsWeight hM β i / gibbsWeight hM β j)
      = β * (hM.eigenvalues j - hM.eigenvalues i) := by
    rw [gibbsWeight, gibbsWeight, div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub, Real.log_exp]
    ring
  rw [hlog, div_le_iff₀ (add_pos (hw i) (hw j))] at h
  linear_combination (2⁻¹ : ℝ) * h

/-- **Bogoliubov's inequality**: in the canonical state of the Hamiltonian `M`,
`|⟨[C, A]⟩|² ≤ (β/2) ⟨A A† + A† A⟩ ⟨[[C, M], C†]⟩`. -/
theorem bogoliubov_inequality (hM : M.IsHermitian) (hβ : 0 ≤ β) (A C : Matrix ι ι ℂ) :
    ‖thermalExpectation M hM β (C * A - A * C)‖ ^ 2
      ≤ β / 2 * (thermalExpectation M hM β (A * Aᴴ + Aᴴ * A)).re
        * (thermalExpectation M hM β ((C * M - M * C) * Cᴴ - Cᴴ * (C * M - M * C))).re := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have hmul : ∀ X Y : Matrix ι ι ℂ,
      star U * (X * Y) * U = (star U * X * U) * (star U * Y * U) := fun X Y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hUU, Matrix.one_mul]
  have hsub : ∀ X Y : Matrix ι ι ℂ, star U * (X - Y) * U = star U * X * U - star U * Y * U :=
    fun X Y => by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hadd : ∀ X Y : Matrix ι ι ℂ, star U * (X + Y) * U = star U * X * U + star U * Y * U :=
    fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
  have hct : ∀ X : Matrix ι ι ℂ, star U * Xᴴ * U = (star U * X * U)ᴴ := fun X => by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hdiag : star U * M * U = diagonal fun i => (hM.eigenvalues i : ℂ) := by
    have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    conv_lhs => rw [eq_conj_diagonal hM, ← hU]
    simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  simp only [thermalExpectation_eq_weightedTrace, ← hU, hsub, hadd, hmul, hct, hdiag]
  exact norm_sq_weightedTrace_commutator_le (div_nonneg hβ zero_le_two) (gibbsWeight_nonneg hM β)
    (fun i j => (gibbsWeight_sub_sq_le hM hβ i j).1)
    (fun i j => (gibbsWeight_sub_sq_le hM hβ i j).2) _ _

end PhysicsMath.CondensedMatter.QuantumSpins
