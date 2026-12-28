module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

/-!
# Bilinear expressions in operators with anticommutation relations

For matrices `a i` with `a i a j + a j a i = 0` and `a i a j† + a j† a i = δ_ij`, the map
`M ↦ dΓ M = ∑ M_ij a i† a j` sends commutators of coefficient matrices to commutators. Pure
algebra.

## Main definitions
- `IsAnticommuting a`: the two anticommutation relations
- `dGamma a M`: `∑_{ij} M_ij a i† a j`

## Main results
- `IsAnticommuting.dGamma_commutator_create`, `dGamma_commutator_annihilate`
- `IsAnticommuting.dGamma_commutator`: `[dΓ A, dΓ B] = dΓ [A, B]`
- `conjTranspose_dGamma`
- `IsAnticommuting.density_mul_self`: `(a i† a i)² = a i† a i`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

variable {ι m : Type*} [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- The anticommutation relations `{a i, a j} = 0` and `{a i, a j†} = δ_ij`. -/
structure IsAnticommuting (a : ι → Matrix m m ℂ) : Prop where
  anticomm : ∀ i j, a i * a j + a j * a i = 0
  anticomm_create : ∀ i j, a i * (a j)ᴴ + (a j)ᴴ * a i = if i = j then 1 else 0

variable {a : ι → Matrix m m ℂ}

/-- The bilinear expression `∑_{ij} M_ij a i† a j`. -/
def dGamma [Fintype ι] (a : ι → Matrix m m ℂ) (M : Matrix ι ι ℂ) : Matrix m m ℂ :=
  ∑ i, ∑ j, M i j • ((a i)ᴴ * a j)

namespace IsAnticommuting

variable (h : IsAnticommuting a)
include h

theorem anticomm_conjTranspose (i j : ι) : (a i)ᴴ * (a j)ᴴ + (a j)ᴴ * (a i)ᴴ = 0 := by
  have := congrArg conjTranspose (h.anticomm j i)
  simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_zero] using this

theorem mul_self (i : ι) : a i * a i = 0 := by
  have h2 := h.anticomm i i
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem create_mul_create_self (i : ι) : (a i)ᴴ * (a i)ᴴ = 0 := by
  rw [← conjTranspose_mul, h.mul_self, conjTranspose_zero]

theorem annihilate_mul_create (i j : ι) :
    a i * (a j)ᴴ = (if i = j then 1 else 0) - (a j)ᴴ * a i :=
  eq_sub_of_add_eq (h.anticomm_create i j)

/-- The number operator of a mode is a projection. -/
theorem density_mul_self (i : ι) : (a i)ᴴ * a i * ((a i)ᴴ * a i) = (a i)ᴴ * a i := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a i), h.annihilate_mul_create, ite_eq_left rfl,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.mul_self, Matrix.mul_zero, sub_zero]

/-- `[a i† a j, a k†] = δ_jk a i†`. -/
theorem bilinear_commutator_create (i j k : ι) :
    (a i)ᴴ * a j * (a k)ᴴ - (a k)ᴴ * ((a i)ᴴ * a j) = if j = k then (a i)ᴴ else 0 := by
  have h1 : (a i)ᴴ * (a k)ᴴ = -((a k)ᴴ * (a i)ᴴ) :=
    eq_neg_of_add_eq_zero_left (h.anticomm_conjTranspose i k)
  rw [Matrix.mul_assoc, h.annihilate_mul_create, Matrix.mul_sub, ← Matrix.mul_assoc (a i)ᴴ, h1,
    Matrix.neg_mul, Matrix.mul_assoc]
  split_ifs
  · rw [Matrix.mul_one]
    abel
  · rw [Matrix.mul_zero]
    abel

/-- `[a i† a j, a k] = -δ_ik a j`. -/
theorem bilinear_commutator_annihilate (i j k : ι) :
    (a i)ᴴ * a j * a k - a k * ((a i)ᴴ * a j) = if k = i then -a j else 0 := by
  have h1 : a j * a k = -(a k * a j) := eq_neg_of_add_eq_zero_left (h.anticomm j k)
  have h2 : (a i)ᴴ * a k = (if k = i then 1 else 0) - a k * (a i)ᴴ :=
    eq_sub_of_add_eq' (h.anticomm_create k i)
  rw [Matrix.mul_assoc, h1, Matrix.mul_neg, ← Matrix.mul_assoc, h2, Matrix.sub_mul,
    Matrix.mul_assoc]
  split_ifs
  · rw [Matrix.one_mul]
    abel
  · rw [Matrix.zero_mul]
    abel

variable [Fintype ι]

theorem dGamma_commutator_create (M : Matrix ι ι ℂ) (k : ι) :
    dGamma a M * (a k)ᴴ - (a k)ᴴ * dGamma a M = ∑ i, M i k • (a i)ᴴ := by
  simp only [dGamma, Matrix.sum_mul, Matrix.mul_sum, ← sum_sub_distrib, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub, h.bilinear_commutator_create, smul_ite, smul_zero,
    sum_ite_eq', mem_univ, ite_true]

theorem dGamma_commutator_annihilate (M : Matrix ι ι ℂ) (k : ι) :
    dGamma a M * a k - a k * dGamma a M = -∑ j, M k j • a j := by
  simp only [dGamma, Matrix.sum_mul, Matrix.mul_sum, ← sum_sub_distrib, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub, h.bilinear_commutator_annihilate]
  rw [sum_comm]
  simp only [smul_ite, smul_zero, smul_neg, sum_ite_eq, mem_univ, ite_true, sum_neg_distrib]

/-- **`[dΓ A, dΓ B] = dΓ [A, B]`**. -/
theorem dGamma_commutator (A B : Matrix ι ι ℂ) :
    dGamma a A * dGamma a B - dGamma a B * dGamma a A = dGamma a (A * B - B * A) := by
  have key : ∀ k l, dGamma a A * ((a k)ᴴ * a l) - (a k)ᴴ * a l * dGamma a A
      = ∑ i, A i k • ((a i)ᴴ * a l) - ∑ j, A l j • ((a k)ᴴ * a j) := by
    intro k l
    have e : dGamma a A * ((a k)ᴴ * a l) - (a k)ᴴ * a l * dGamma a A
        = (dGamma a A * (a k)ᴴ - (a k)ᴴ * dGamma a A) * a l
          + (a k)ᴴ * (dGamma a A * a l - a l * dGamma a A) := by noncomm_ring
    rw [e, h.dGamma_commutator_create, h.dGamma_commutator_annihilate, Matrix.sum_mul,
      Matrix.mul_neg, Matrix.mul_sum, ← sub_eq_add_neg]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have e1 : dGamma a A * dGamma a B - dGamma a B * dGamma a A
      = ∑ k, ∑ l, B k l • (dGamma a A * ((a k)ᴴ * a l) - (a k)ᴴ * a l * dGamma a A) := by
    rw [dGamma.eq_def a B]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      sum_sub_distrib]
  rw [e1]
  simp only [key, smul_sub, sum_sub_distrib, smul_sum, smul_smul]
  rw [dGamma]
  simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, Matrix.mul_apply, sum_smul]
  congr 1
  · calc ∑ k, ∑ l, ∑ i, (B k l * A i k) • ((a i)ᴴ * a l)
        = ∑ k, ∑ i, ∑ l, (B k l * A i k) • ((a i)ᴴ * a l) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, ∑ k, ∑ l, (B k l * A i k) • ((a i)ᴴ * a l) := sum_comm
      _ = ∑ i, ∑ l, ∑ k, (A i k * B k l) • ((a i)ᴴ * a l) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          simp only [mul_comm]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]

omit [DecidableEq ι] [DecidableEq m] h in
theorem _root_.PhysicsMath.Mathematics.conjTranspose_dGamma (a : ι → Matrix m m ℂ)
    (M : Matrix ι ι ℂ) : (dGamma a M)ᴴ = dGamma a Mᴴ := by
  simp only [dGamma, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_apply]
  exact sum_comm

/-- Bilinear expressions of commuting coefficient matrices commute. -/
theorem commute_dGamma {A B : Matrix ι ι ℂ} (hAB : Commute A B) :
    Commute (dGamma a A) (dGamma a B) := by
  refine sub_eq_zero.1 ((h.dGamma_commutator A B).trans ?_)
  rw [hAB.eq, sub_self]
  simp only [dGamma, Matrix.zero_apply, zero_smul, sum_const_zero]

end IsAnticommuting

end PhysicsMath.Mathematics
