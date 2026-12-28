module

public import PhysicsMath.Mathematics.UnitaryDiagonalization
public import PhysicsMath.ParticlePhysics.FlavourMixing.CPViolation

/-!
# Changes of the phases of the states

`rephase a b U` is the product of `U` with diagonal matrices of phases on both sides. A mixing
matrix *can be made real* if some choice of the phases makes all its entries real. This holds as
soon as the complex conjugate of `U` differs from `U` by phases only.

## Physical assumptions
None beyond the model: a mixing matrix.

## Main definitions
- `CanBeMadeReal U`: some `rephase a b U` is real

## Main results
- `rephase_eq_mul`: `rephase` as a product of matrices
- `canBeMadeReal_of_antiMixing_eq_rephase`: if `U* = rephase a b U`, then `U` can be made real

## References
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49, 652 (1973)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

/-- A change of the phases is a multiplication by diagonal matrices on both sides. -/
theorem rephase_eq_mul (a b : ι → ℝ) (U : Matrix ι ι ℂ) :
    rephase a b U = diagonal (fun i => exp (I * a i)) * U
      * diagonal (fun i => exp (-(I * b i))) := by
  ext i j
  rw [mul_diagonal, diagonal_mul, rephase, of_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem rephase_rephase (a b c d : ι → ℝ) (U : Matrix ι ι ℂ) :
    rephase a b (rephase c d U) = rephase (a + c) (b + d) U := by
  ext i j
  simp only [rephase, of_apply, Pi.add_apply, ofReal_add, mul_add, neg_add, exp_add]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem rephase_zero (U : Matrix ι ι ℂ) : rephase 0 0 U = U := by
  ext i j
  simp only [rephase, of_apply, Pi.zero_apply, ofReal_zero, mul_zero, neg_zero, exp_zero,
    one_mul, mul_one]

omit [Fintype ι] [DecidableEq ι] in
theorem rephase_neg_rephase (a b : ι → ℝ) (U : Matrix ι ι ℂ) :
    rephase (-a) (-b) (rephase a b U) = U := by
  rw [rephase_rephase, neg_add_cancel, neg_add_cancel, rephase_zero]

theorem rephase_mem_unitaryGroup (a b : ι → ℝ) (hU : U ∈ unitaryGroup ι ℂ) :
    rephase a b U ∈ unitaryGroup ι ℂ := by
  rw [rephase_eq_mul]
  have hb : diagonal (fun i => exp (-(I * b i))) ∈ unitaryGroup ι ℂ := by
    have h := PhysicsMath.Mathematics.diagonal_exp_mem_unitaryGroup (-b)
    simp only [Pi.neg_apply, ofReal_neg, mul_neg] at h
    exact h
  exact mul_mem (mul_mem (PhysicsMath.Mathematics.diagonal_exp_mem_unitaryGroup a) hU) hb

/-- The mixing matrix can be made real by a choice of the phases of the states. -/
def CanBeMadeReal (U : Matrix ι ι ℂ) : Prop :=
  ∃ a b : ι → ℝ, antiMixing (rephase a b U) = rephase a b U

omit [Fintype ι] [DecidableEq ι] in
theorem canBeMadeReal_rephase_iff (a b : ι → ℝ) (U : Matrix ι ι ℂ) :
    CanBeMadeReal (rephase a b U) ↔ CanBeMadeReal U := by
  constructor
  · rintro ⟨c, d, h⟩
    rw [rephase_rephase] at h
    exact ⟨c + a, d + b, h⟩
  · rintro ⟨c, d, h⟩
    refine ⟨c - a, d - b, ?_⟩
    rwa [rephase_rephase, sub_add_cancel, sub_add_cancel]

omit [Fintype ι] [DecidableEq ι] in
/-- If the complex conjugate of `U` differs from `U` by phases only, `U` can be made real: take
half of these phases. -/
theorem canBeMadeReal_of_antiMixing_eq_rephase {a b : ι → ℝ}
    (h : antiMixing U = rephase a b U) : CanBeMadeReal U := by
  refine ⟨fun i => a i / 2, fun i => b i / 2, ?_⟩
  rw [antiMixing_rephase, h, rephase_rephase]
  congr 1 <;> funext i <;> simp only [Pi.add_apply, Pi.neg_apply] <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- A mixing matrix that can be made real has a vanishing Jarlskog invariant. -/
theorem jarlskog_eq_zero_of_canBeMadeReal (h : CanBeMadeReal U) (α β i j : ι) :
    jarlskog U α β i j = 0 := by
  obtain ⟨a, b, h⟩ := h
  by_contra hJ
  exact rephase_not_real hJ a b h

end PhysicsMath.ParticlePhysics.FlavourMixing
