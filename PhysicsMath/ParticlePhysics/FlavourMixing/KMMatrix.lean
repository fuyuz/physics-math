module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.ParticlePhysics.FlavourMixing.CPViolation

/-!
# Three angles and one phase

The mixing matrix of three generations in the standard parametrization: a rotation by `θ₁₂`, a
rotation by `θ₁₃` with the phase `δ`, and a rotation by `θ₂₃`. Its Jarlskog invariant is
`J = c₁₂ c₂₃ c₁₃² s₁₂ s₂₃ s₁₃ sin δ`, so there are unitary `3 × 3` matrices that cannot be made
real: CP violation is possible with three generations. Every unitary `3 × 3` matrix is of this form
up to the phases of the states (`StandardForm.lean`).

## References
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*, Prog.
  Theor. Phys. 49, 652 (1973)
- C. Jarlskog, *Commutator of the quark mass matrices in the standard electroweak model and a
  measure of maximal CP nonconservation*, Phys. Rev. Lett. 55, 1039 (1985)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

/-- The rotation in the plane of the generations 1 and 2. -/
noncomputable def rotation12 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos θ : ℂ), Real.sin θ, 0; -(Real.sin θ : ℂ), Real.cos θ, 0; 0, 0, 1]

/-- The rotation in the plane of the generations 1 and 3, with the phase `δ`. -/
noncomputable def rotation13 (θ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos θ : ℂ), 0, Real.sin θ * exp (-(δ * I)); 0, 1, 0;
    -(Real.sin θ * exp (δ * I)), 0, Real.cos θ]

/-- The rotation in the plane of the generations 2 and 3. -/
noncomputable def rotation23 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (Real.cos θ : ℂ), Real.sin θ; 0, -(Real.sin θ : ℂ), Real.cos θ]

/-- The mixing matrix with the angles `θ₁₂`, `θ₁₃`, `θ₂₃` and the phase `δ`. -/
noncomputable def kmMatrix (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rotation23 θ₂₃ * rotation13 θ₁₃ δ * rotation12 θ₁₂

private theorem cos_sq_add_sin_sq' (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

private theorem conj_exp_ofReal_mul_I (x : ℝ) : conj (exp (x * I)) = exp (-(x * I)) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

theorem rotation12_mem_unitaryGroup (θ : ℝ) : rotation12 θ ∈ unitaryGroup (Fin 3) ℂ := by
  have h := cos_sq_add_sin_sq' θ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation12, Matrix.mul_apply, Fin.sum_univ_three, -ofReal_cos, -ofReal_sin,
      conj_ofReal] <;> first | linear_combination h | ring

theorem rotation23_mem_unitaryGroup (θ : ℝ) : rotation23 θ ∈ unitaryGroup (Fin 3) ℂ := by
  have h := cos_sq_add_sin_sq' θ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation23, Matrix.mul_apply, Fin.sum_univ_three, -ofReal_cos, -ofReal_sin,
      conj_ofReal] <;> first | linear_combination h | ring

theorem rotation13_mem_unitaryGroup (θ δ : ℝ) : rotation13 θ δ ∈ unitaryGroup (Fin 3) ℂ := by
  have h := cos_sq_add_sin_sq' θ
  have he : exp (δ * I) * exp (-(δ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hc : conj (exp (-(δ * I))) = exp (δ * I) := by
    rw [← conj_exp_ofReal_mul_I, conj_conj]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotation13, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, star_def, map_mul, map_neg, map_zero, map_one, conj_ofReal,
      hc, conj_exp_ofReal_mul_I, Matrix.one_apply, Fin.reduceEq, ite_true, ite_false,
      mul_zero, zero_mul, mul_one, add_zero, zero_add]
  · linear_combination h + (Real.sin θ : ℂ) ^ 2 * he
  · ring
  · ring
  · linear_combination h + (Real.sin θ : ℂ) ^ 2 * he

theorem kmMatrix_mem_unitaryGroup (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    kmMatrix θ₁₂ θ₁₃ θ₂₃ δ ∈ unitaryGroup (Fin 3) ℂ :=
  mul_mem (mul_mem (rotation23_mem_unitaryGroup _) (rotation13_mem_unitaryGroup _ _))
    (rotation12_mem_unitaryGroup _)

/-- **The Jarlskog invariant** `c₁₂ c₂₃ c₁₃² s₁₂ s₂₃ s₁₃ sin δ`. -/
theorem jarlskog_kmMatrix (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    jarlskog (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) 0 1 0 1
      = Real.cos θ₁₂ * Real.cos θ₂₃ * Real.cos θ₁₃ ^ 2 * Real.sin θ₁₂ * Real.sin θ₂₃
        * Real.sin θ₁₃ * Real.sin δ := by
  have h00 : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 0 = (Real.cos θ₁₂ * Real.cos θ₁₃ : ℝ) := by
    simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h01 : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 1 = (Real.sin θ₁₂ * Real.cos θ₁₃ : ℝ) := by
    simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h10 : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 1 0 = -(Real.sin θ₁₂ * Real.cos θ₂₃ : ℝ)
      - (Real.cos θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ : ℝ) * exp (δ * I) := by
    simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h11 : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 1 1 = (Real.cos θ₁₂ * Real.cos θ₂₃ : ℝ)
      - (Real.sin θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ : ℝ) * exp (δ * I) := by
    simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hsc : Real.sin θ₁₂ ^ 2 + Real.cos θ₁₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁₂
  rw [jarlskog, h00, h01, h10, h11]
  simp only [map_sub, map_mul, conj_ofReal, conj_exp_ofReal_mul_I, mul_im, mul_re,
    sub_re, sub_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, ← neg_mul, ← ofReal_neg, Real.cos_neg, Real.sin_neg]
  linear_combination (Real.cos θ₁₂ * Real.cos θ₂₃ * Real.cos θ₁₃ ^ 2 * Real.sin θ₁₂
    * Real.sin θ₂₃ * Real.sin θ₁₃ * Real.sin δ) * hsc

/-- **There is CP violation with three generations**: a unitary mixing matrix with `J ≠ 0`. -/
theorem exists_jarlskog_ne_zero :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U ∈ unitaryGroup (Fin 3) ℂ ∧ jarlskog U 0 1 0 1 ≠ 0 := by
  refine ⟨kmMatrix (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2),
    kmMatrix_mem_unitaryGroup _ _ _ _, ?_⟩
  rw [jarlskog_kmMatrix, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi_div_two]
  have h : (√2 : ℝ) / 2 ≠ 0 := div_ne_zero (Real.sqrt_ne_zero'.2 two_pos) two_ne_zero
  rw [mul_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h h) (pow_ne_zero 2 h)) h)
    h) h

end PhysicsMath.ParticlePhysics.FlavourMixing
