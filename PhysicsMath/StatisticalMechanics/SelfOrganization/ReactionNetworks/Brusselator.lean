module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.QuadraticRoots
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# The Brusselator

The network `∅ → X` (rate `A`), `X → Y` (rate `B`), `2X + Y → 3X` (rate `1`), `X → ∅` (rate `1`).
By mass action `x' = A - (B+1) x + x² y`, `y' = B x - x² y`. Its only stationary state is
`(A, B/A)`, and it becomes linearly unstable exactly if `B > 1 + A²`.

## Physical assumptions
The law of mass action (`Postulates.lean`).

## Main definitions
- `brusselator A B`, `brusselatorJacobian A B`

## Main results
- `massActionField_brusselator`, `brusselator_stationary_iff`
- `hasDerivAt_brusselator_fst`, `hasDerivAt_brusselator_snd`: the Jacobian
- `brusselator_unstable_iff`, `brusselator_stable_iff`

## Not covered
The nonlinear consequences: that the state is attracting for `B < 1 + A²`, and the limit cycle for
`B > 1 + A²`.

## References
- I. Prigogine, R. Lefever, *Symmetry breaking instabilities in dissipative systems. II*,
  J. Chem. Phys. **48**, 1695 (1968)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {A B : ℝ}

/-- The Brusselator; the species `0` is `X` and `1` is `Y`. -/
def brusselator (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : Network (Fin 2) (Fin 4) where
  reactant := ![![0, 0], ![1, 0], ![2, 1], ![1, 0]]
  product := ![![1, 0], ![0, 1], ![3, 0], ![0, 0]]
  rate := ![A, B, 1, 1]
  rate_pos r := by
    fin_cases r
    exacts [hA, hB, one_pos, one_pos]

/-- The right-hand side of mass action for the Brusselator. -/
theorem massActionField_brusselator (hA : 0 < A) (hB : 0 < B) (c : Fin 2 → ℝ) :
    (brusselator A B hA hB).massActionField c
      = ![A - (B + 1) * c 0 + c 0 ^ 2 * c 1, B * c 0 - c 0 ^ 2 * c 1] := by
  funext s
  fin_cases s <;>
    simp [Network.massActionField, Network.massActionRate, Network.reactionVector, brusselator,
      Fin.sum_univ_four, Fin.prod_univ_two] <;>
    ring

/-- **The only stationary state** is `x = A`, `y = B/A`. -/
theorem brusselator_stationary_iff (hA : 0 < A) (hB : 0 < B) (c : Fin 2 → ℝ) :
    (brusselator A B hA hB).massActionField c = 0 ↔ c = ![A, B / A] := by
  rw [massActionField_brusselator]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply] at h0 h1
    have hx : c 0 = A := by linear_combination -h0 - h1
    have hy : c 1 = B / A := by
      rw [eq_div_iff hA.ne']
      rw [hx] at h1
      have : A * (B - c 1 * A) = 0 := by linear_combination h1
      have := (mul_eq_zero.mp this).resolve_left hA.ne'
      linarith
    funext s
    fin_cases s
    exacts [hx, hy]
  · rintro rfl
    funext s
    fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply] <;>
      field_simp <;>
      ring

/-- The matrix of the linearization at the stationary state. -/
def brusselatorJacobian (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![B - 1, A ^ 2; -B, -A ^ 2]

/-- The first column of the Jacobian: the derivatives with respect to `x`. -/
theorem hasDerivAt_brusselator_fst (hA : 0 < A) (hB : 0 < B) (i : Fin 2) :
    HasDerivAt (fun x => (brusselator A B hA hB).massActionField ![x, B / A] i)
      (brusselatorJacobian A B i 0) A := by
  simp only [massActionField_brusselator, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 * (B / A)) (2 * B) A := by
    refine ((hasDerivAt_pow 2 A).mul_const (B / A)).congr_deriv ?_
    field_simp
    ring
  fin_cases i
  · refine ((((hasDerivAt_id A).const_mul (B + 1)).const_sub A).add h1).congr_deriv ?_
    simp [brusselatorJacobian]
    ring
  · refine (((hasDerivAt_id A).const_mul B).sub h1).congr_deriv ?_
    simp [brusselatorJacobian]
    ring

/-- The second column of the Jacobian: the derivatives with respect to `y`. -/
theorem hasDerivAt_brusselator_snd (hA : 0 < A) (hB : 0 < B) (i : Fin 2) :
    HasDerivAt (fun y => (brusselator A B hA hB).massActionField ![A, y] i)
      (brusselatorJacobian A B i 1) (B / A) := by
  simp only [massActionField_brusselator, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h1 : HasDerivAt (fun y : ℝ => A ^ 2 * y) (A ^ 2) (B / A) := by
    simpa using (hasDerivAt_id (B / A)).const_mul (A ^ 2)
  fin_cases i
  · refine (h1.const_add (A - (B + 1) * A)).congr_deriv ?_
    simp [brusselatorJacobian]
  · refine (h1.const_sub (B * A)).congr_deriv ?_
    simp [brusselatorJacobian]

/-- The characteristic polynomial of the Jacobian. -/
private theorem det_brusselatorJacobian_sub (z : ℂ) :
    ((brusselatorJacobian A B).map Complex.ofReal - z • 1).det
      = z ^ 2 - (B - 1 - A ^ 2 : ℝ) * z + (A ^ 2 : ℝ) := by
  simp [brusselatorJacobian, Matrix.det_fin_two]
  ring

/-- **The stationary state is linearly unstable exactly if `B > 1 + A²`**: the Jacobian has an
eigenvalue with a positive real part. -/
theorem brusselator_unstable_iff :
    (∃ z : ℂ, ((brusselatorJacobian A B).map Complex.ofReal - z • 1).det = 0 ∧ 0 < z.re)
      ↔ 1 + A ^ 2 < B := by
  simp only [det_brusselatorJacobian_sub]
  rw [exists_root_re_pos_iff, sub_sub, sub_pos, or_iff_left (not_lt.mpr (sq_nonneg A))]

/-- All eigenvalues have negative real parts exactly if `B < 1 + A²`. -/
theorem brusselator_stable_iff (hA : A ≠ 0) :
    (∀ z : ℂ, ((brusselatorJacobian A B).map Complex.ofReal - z • 1).det = 0 → z.re < 0)
      ↔ B < 1 + A ^ 2 := by
  simp only [det_brusselatorJacobian_sub]
  rw [forall_root_re_neg_iff, sub_sub, sub_neg, and_iff_left (by positivity : 0 < A ^ 2)]

end PhysicsMath.StatisticalMechanics.SelfOrganization
