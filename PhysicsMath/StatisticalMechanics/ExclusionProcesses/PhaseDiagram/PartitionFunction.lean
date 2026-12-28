module

public import PhysicsMath.Mathematics.BallotBulk
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.MatrixAnsatz

/-!
# The exclusion process with open ends: the exact partition function and densities

For every solution of the algebra `D E = D + E`, `D V = V/β`, `W E = W/α` the partition function
is `Z_L = Z_L(1/α, 1/β) W V` with the ballot sum
`Z_L(x, y) = ∑_p B L p ∑_{i+j=p} x^i y^j`. The mean occupation of the site with `a` sites to its
left and `b` to its right is, with `C_m` the Catalan numbers,

`∑_{m<b} C_m Z_(a+b-m)/Z_(a+b+1) + (Z_a/Z_(a+b+1)) ∑_q B b q (1/β)^(q+1)`.

## Physical assumptions
Those of `MatrixAnsatz.lean`.

## Main results
- `MatrixAnsatz.partition_eq_ballotSum`: **the exact partition function**
- `MatrixAnsatz.partition_of_add_eq_one`: `Z_L = (1/α + 1/β)^L W V` if `α + β = 1`
- `MatrixAnsatz.density_distribution`: **the exact density profile**

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
- G. Schütz, E. Domany, *Phase transitions in an exactly soluble one-dimensional exclusion
  process*, J. Stat. Phys. **72**, 277 (1993)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {α β : ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]

namespace MatrixAnsatz

variable (A : MatrixAnsatz α β M)

private theorem D_pow_V (m : ℕ) : (A.D ^ m) A.V = β⁻¹ ^ m • A.V := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, A.right_eq, map_smul, ih, smul_smul, ← pow_succ']

private theorem W_E_pow (q : ℕ) (v : M) : A.W ((A.E ^ q) v) = α⁻¹ ^ q * A.W v := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', mul_apply_eq_comp, A.left_eq, ih, pow_succ', mul_assoc]

/-- **The exact partition function**: `Z_L = Z_L(1/α, 1/β) W V`. -/
theorem partition_eq_ballotSum (L : ℕ) : A.partition L = ballotSum L α⁻¹ β⁻¹ * A.W A.V := by
  rw [partition, add_pow_eq_sum_ballotNumber A.mul_eq, ballotSum, sum_mul, LinearMap.sum_apply,
    map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, mul_assoc, orderedSum, LinearMap.sum_apply,
    map_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  rw [mul_apply_eq_comp, D_pow_V, map_smul, map_smul, smul_eq_mul, W_E_pow]
  ring

/-- On the line `α + β = 1` the partition function is a pure power: the stationary state is a
product state. -/
theorem partition_of_add_eq_one (hα : α ≠ 0) (hβ : β ≠ 0) (h : α + β = 1) (L : ℕ) :
    A.partition L = (α⁻¹ + β⁻¹) ^ L * A.W A.V := by
  have h' : α⁻¹ + β⁻¹ = α⁻¹ * β⁻¹ := by
    field_simp
    rw [add_comm, h]
  rw [partition_eq_ballotSum, ballotSum_of_add_eq_mul h']

/-- The sum of the words of length `n + 1` with a particle at the site `k`. -/
private theorem sum_occupation_smul_prod (n : ℕ) (k : Fin (n + 1)) :
    ∑ η : Fin (n + 1) → Bool, occupation η k • ((List.ofFn η).map A.op).prod
      = (A.D + A.E) ^ (k : ℕ) * A.D * (A.D + A.E) ^ (n - k) := by
  have hall : ∀ L, ∑ η : Fin L → Bool, ((List.ofFn η).map A.op).prod = (A.D + A.E) ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [← (Fin.consEquiv fun _ : Fin (L + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, pow_succ', ← ih, add_mul, mul_sum, mul_sum]
      congr 1 <;> exact sum_congr rfl fun η _ => by
        rw [Fin.consEquiv_apply, List.ofFn_cons, List.map_cons, List.prod_cons]
        simp [op]
  have hsplit : ∀ (L : ℕ) (g : (Fin (L + 1) → Bool) → Module.End ℝ M),
      ∑ η, g η = ∑ y, g (Fin.cons true y) + ∑ y, g (Fin.cons false y) := fun L g => by
    rw [← (Fin.consEquiv fun _ : Fin (L + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv_apply]
  have hcons : ∀ (L : ℕ) (b : Bool) (y : Fin L → Bool),
      ((List.ofFn (Fin.cons b y : Fin (L + 1) → Bool)).map A.op).prod
        = A.op b * ((List.ofFn y).map A.op).prod := fun L b y => by
    rw [List.ofFn_cons, List.map_cons, List.prod_cons]
  induction n with
  | zero =>
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hsplit]
    simp [occupation, op]
  | succ n ih =>
    rw [hsplit]
    induction k using Fin.cases with
    | zero =>
      simp only [occupation, Fin.cons_zero, hcons, ite_true, Bool.false_eq_true, ite_false,
        one_smul, zero_smul, sum_const_zero, add_zero, ← mul_sum, hall, op, Fin.val_zero,
        pow_zero, one_mul, Nat.sub_zero]
    | succ k =>
      have h : ∀ (b : Bool) (y : Fin (n + 1) → Bool),
          occupation (Fin.cons b y : Fin (n + 2) → Bool) k.succ
              • ((List.ofFn (Fin.cons b y : Fin (n + 2) → Bool)).map A.op).prod
            = A.op b * (occupation y k • ((List.ofFn y).map A.op).prod) := fun b y => by
        rw [hcons, mul_smul_comm]
        simp only [occupation, Fin.cons_succ]
      simp only [h, ← mul_sum, ih, op, ite_true, Bool.false_eq_true, ite_false]
      rw [← add_mul, Fin.val_succ, pow_succ', Nat.add_sub_add_right, mul_assoc, mul_assoc,
        mul_assoc]

/-- **The exact density profile**: the mean occupation of the site with `a` sites to its left and
`b` sites to its right. -/
theorem density_distribution (hα : 0 < α) (hβ : 0 < β) (a b : ℕ) :
    density (A.distribution (a + b)) ⟨a, by omega⟩ = ballotBulk α⁻¹ β⁻¹ a b := by
  have hnum : ∑ η : Fin (a + b + 1) → Bool,
        A.weight (List.ofFn η) * occupation η ⟨a, by omega⟩
      = ∑ m ∈ range b, catalan m * A.partition (a + b - m)
        + ballotPolynomial b β⁻¹ * A.partition a := by
    have h1 : ∑ η : Fin (a + b + 1) → Bool,
          A.weight (List.ofFn η) * occupation η ⟨a, by omega⟩
        = A.W (((A.D + A.E) ^ a * (A.D * (A.D + A.E) ^ b)) A.V) := by
      rw [← mul_assoc]
      have h := sum_occupation_smul_prod A (a + b) ⟨a, by omega⟩
      rw [Nat.add_sub_cancel_left] at h
      rw [← h, LinearMap.sum_apply, map_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm, weight]
    have h2 : ∀ q, A.W (((A.D + A.E) ^ a * A.D ^ (q + 1)) A.V)
        = β⁻¹ ^ (q + 1) * A.partition a := fun q => by
      rw [mul_apply_eq_comp, D_pow_V, map_smul, map_smul, smul_eq_mul, partition]
    rw [h1, mul_add_pow A.mul_eq, mul_add, mul_sum, mul_sum, LinearMap.add_apply, map_add,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, ballotPolynomial, sum_mul]
    congr 1
    · refine sum_congr rfl fun m hm => ?_
      rw [mul_smul_comm, ← pow_add, ← Nat.add_sub_assoc (mem_range.1 hm).le,
        LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, partition]
    · refine sum_congr rfl fun q _ => ?_
      rw [mul_smul_comm, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, h2, mul_assoc]
  have h : density (A.distribution (a + b)) ⟨a, by omega⟩
      = (∑ η : Fin (a + b + 1) → Bool, A.weight (List.ofFn η) * occupation η ⟨a, by omega⟩)
        / A.partition (a + b + 1) := by
    rw [density, meanOf, sum_div]
    exact sum_congr rfl fun η _ => by rw [distribution, div_mul_eq_mul_div]
  have hW := A.pos.ne'
  have hZ := (ballotSum_pos (inv_pos.2 hα) (inv_pos.2 hβ) (a + b + 1)).ne'
  rw [h, hnum, ballotBulk, add_div, sum_div]
  simp only [partition_eq_ballotSum]
  congr 1
  · exact sum_congr rfl fun m _ => by rw [← mul_assoc, mul_div_mul_right _ _ hW, mul_div_assoc]
  · rw [← mul_assoc, mul_div_mul_right _ _ hW, mul_comm (ballotPolynomial _ _), div_mul_eq_mul_div]

end MatrixAnsatz

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
