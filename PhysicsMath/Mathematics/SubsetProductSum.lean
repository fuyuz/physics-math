module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Sums over subsets of products of weights

`∑_S ∏_{i ∈ S} wᵢ = ∏ (1 + wᵢ)`, and the sum over the subsets that contain `m` is the fraction
`w_m / (1 + w_m)` of it. In physics this is the Fermi–Dirac distribution.

Pure mathematics; no physical assumption is used.

## Main results
- `sum_prod_weights`, `sum_prod_weights_mem`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The sum over all subsets of a product of weights factorizes. -/
theorem sum_prod_weights (w : ι → ℝ) :
    ∑ S : Finset ι, ∏ i ∈ S, w i = ∏ i, (1 + w i) := by
  rw [Finset.prod_one_add, Finset.powerset_univ]

/-- The sum over the subsets that contain `m`. -/
theorem sum_prod_weights_mem (w : ι → ℝ) (m : ι)
    (hm : 1 + w m ≠ 0) :
    ∑ S : Finset ι, (if m ∈ S then ∏ i ∈ S, w i else 0)
      = w m / (1 + w m) * ∏ i, (1 + w i) := by
  have hsplit : ∀ S : Finset ι, (if m ∈ S then ∏ i ∈ S, w i else 0)
      = ∏ i ∈ S, w i - ∏ i ∈ S, Function.update w m 0 i := by
    intro S
    split_ifs with h
    · rw [Finset.prod_eq_zero h (Function.update_self m 0 w), sub_zero]
    · rw [eq_comm, sub_eq_zero]
      exact Finset.prod_congr rfl fun i hi =>
        (Function.update_of_ne (fun he : i = m => h (he ▸ hi)) _ _).symm
  have h0 : (1 + w m) * ∏ i, (1 + Function.update w m 0 i) = ∏ i, (1 + w i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase (f := fun i => 1 + w i) _ (Finset.mem_univ m),
      Function.update_self, add_zero, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, sum_prod_weights, sum_prod_weights, ← h0]
  field_simp
  ring

end PhysicsMath.Mathematics
