module

public import PhysicsMath.Mathematics.PolynomialWinding
public import PhysicsMath.Mathematics.ShiftRecurrence

/-!
# The number of boundary modes is a winding number

A chain with one degree of freedom per cell and bars of finite range changes the length of the bar
`n` by `(C u) n = ∑ j ≤ m, c j u (n + j)`. On the half line `n ≥ 0` its zero modes that decay away
from the end are the solutions of `C u = 0` that tend to zero. If `c 0 ≠ 0`, `c m ≠ 0` and the
symbol `C(z) = ∑ c j zʲ` has no zero on the unit circle, they form a space whose dimension is the
number of zeros of `C(z)` in the open unit disc, counted with multiplicity, and this is the winding
number of `k ↦ C (e^{ik})` (Kane and Lubensky).

## Physical assumptions
The chain is an input: small displacements, one degree of freedom per cell, stiff bars or springs
that act on finitely many cells, the same in every cell.

## Main definitions
- `symbol c`: the polynomial `C(z)`
- `halfLineMap c`: the compatibility map `C` on the half line

## Main results
- `halfLineMap_eq_aeval`
- `finrank_boundaryModes`: the number of boundary modes is the number of zeros in the disc
- `finrank_boundaryModes_eq_loopWinding`: **it is the winding number of the bulk**

## Not covered
Several degrees of freedom per cell, two and three dimensions.

## References
- C. L. Kane, T. C. Lubensky, *Topological boundary modes in isostatic lattices*,
  Nat. Phys. **10**, 39 (2014)
-/

@[expose] public section

open Complex Polynomial Filter Module PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Elasticity.TopologicalFrames

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- The **symbol** `C(z) = ∑ j, c j zʲ` of the chain. -/
noncomputable def symbol : ℂ[X] := ∑ j : Fin (m + 1), C (c j) * X ^ (j : ℕ)

/-- The compatibility map of the chain on the half line: `(C u) n = ∑ j, c j u (n + j)`. -/
def halfLineMap (u : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j : Fin (m + 1), c j * u (n + j)

theorem halfLineMap_eq_aeval (u : ℕ → ℂ) : halfLineMap c u = aeval shiftEnd (symbol c) u := by
  funext n
  rw [symbol, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp, Module.algebraMap_end_apply,
    Pi.smul_apply, shiftEnd_pow_apply, smul_eq_mul]

theorem coeff_symbol (j : Fin (m + 1)) : (symbol c).coeff j = c j := by
  rw [symbol, finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hi (Fin.ext h).symm]
  · exact fun h => absurd (Finset.mem_univ j) h

private theorem symbol_ne_zero (h : c 0 ≠ 0) : symbol c ≠ 0 := fun h0 => by
  have := coeff_symbol c 0
  rw [h0, coeff_zero] at this
  exact h this.symm

private theorem norm_root_ne_one (h : ∀ z : ℂ, ‖z‖ = 1 → (symbol c).eval z ≠ 0) :
    ∀ z ∈ (symbol c).roots, ‖z‖ ≠ 1 :=
  fun z hz h1 => h z h1 (isRoot_of_mem_roots hz)

/-- **The number of boundary modes** that decay away from the end of the half line is the number
of zeros of the symbol in the open unit disc, with multiplicity. -/
theorem finrank_boundaryModes (h₀ : c 0 ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (symbol c).eval z ≠ 0) :
    finrank ℂ (decayingSolutions (symbol c)) = (symbol c).roots.countP (‖·‖ < 1) :=
  finrank_decayingSolutions (symbol_ne_zero c h₀) (norm_root_ne_one c h)

/-- **The number of boundary modes is the winding number** of `k ↦ C (e^{ik})`. -/
theorem finrank_boundaryModes_eq_loopWinding (h₀ : c 0 ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (symbol c).eval z ≠ 0) :
    (finrank ℂ (decayingSolutions (symbol c)) : ℤ)
      = loopWinding (fun k : ℝ => (symbol c).eval (exp (k * I))) := by
  rw [finrank_boundaryModes c h₀ h,
    loopWinding_eval_exp (symbol_ne_zero c h₀) (norm_root_ne_one c h)]

/-- The elements of `decayingSolutions` are the zero modes of the half line that tend to zero. -/
theorem mem_decayingSolutions_iff (u : ℕ → ℂ) :
    u ∈ decayingSolutions (symbol c) ↔ halfLineMap c u = 0 ∧ Tendsto u atTop (𝓝 0) := by
  rw [halfLineMap_eq_aeval]
  rfl

end PhysicsMath.Elasticity.TopologicalFrames
