module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhysicsMath.Mathematics.DualTwoForm

/-!
# The symbols of 't Hooft

For `s = ±1` the three antisymmetric `4 × 4` matrices `η_a` with `η_aij = ε_aij`,
`η_a0i = s δ_ai`, `η_ai0 = -s δ_ai`; here the index `0` of `Fin 4` comes first and the spatial
indices are `1, 2, 3`. They satisfy `*η_a = s η_a`. Pure mathematics; no physical assumption is
used.

## Main definitions
- `thooftSymbol s a`

## Main results
- `dualTwoForm_thooftSymbol`: `*η = s η`
- `crossProduct_thooftSymbol_mulVec`: `ε_abc (η_b x)_μ (η_c x)_ν`
- `sum_thooftSymbol_sq`: `∑ η_aμν² = 12`
- `dualTwoForm_thooftSymbol_anticommutator`: the anticommutator of `η_a` with a traceless
  symmetric matrix has the opposite duality
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The **'t Hooft symbol** `η_a` with the sign `s`. -/
def thooftSymbol (s : ℝ) : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, s, 0, 0; -s, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, s, 0; 0, 0, 0, -1; -s, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, s; 0, 0, 1, 0; 0, -1, 0, 0; -s, 0, 0, 0]]

theorem thooftSymbol_antisymm (s : ℝ) (a : Fin 3) (μ ν : Fin 4) :
    thooftSymbol s a μ ν = -thooftSymbol s a ν μ := by
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;> simp [thooftSymbol]

/-- An antisymmetric array has `*G = t G`, `t = ±1`, if three of its components do. -/
private theorem dualTwoForm_eq_mul {G : Fin 4 → Fin 4 → ℝ} (hG : ∀ μ ν, G μ ν = -G ν μ)
    {t : ℝ} (ht : t ^ 2 = 1) (h1 : G 2 3 = t * G 0 1) (h2 : G 1 3 = -(t * G 0 2))
    (h3 : G 1 2 = t * G 0 3) : dualTwoForm G = fun μ ν => t * G μ ν := by
  have h0 : ∀ μ, G μ μ = 0 := fun μ => by linarith [hG μ μ]
  have htt : ∀ y : ℝ, t * (t * y) = y := fun y => by rw [← mul_assoc, ← sq, ht, one_mul]
  have e1 : G 0 1 = t * G 2 3 := by rw [h1, htt]
  have e2 : G 0 2 = -(t * G 1 3) := by rw [h2, mul_neg, neg_neg, htt]
  have e3 : G 0 3 = t * G 1 2 := by rw [h3, htt]
  rw [dualTwoForm_eq hG]
  funext μ ν
  rw [hG μ ν]
  fin_cases μ <;> fin_cases ν <;>
    simp [h0, hG 1 0, hG 2 0, hG 3 0, hG 2 1, hG 3 1, hG 3 2, h1, h2, h3, htt]

/-- `*η_a = s η_a` for `s = ±1`. -/
theorem dualTwoForm_thooftSymbol {s : ℝ} (hs : s ^ 2 = 1) (a : Fin 3) :
    dualTwoForm (fun μ ν => thooftSymbol s a μ ν) = fun μ ν => s * thooftSymbol s a μ ν := by
  have h : s * s = 1 := by rw [← sq, hs]
  refine dualTwoForm_eq_mul (thooftSymbol_antisymm s a) hs ?_ ?_ ?_ <;>
    fin_cases a <;> simp [thooftSymbol, h]

/-- `ε_abc (η_b x)_μ (η_c x)_ν = |x|² η_aμν + x_μ (η_a x)_ν - x_ν (η_a x)_μ`. -/
theorem crossProduct_thooftSymbol_mulVec {s : ℝ} (hs : s ^ 2 = 1) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) (a : Fin 3) :
    crossProduct (fun b => (thooftSymbol s b *ᵥ x) μ) (fun c => (thooftSymbol s c *ᵥ x) ν) a
      = (∑ κ, x κ ^ 2) * thooftSymbol s a μ ν + x μ * (thooftSymbol s a *ᵥ x) ν
        - x ν * (thooftSymbol s a *ᵥ x) μ := by
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
    fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [thooftSymbol, cross_apply, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem sum_thooftSymbol_sq {s : ℝ} (hs : s ^ 2 = 1) :
    ∑ a, ∑ μ, ∑ ν, thooftSymbol s a μ ν ^ 2 = 12 := by
  simp [thooftSymbol, Fin.sum_univ_three, Fin.sum_univ_four, hs]
  norm_num

/-- For a symmetric matrix `M` the matrix `η_a M + M η_a - (tr M / 2) η_a` has the duality
opposite to that of `η_a`. -/
theorem dualTwoForm_thooftSymbol_anticommutator {s : ℝ} (hs : s ^ 2 = 1) (a : Fin 3)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Matrix.IsSymm M) :
    dualTwoForm (fun μ ν => (thooftSymbol s a * M + M * thooftSymbol s a) μ ν
        - Matrix.trace M / 2 * thooftSymbol s a μ ν)
      = fun μ ν => -s * ((thooftSymbol s a * M + M * thooftSymbol s a) μ ν
        - Matrix.trace M / 2 * thooftSymbol s a μ ν) := by
  have h : ∀ μ ν, M μ ν = M ν μ := fun μ ν => (Matrix.IsSymm.apply hM μ ν).symm
  have hanti : ∀ μ ν : Fin 4, (thooftSymbol s a * M + M * thooftSymbol s a) μ ν
        - Matrix.trace M / 2 * thooftSymbol s a μ ν
      = -((thooftSymbol s a * M + M * thooftSymbol s a) ν μ
        - Matrix.trace M / 2 * thooftSymbol s a ν μ) := by
    intro μ ν
    have h1 : (thooftSymbol s a * M) μ ν = -(M * thooftSymbol s a) ν μ := by
      simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [thooftSymbol_antisymm, h κ ν]
      ring
    have h2 : (M * thooftSymbol s a) μ ν = -(thooftSymbol s a * M) ν μ := by
      simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [thooftSymbol_antisymm s a κ ν, h μ κ]
      ring
    rw [Matrix.add_apply, Matrix.add_apply, h1, h2, thooftSymbol_antisymm s a μ ν]
    ring
  have ht : (-s) ^ 2 = 1 := by rw [neg_sq, hs]
  refine dualTwoForm_eq_mul hanti ht ?_ ?_ ?_
  all_goals
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_four, h 1 0, h 2 0, h 2 1, h 3 1, h 3 2]
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
      fin_cases a <;> simp [thooftSymbol] <;> ring

end PhysicsMath.Mathematics
