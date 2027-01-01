module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import PhysicsMath.Mathematics.IsotropicLength

/-!
# Two orthogonal functions on a weighted cycle

On the sites of a cycle there are weights `μ i ≥ 0` with the sum `1`, and on its bonds stiffnesses
`c i > 0`. Two real functions `X`, `Y` with the mean zero that are orthogonal to each other are the
coordinates of a closed polygon on which, after a change of the two scales, the weights are
isotropic. The inequality for the length of this polygon (`IsotropicLength.lean`) and the
inequality of Cauchy and Schwarz give for the sum of the two Rayleigh quotients

  **`(∑ c (ΔX)² / ∑ μ X² + ∑ c (ΔY)² / ∑ μ Y²) · ∑ 1/c ≥ 54`**.

By the principle of Fan, this is a bound for the sum of the two smallest eigenvalues, apart from
zero, of the operator `-Δ (c Δ)` with the weights `μ`. Pure mathematics; no physical assumption is
used.

## Main results
- `isIsotropicWeight_normalize`: two orthogonal functions as an isotropic polygon
- `IsIsotropicWeight.twentySeven_le_mul_sum_inv`: `27 ≤ ∑ c |Δw|² · ∑ 1/c`
- `fiftyFour_le_rayleigh_add_mul`: **the bound for two Rayleigh quotients**

## References
- K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*, Proc. Natl.
  Acad. Sci. USA **35**, 652 (1949)
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

section normalize

variable {ι : Type*} [Fintype ι] {μ X Y : ι → ℝ} {A B : ℝ}

/-- **Two orthogonal functions with the mean zero as an isotropic distribution**: after a change of
the two scales the weights `μ` are isotropic at the points with the coordinates `X` and `Y`. -/
theorem isIsotropicWeight_normalize (h0 : ∀ k, 0 ≤ μ k) (h1 : ∑ k, μ k = 1)
    (hX : ∑ k, μ k * X k = 0) (hY : ∑ k, μ k * Y k = 0) (hXY : ∑ k, μ k * (X k * Y k) = 0)
    (hA : ∑ k, μ k * X k ^ 2 = A) (hB : ∑ k, μ k * Y k ^ 2 = B) (hA0 : 0 < A) (hB0 : 0 < B) :
    IsIsotropicWeight (fun k => (⟨X k / √(2 * A), Y k / √(2 * B)⟩ : ℂ)) μ := by
  have h2 : ∀ {Z : ι → ℝ} {C : ℝ}, 0 < C → ∑ k, μ k * Z k ^ 2 = C →
      ∑ k, μ k * (Z k / √(2 * C)) ^ 2 = 1 / 2 := fun {Z C} hC h => by
    have h3 : ∀ k, μ k * (Z k / √(2 * C)) ^ 2 = μ k * Z k ^ 2 / (2 * C) := fun k => by
      rw [div_pow, Real.sq_sqrt (by linarith), mul_div_assoc]
    rw [sum_congr rfl fun k _ => h3 k, ← sum_div, h]
    field_simp
  refine isIsotropicWeight_iff.2 ⟨h0, h1, ⟨?_, ?_⟩, ⟨h2 hA0 hA, h2 hB0 hB⟩, ?_⟩
  · rw [sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm, ← sum_div, hX, zero_div]
  · rw [sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm, ← sum_div, hY, zero_div]
  · have h3 : ∀ k, μ k * (X k / √(2 * A) * (Y k / √(2 * B)))
        = μ k * (X k * Y k) / (√(2 * A) * √(2 * B)) := fun k => by ring
    rw [sum_congr rfl fun k _ => h3 k, ← sum_div, hXY, zero_div]

end normalize

variable {N : ℕ} [NeZero N] {μ c X Y : ZMod N → ℝ}

/-- **The quadratic form of an isotropic polygon**: `27 ≤ ∑ c |Δw|² · ∑ 1/c` for positive
stiffnesses `c`. -/
theorem IsIsotropicWeight.twentySeven_le_mul_sum_inv {w : ZMod N → ℂ} (h : IsIsotropicWeight w μ)
    (hc : ∀ i, 0 < c i) :
    27 ≤ (∑ i, c i * normSq (w (i + 1) - w i)) * ∑ i, (c i)⁻¹ := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => ‖w (i + 1) - w i‖) (f := fun i => c i * normSq (w (i + 1) - w i))
    (g := fun i => (c i)⁻¹) (fun i _ => mul_nonneg (hc i).le (normSq_nonneg _))
    (fun i _ => (inv_pos.2 (hc i)).le) fun i _ => by
      rw [normSq_eq_norm_sq, mul_right_comm, mul_inv_cancel₀ (hc i).ne', one_mul]
  refine le_trans (le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity)
    h.three_sqrt_three_le_length 2)) h1
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The quadratic form of the polygon of `isIsotropicWeight_normalize` is the mean of the two
Rayleigh quotients. -/
theorem sum_mul_normSq_normalize {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∑ i, c i * normSq ((⟨X (i + 1) / √(2 * A), Y (i + 1) / √(2 * B)⟩ : ℂ)
      - ⟨X i / √(2 * A), Y i / √(2 * B)⟩)
      = ((∑ i, c i * (X (i + 1) - X i) ^ 2) / A + (∑ i, c i * (Y (i + 1) - Y i) ^ 2) / B) / 2 := by
  rw [sum_div, sum_div, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have e1 : √(2 * A) ^ 2 = 2 * A := Real.sq_sqrt (by linarith)
  have e2 : √(2 * B) ^ 2 = 2 * B := Real.sq_sqrt (by linarith)
  rw [normSq_apply, sub_re, sub_im, ← sub_div, ← sub_div, ← pow_two, ← pow_two, div_pow, div_pow,
    e1, e2]
  ring

/-- **The bound for two Rayleigh quotients**: if `X` and `Y` have the mean zero and are orthogonal
to each other with respect to the weights `μ`, then
`54 ≤ (∑ c (ΔX)² / ∑ μ X² + ∑ c (ΔY)² / ∑ μ Y²) · ∑ 1/c`. -/
theorem fiftyFour_le_rayleigh_add_mul (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hc : ∀ i, 0 < c i) (hX : ∑ i, μ i * X i = 0) (hY : ∑ i, μ i * Y i = 0)
    (hXY : ∑ i, μ i * (X i * Y i) = 0) (hXX : 0 < ∑ i, μ i * X i ^ 2)
    (hYY : 0 < ∑ i, μ i * Y i ^ 2) :
    54 ≤ ((∑ i, c i * (X (i + 1) - X i) ^ 2) / (∑ i, μ i * X i ^ 2)
      + (∑ i, c i * (Y (i + 1) - Y i) ^ 2) / ∑ i, μ i * Y i ^ 2) * ∑ i, (c i)⁻¹ := by
  have h2 := (isIsotropicWeight_normalize h0 h1 hX hY hXY rfl rfl hXX hYY).twentySeven_le_mul_sum_inv
    hc
  rw [sum_mul_normSq_normalize hXX hYY] at h2
  linarith

end PhysicsMath.Mathematics
