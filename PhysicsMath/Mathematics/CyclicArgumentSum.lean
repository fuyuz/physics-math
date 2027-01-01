module

public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.Mathematics.ArgumentHomotopy
public import PhysicsMath.Mathematics.CyclicTridiagonal

/-!
# The arguments of the eigenvalues of a cyclic tridiagonal matrix

Let `M τ`, `0 ≤ τ ≤ 1`, be cyclic tridiagonal matrices with the real entries `-τ c i` next to the
diagonal, with positive imaginary parts on the diagonal and with positive determinants. Then the
arguments of the eigenvalues of `M 1` have the same sum as the arguments of the diagonal entries of
`M 0`. Pure mathematics; no physical assumption is used.

## Main results
- `det_scalar_add_smul`
- `sum_arg_eq_of_cyclic_path`
-/

@[expose] public section

open Complex Finset Set

namespace PhysicsMath.Mathematics

/-- If `det (x + H) = ∏ (x + η j)` for all `x`, then `det (a + b H) = ∏ (a + b η j)`. -/
theorem det_scalar_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {η : ι → ℂ}
    (h : ∀ x : ℂ, (Matrix.scalar ι x + H).det = ∏ j, (x + η j)) (a b : ℂ) :
    (Matrix.scalar ι a + b • H).det = ∏ j, (a + b * η j) := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    simp [Matrix.scalar_apply]
  · have h1 : Matrix.scalar ι a + b • H = b • (Matrix.scalar ι (a / b) + H) := by
      rw [smul_add]
      congr 1
      ext i j
      rw [Matrix.smul_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.diagonal_apply]
      split_ifs
      · rw [smul_eq_mul, mul_div_cancel₀ _ hb]
      · rw [smul_zero]
    rw [h1, Matrix.det_smul, h, ← card_univ, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [mul_add, mul_div_cancel₀ _ hb]

variable {N : ℕ} [NeZero N]

/-- **The arguments of the eigenvalues at the end of the path have the same sum as the arguments of
the diagonal entries at its beginning.** -/
theorem sum_arg_eq_of_cyclic_path (hN : 3 ≤ N) {d : ℝ → ZMod N → ℂ} {c : ZMod N → ℝ}
    {z : ZMod N → ℂ} (hd : ∀ i, Continuous fun τ => d τ i)
    (him : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (d τ i).im)
    (hdet : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      (cyclicTridiagonal (d τ) (fun i => -((τ * c i : ℝ) : ℂ)) fun i => -((τ * c i : ℝ) : ℂ)).det
        = r)
    (hz : ∀ j, 0 < (z j).im)
    (hone : ∀ x : ℂ, (Matrix.scalar (ZMod N) x + cyclicTridiagonal (d 1) (fun i => -(c i : ℂ))
      fun i => -(c i : ℂ)).det = ∏ j, (x + z j)) :
    ∑ i, arg (d 0 i) = ∑ j, arg (z j) := by
  set M : ℝ → ℝ → Matrix (ZMod N) (ZMod N) ℂ := fun τ s => cyclicTridiagonal
    (fun i => (1 - s : ℝ) * d τ i + s * I) (fun i => -((((1 - s) * τ) * c i : ℝ) : ℂ))
    fun i => -((((1 - s) * τ) * c i : ℝ) : ℂ) with hM
  have e1 : ∀ τ s, M τ s = Matrix.scalar (ZMod N) (s * I) + ((1 - s : ℝ) : ℂ) •
      cyclicTridiagonal (d τ) (fun i => -((τ * c i : ℝ) : ℂ)) fun i => -((τ * c i : ℝ) : ℂ) :=
    fun τ s => by
      ext i j
      simp only [hM]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        cyclicTridiagonal_apply, cyclicTridiagonal_apply]
      by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h.symm, smul_eq_mul, add_comm]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
        split_ifs <;> simp [mul_assoc]
  refine sum_arg_eq_of_homotopy (G := fun τ s => (M τ s).det) (him 0 (left_mem_Icc.2 zero_le_one))
    hz ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have h1 := fun i => (hd i).comp (continuous_fst (X := ℝ) (Y := ℝ))
    simp only [Function.comp_def] at h1
    simp only [hM, cyclicTridiagonal_apply]
    split_ifs
    · have := h1 i
      fun_prop
    all_goals fun_prop
  · intro τ hτ s hs
    refine det_ne_zero_of_im_pos (fun i j hij => ?_) fun i => ?_
    · simp only [hM]
      rw [cyclicTridiagonal_swap hN, cyclicTridiagonal_apply, ite_eq_right (Ne.symm hij)]
      split_ifs <;> simp
    · simp only [hM]
      rw [cyclicTridiagonal_self]
      exact im_segment_pos (him τ hτ i) hs
  · intro s _
    have h1 : M 0 s = Matrix.diagonal fun i => (1 - s : ℝ) * d 0 i + s * I := by
      ext i j
      simp only [hM]
      rw [cyclicTridiagonal_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        simp
    simp only [h1, Matrix.det_diagonal]
  · intro s _
    simp only [e1, one_mul]
    rw [det_scalar_add_smul hone]
    exact prod_congr rfl fun j _ => add_comm _ _
  · intro τ hτ
    obtain ⟨r, hr, h⟩ := hdet τ hτ
    refine ⟨r, hr, ?_⟩
    rw [← h]
    simp only [hM, sub_zero, one_mul, ofReal_one, ofReal_zero, zero_mul, add_zero]
  · intro τ _
    simp only [e1, sub_self, ofReal_zero, zero_smul]

end PhysicsMath.Mathematics
