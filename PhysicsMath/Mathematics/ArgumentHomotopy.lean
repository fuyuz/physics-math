module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Mathematics.ContinuousLogarithm

/-!
# Sums of arguments under a deformation

If the points `z j` of the upper half plane are the eigenvalues of a matrix `M`, then the sum of
their arguments is the change of the argument of `det ((1 - s) M + i s)` from `s = 1` to `s = 0`.
It does not change under a deformation of the matrix, as long as these determinants do not vanish
and the determinants at `s = 0` stay positive. They do not vanish if the diagonal of `M` has
positive imaginary parts and the rest of `M` is Hermitian.

Pure mathematics; no physical assumption is used.

## Main results
- `sum_arg_eq_of_homotopy`
- `det_ne_zero_of_im_pos`
-/

@[expose] public section

open Complex Finset Set
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- The point `(1 - s) z + i s` stays in the upper half plane. -/
theorem im_segment_pos {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < ((1 - s : ℝ) * z + s * I).im := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
    norm_num
  · have h1 := mul_pos (sub_pos.2 h) hz
    linarith [hs.1]

/-- The change of a continuous logarithm of `∏ ((1 - s) z j + i s)` from `s = 0` to `s = 1`. -/
private theorem log_sub_eq {z : ι → ℂ} (hz : ∀ j, 0 < (z j).im) {L : ℝ → ℂ} (hL : Continuous L)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, exp (L s) = ∏ j, ((1 - s : ℝ) * z j + s * I)) :
    L 0 - ∑ j, log (z j) = L 1 - ∑ _j : ι, log I := by
  set c : ℝ → ℝ := fun s => max 0 (min 1 s) with hc
  have hc1 : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := by fun_prop
  have h1 := eq_add_of_exp_eq (L := fun s => L (c s))
    (M := fun s => ∑ j, log ((1 - c s : ℝ) * z j + c s * I)) (hL.comp hcc)
    (continuous_finsetSum _ fun j _ => Continuous.clog (by fun_prop) fun s =>
      Or.inr (im_segment_pos (hz j) (hc1 s)).ne')
    (fun s => by
      rw [h _ (hc1 s), exp_sum]
      refine prod_congr rfl fun j _ => (exp_log fun h0 => ?_).symm
      have := im_segment_pos (hz j) (hc1 s)
      rw [h0, zero_im] at this
      exact this.false) 0 1
  have e0 : c 0 = 0 := by simp [hc]
  have e1 : c 1 = 1 := by simp [hc]
  simpa [e0, e1] using h1

/-- **The sum of the arguments does not change under a deformation** `G τ s`, `0 ≤ τ, s ≤ 1`,
without zeros that is positive for `s = 0` and constant for `s = 1`. -/
theorem sum_arg_eq_of_homotopy {z z' : ι → ℂ} (hz : ∀ j, 0 < (z j).im) (hz' : ∀ j, 0 < (z' j).im)
    {G : ℝ → ℝ → ℂ} (hG : Continuous fun q : ℝ × ℝ => G q.1 q.2)
    (hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, G τ s ≠ 0)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, G 0 s = ∏ j, ((1 - s : ℝ) * z j + s * I))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, G 1 s = ∏ j, ((1 - s : ℝ) * z' j + s * I))
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ G τ 0 = r)
    (hend : ∀ τ ∈ Icc (0 : ℝ) 1, G τ 1 = G 0 1) :
    ∑ j, arg (z j) = ∑ j, arg (z' j) := by
  set c : ℝ → ℝ := fun s => max 0 (min 1 s) with hc
  have hc1 : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := by fun_prop
  have hcid : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by
    rw [hc]
    simp only
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨L, hL, hLe⟩ := exists_continuous_log (A := ℝ × ℝ) (f := fun q => G (c q.1) (c q.2))
    (hG.comp ((hcc.comp continuous_fst).prodMk (hcc.comp continuous_snd)))
    fun q => hne _ (hc1 _) _ (hc1 _)
  have hL1 : ∀ τ : ℝ, Continuous fun s : ℝ => L (τ, s) := fun τ => hL.comp (by fun_prop)
  have hL2 : ∀ s : ℝ, Continuous fun τ : ℝ => L (τ, s) := fun s => hL.comp (by fun_prop)
  have hr : ∀ τ, G (c τ) 0 = ((G (c τ) 0).re : ℝ) := fun τ =>
    (hpos _ (hc1 τ)).elim fun r h => by rw [h.2, ofReal_re]
  have hrp : ∀ τ, 0 < (G (c τ) 0).re := fun τ => (hpos _ (hc1 τ)).elim fun r h => by
    rw [h.2, ofReal_re]
    exact h.1
  have bottom := eq_add_of_exp_eq (L := fun τ => L (τ, 0))
    (M := fun τ => ((Real.log (G (c τ) 0).re : ℝ) : ℂ)) (hL2 0)
    (continuous_ofReal.comp (Continuous.log (continuous_re.comp (hG.comp (hcc.prodMk
      continuous_const))) fun τ => (hrp τ).ne'))
    (fun τ => by
      rw [hLe, hcid 0 i0, ← ofReal_exp, Real.exp_log (hrp τ)]
      exact hr τ) 0 1
  have top := eq_add_of_exp_eq (L := fun τ => L (τ, 1)) (M := fun _ => L (0, 1)) (hL2 1)
    continuous_const (fun τ => by
      rw [hLe, hLe, hcid 1 i1]
      simp only
      rw [hend _ (hc1 τ), hcid 0 i0]) 0 1
  have left := log_sub_eq hz (hL1 0) fun s hs => by
    rw [hLe, hcid 0 i0, hcid s hs]
    exact h0 s hs
  have right := log_sub_eq hz' (hL1 1) fun s hs => by
    rw [hLe, hcid 1 i1, hcid s hs]
    exact h1 s hs
  have him := congrArg im bottom
  simp only [sub_im, ofReal_im, sub_zero] at him
  have h2 := congrArg im left
  have h3 := congrArg im right
  have h4 := congrArg im top
  simp only [sub_im, im_sum, log_im] at h2 h3 h4
  linarith

/-- **A matrix that is Hermitian outside of the diagonal and has positive imaginary parts on the
diagonal is invertible.** -/
theorem det_ne_zero_of_im_pos [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : ∀ i j, i ≠ j → conj (M j i) = M i j) (him : ∀ i, 0 < (M i i).im) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 : ∑ i, ∑ j, conj (x i) * (M i j * x j) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have := congrFun hMx i
    rw [Matrix.mulVec, dotProduct] at this
    rw [← mul_sum, this, Pi.zero_apply, mul_zero]
  have h2 : ∑ i, ∑ j, conj (x i) * (conj (M j i) * x j) = 0 := by
    have h3 := congrArg conj h1
    rw [map_zero, map_sum, sum_congr rfl fun i _ => map_sum _ _ _, sum_comm] at h3
    rw [← h3]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [map_mul, conj_conj]
    ring
  have h4 : ∑ i, (2 * (M i i).im * normSq (x i) : ℝ) = 0 := by
    have h5 : ∀ i, ∑ j, (conj (x i) * (M i j * x j) - conj (x i) * (conj (M j i) * x j))
        = ((2 * (M i i).im * normSq (x i) : ℝ) : ℂ) * I := fun i => by
      rw [Fintype.sum_eq_single i fun j hj => by rw [h i j hj.symm, sub_self]]
      have h6 : M i i - conj (M i i) = ((2 * (M i i).im : ℝ) : ℂ) * I := sub_conj _
      rw [ofReal_mul, normSq_eq_conj_mul_self]
      linear_combination conj (x i) * x i * h6
    have h7 : ((∑ i, (2 * (M i i).im * normSq (x i) : ℝ) : ℝ) : ℂ) * I = 0 := by
      rw [ofReal_sum, sum_mul, ← sum_congr rfl fun i _ => h5 i]
      simp only [sum_sub_distrib]
      rw [h1, h2, sub_zero]
    exact_mod_cast (mul_eq_zero.1 h7).resolve_right I_ne_zero
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  have h8 : 0 < ∑ i, (2 * (M i i).im * normSq (x i) : ℝ) :=
    sum_pos' (fun i _ => mul_nonneg (mul_pos two_pos (him i)).le (normSq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (mul_pos two_pos (him k)) (normSq_pos.2 hk)⟩
  exact h8.ne' h4

end PhysicsMath.Mathematics
