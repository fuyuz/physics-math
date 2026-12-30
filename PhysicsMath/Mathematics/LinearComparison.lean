module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.CooperativeSource

/-!
# Decay of the solutions of cooperative linear systems

A solution of `y' = K y` with a constant matrix whose off-diagonal entries are nonnegative and
whose rows add up to at most `-a` decays at least like `e^{-at}` in the maximum norm. Pure
analysis; no physical assumption is used.

## Main results
- `abs_le_exp_of_linear`
- `eq_of_linear`: hence such a system has only one solution for a given initial value
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {y z : ℝ → ι → ℝ} {a M : ℝ}

/-- **Comparison with an exponential**: if the off-diagonal entries of `K` are nonnegative and
every row adds up to at most `-a`, then `|y_i(t)| ≤ M e^{-at}` for every solution of `y' = K y`
with `|y_i(0)| ≤ M`. -/
theorem abs_le_exp_of_linear (hoff : ∀ i j, i ≠ j → 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j ≤ -a)
    (hy : ∀ t ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun u => y u i) (∑ j, K i j * y t j) (Ici 0) t)
    (hM : 0 ≤ M) (h0 : ∀ i, |y 0 i| ≤ M) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    |y t i| ≤ M * exp (-a * t) := by
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → 0 ≤ M * exp (-a * t) - c * y t i := by
    intro c hc
    have h := nonneg_of_cooperative_source (K := K) (τ := t)
      (s := fun u i => M * exp (-a * u) * (-a - ∑ j, K i j))
      (q := fun u i => M * exp (-a * u) - c * y u i) hoff
      (fun _ => Continuous.continuousOn (by fun_prop))
      (fun u _ i => mul_nonneg (mul_nonneg hM (exp_pos _).le) (by linarith [hrow i]))
      (fun u hu i => ?_) (fun i => ?_)
    · exact h t ⟨ht, le_rfl⟩ i
    · have he : HasDerivAt (fun u => M * exp (-a * u)) (M * (exp (-a * u) * -a)) u := by
        simpa using (((hasDerivAt_id u).const_mul (-a)).exp).const_mul M
      refine (he.hasDerivWithinAt.sub
        (((hy u hu.1 i).mono Icc_subset_Ici_self).const_mul c)).congr_deriv ?_
      have e : ∑ j, K i j * (M * exp (-a * u) - c * y u j)
          = M * exp (-a * u) * ∑ j, K i j - c * ∑ j, K i j * y u j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      ring
    · have h1 : c * y 0 i ≤ |y 0 i| := by
        rcases hc with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      simpa using h1.trans (h0 i)
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Uniqueness**: two solutions of `y' = K y` with the same initial value agree at all later
times, if the off-diagonal entries of `K` are nonnegative. -/
theorem eq_of_linear (hoff : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hy : ∀ t ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun u => y u i) (∑ j, K i j * y t j) (Ici 0) t)
    (hz : ∀ t ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun u => z u i) (∑ j, K i j * z t j) (Ici 0) t)
    (h0 : y 0 = z 0) {t : ℝ} (ht : 0 ≤ t) : y t = z t := by
  funext i
  have h := abs_le_exp_of_linear (y := fun u i => y u i - z u i)
    (a := -∑ i, |∑ j, K i j|) (M := 0) hoff
    (fun i => by
      rw [neg_neg]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |∑ j, K i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (fun u hu i => by
      refine ((hy u hu i).sub (hz u hu i)).congr_deriv ?_
      simp only [mul_sub, Finset.sum_sub_distrib])
    le_rfl (fun i => by simp [h0]) ht i
  rw [zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end PhysicsMath.Mathematics
