module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.CooperativeSource

/-!
# Decay of the solutions of cooperative linear systems, and comparison with them

A solution of `y' = K y` with a constant matrix whose off-diagonal entries are nonnegative and
whose rows add up to at most `-a` decays at least like `e^{-at}` in the maximum norm. A system of
functions `w_j` on a finite set of states, each driven by its own jump process and coupled to the
others by coefficients of either sign, is bounded by the cooperative system that has the absolute
values of the coefficients as its matrix. Pure analysis; no physical assumption is used.

## Main results
- `abs_le_exp_of_linear`
- `eq_of_linear`: hence such a system has only one solution for a given initial value
- `abs_le_of_coupled`: comparison of a coupled system with a cooperative one
- `exists_bound_sum_le_exp_of_coupled`: if the columns of the latter add up to at most `-a`, the
  sum over `j` of the bounds on `w_j` decays like `e^{-at}`
-/

@[expose] public section

open Finset Set Real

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

section Coupled

variable {S μ : Type*} [Finite S] [Fintype μ] {c : ι → μ → S → ℝ} {f : μ → S → S}
  {b : ι → ι → S → ℝ} {w : ℝ → ι → S → ℝ} {v : ℝ → ι → ℝ}

/-- **Comparison for a coupled system.** Let `w_j' = L_j w_j + ∑_i b_ji w_i`, where
`(L_j g) σ = ∑_m c_jm σ (g (f_m σ) - g σ)` generates a jump process, the diagonal `b_jj = K_jj` is
constant and `|b_ji| ≤ K_ji` otherwise. If `v' = K v` and `|w_j| ≤ v_j` at the start, then
`|w_j(t, σ)| ≤ v_j(t)` at all later times. -/
theorem abs_le_of_coupled (hc : ∀ j m σ, 0 ≤ c j m σ) (hb : ∀ j i σ, j ≠ i → |b j i σ| ≤ K j i)
    (hdiag : ∀ j σ, b j j σ = K j j)
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ j σ, HasDerivWithinAt (fun u => w u j σ)
      ((∑ m, c j m σ * (w t j (f m σ) - w t j σ)) + ∑ i, b j i σ * w t i σ) (Ici 0) t)
    (hv : ∀ t ∈ Ici (0 : ℝ), ∀ j,
      HasDerivWithinAt (fun u => v u j) (∑ i, K j i * v t i) (Ici 0) t)
    (h0 : ∀ j σ, |w 0 j σ| ≤ v 0 j) {t : ℝ} (ht : 0 ≤ t) (j : ι) (σ : S) :
    |w t j σ| ≤ v t j := by
  classical
  have := Fintype.ofFinite S
  -- `v ∓ w` satisfies a cooperative system
  set sgn : Bool → ℝ := fun ε => if ε then 1 else -1 with hsgn
  have hsgnnot : ∀ ε, sgn (!ε) = -sgn ε := fun ε => by cases ε <;> simp [hsgn]
  set E : ℝ → ι × S × Bool → ℝ := fun τ a => v τ a.1 - sgn a.2.2 * w τ a.1 a.2.1 with hE
  set δ : ι × S × Bool → ι × S × Bool → ℝ := fun x y => if y = x then 1 else 0 with hδ
  have hsumδ : ∀ (τ : ℝ) x, ∑ y, δ x y * E τ y = E τ x := fun τ x => by simp [hδ]
  set M : ι × S × Bool → ι × S × Bool → ℝ := fun a y =>
    (∑ m, c a.1 m a.2.1 * (δ (a.1, f m a.2.1, a.2.2) y - δ a y))
      + ∑ i, if i = a.1 then K a.1 a.1 * δ a y else
        (K a.1 i + b a.1 i a.2.1) / 2 * δ (i, a.2.1, a.2.2) y
          + (K a.1 i - b a.1 i a.2.1) / 2 * δ (i, a.2.1, !a.2.2) y with hM
  have hE0 : ∀ a, 0 ≤ E 0 a := by
    rintro ⟨j, σ, ε⟩
    have h := abs_le.1 (h0 j σ)
    cases ε <;> simp only [hE, hsgn, ite_true, Bool.false_eq_true, ite_false] <;>
      linarith [h.1, h.2]
  have hEd : ∀ τ ∈ Ici (0 : ℝ), ∀ a,
      HasDerivWithinAt (fun u => E u a) (∑ y, M a y * E τ y) (Ici 0) τ := by
    rintro τ hτ ⟨j, σ, ε⟩
    refine ((hv τ hτ j).sub ((hw τ hτ j σ).const_mul (sgn ε))).congr_deriv ?_
    have hL : ∑ y, (∑ m, c j m σ * (δ (j, f m σ, ε) y - δ (j, σ, ε) y)) * E τ y
        = -(sgn ε * ∑ m, c j m σ * (w τ j (f m σ) - w τ j σ)) := by
      simp only [sum_mul]
      rw [sum_comm, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, hsumδ]
      simp only [hE]
      ring
    have hC : ∑ y, (∑ i, if i = j then K j j * δ (j, σ, ε) y else
          (K j i + b j i σ) / 2 * δ (i, σ, ε) y + (K j i - b j i σ) / 2 * δ (i, σ, !ε) y) * E τ y
        = (∑ i, K j i * v τ i) - sgn ε * ∑ i, b j i σ * w τ i σ := by
      simp only [sum_mul]
      rw [sum_comm, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · simp only [mul_assoc, ← mul_sum, hsumδ]
        simp only [hi, hdiag, hE]
        ring
      · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hsumδ]
        simp only [hE, hsgnnot]
        ring
    simp only [hM, add_mul _ _ (E τ _), sum_add_distrib]
    rw [hL, hC]
    ring
  have hMoff : ∀ a y, a ≠ y → 0 ≤ M a y := by
    rintro ⟨j, σ, ε⟩ y hay
    have hy : δ (j, σ, ε) y = 0 := ite_eq_right hay.symm
    have hδ0 : ∀ x, 0 ≤ δ x y := fun x => by
      simp only [hδ]
      split_ifs <;> norm_num
    simp only [hM, hy, sub_zero, mul_zero]
    refine add_nonneg (sum_nonneg fun m _ => mul_nonneg (hc j m σ) (hδ0 _))
      (sum_nonneg fun i _ => ?_)
    split_ifs with hi
    · exact le_rfl
    have h := abs_le.1 (hb j i σ (Ne.symm hi))
    exact add_nonneg (mul_nonneg (div_nonneg (by linarith [h.1]) zero_le_two) (hδ0 _))
      (mul_nonneg (div_nonneg (by linarith [h.2]) zero_le_two) (hδ0 _))
  have hEnn := nonneg_of_cooperative (K := fun _ => M) (q := E) (τ := t)
    (fun _ _ => continuousOn_const) (fun _ _ x y h => hMoff x y h)
    (fun u hu a => (hEd u hu.1 a).mono Icc_subset_Ici_self) hE0 t ⟨ht, le_rfl⟩
  have h1 := hEnn (j, σ, true)
  have h2 := hEnn (j, σ, false)
  simp only [hE, hsgn, ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul,
    sub_neg_eq_add] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Decay of a coupled system, summed over its components**: in the situation of
`abs_le_of_coupled`, if every column of `K` adds up to at most `-a` and `|w_j(0, σ)| ≤ v₀_j`, then
at every later time there are bounds `d_j` of `|w_j(t, ·)|` whose sum is at most
`e^{-at} ∑_j v₀_j`. -/
theorem exists_bound_sum_le_exp_of_coupled {v₀ : ι → ℝ}
    (hc : ∀ j m σ, 0 ≤ c j m σ) (hb : ∀ j i σ, j ≠ i → |b j i σ| ≤ K j i)
    (hdiag : ∀ j σ, b j j σ = K j j) (hcol : ∀ i, ∑ j, K j i ≤ -a)
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ j σ, HasDerivWithinAt (fun u => w u j σ)
      ((∑ m, c j m σ * (w t j (f m σ) - w t j σ)) + ∑ i, b j i σ * w t i σ) (Ici 0) t)
    (h0 : ∀ j σ, |w 0 j σ| ≤ v₀ j) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ι → ℝ, (∀ j σ, |w t j σ| ≤ d j) ∧ ∑ j, d j ≤ exp (-a * t) * ∑ j, v₀ j := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun j => exp (-a * t) * v₀ j, fun _ σ => isEmptyElim σ, ?_⟩
    rw [Finset.mul_sum]
  set A : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of K)) with hA
  set v : ℝ → ι → ℝ := fun τ => NormedSpace.exp (τ • A) v₀ with hv
  have hvd : ∀ τ j, HasDerivAt (fun τ => v τ j) (∑ i, K j i * v τ i) τ := by
    intro τ j
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A τ).clm_apply (hasDerivAt_const τ v₀)
    rw [map_zero, add_zero, mul_apply_eq_comp] at h
    exact hasDerivAt_pi.1 h j
  have hv0 : v 0 = v₀ := by
    simp only [hv, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hwv : ∀ s, 0 ≤ s → ∀ j σ, |w s j σ| ≤ v s j := fun s hs =>
    abs_le_of_coupled hc hb hdiag hw (fun τ _ j => (hvd τ j).hasDerivWithinAt)
      (fun j σ => hv0 ▸ h0 j σ) hs
  refine ⟨v t, hwv t ht, ?_⟩
  set G : ℝ → ℝ := fun s => (∑ j, v s j) * exp (a * s) with hG
  have hGd : ∀ s, HasDerivAt G ((∑ j, ∑ i, K j i * v s i) * exp (a * s)
      + (∑ j, v s j) * (exp (a * s) * a)) s := fun s => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hvd s j
    have h2 := ((hasDerivAt_id s).const_mul a).exp
    rw [mul_one] at h2
    exact h1.mul h2
  have hanti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hGd s).continuousAt.continuousWithinAt)
      (fun s _ => (hGd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hnn : ∀ i, 0 ≤ v s i := fun i =>
      (abs_nonneg _).trans (hwv s (le_of_lt hs) i (Classical.arbitrary S))
    have hle : ∑ j, ∑ i, K j i * v s i ≤ -a * ∑ j, v s j := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol i) (hnn i)
    rw [(hGd s).deriv]
    have h := mul_le_mul_of_nonneg_right hle (exp_pos (a * s)).le
    linarith
  have h := hanti self_mem_Ici ht ht
  simp only [hG, hv0, mul_zero, exp_zero, mul_one] at h
  rw [neg_mul, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  exact h

end Coupled

end PhysicsMath.Mathematics
