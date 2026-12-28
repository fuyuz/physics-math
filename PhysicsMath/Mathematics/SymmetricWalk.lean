module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.NegMulLog

/-!
# The discrete diffusion equation on the integers

One step of the symmetric walk replaces a function `ν` on `ℤ` by `l ↦ (ν(l-1) + ν(l+1))/2`.
Pure mathematics; no physical assumption is used.

## Main results
- `iterate_walkStep_single`: from a point, `n` steps give the binomial distribution
- `tsum_sq_mul_iterate_walkStep_single`: its second moment is `n`
- `entropy_le_entropy_walkStep`: the entropy of a nonnegative function does not decrease
-/

@[expose] public section

open Finset Real Function

namespace PhysicsMath.Mathematics

/-- One step of the symmetric walk on `ℤ`. -/
noncomputable def walkStep (ν : ℤ → ℝ) (l : ℤ) : ℝ := (ν (l - 1) + ν (l + 1)) / 2

theorem walkStep_nonneg {ν : ℤ → ℝ} (h : ∀ l, 0 ≤ ν l) (l : ℤ) : 0 ≤ walkStep ν l :=
  div_nonneg (add_nonneg (h _) (h _)) zero_le_two

theorem finite_support_walkStep {ν : ℤ → ℝ} (h : (support ν).Finite) :
    (support (walkStep ν)).Finite := by
  refine ((h.image (· + 1)).union (h.image (· - 1))).subset fun l hl => ?_
  by_cases h1 : ν (l - 1) = 0
  · have h2 : ν (l + 1) ≠ 0 := by
      intro h2
      exact hl (by simp [walkStep, h1, h2])
    exact Or.inr ⟨l + 1, h2, by simp⟩
  · exact Or.inl ⟨l - 1, h1, by simp⟩

theorem finite_support_iterate_walkStep {ν : ℤ → ℝ} (h : (support ν).Finite) (n : ℕ) :
    (support (walkStep^[n] ν)).Finite := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact finite_support_walkStep ih

/-- A step of the walk, tested against a function `g`. -/
theorem tsum_walkStep_mul {ν : ℤ → ℝ} (h : (support ν).Finite) (g : ℤ → ℝ) :
    ∑' l, walkStep ν l * g l = ∑' m, ν m * ((g (m + 1) + g (m - 1)) / 2) := by
  have hs : ∀ f : ℤ → ℝ, Summable fun m => ν m * f m := fun f =>
    summable_of_hasFiniteSupport (h.subset fun m hm => left_ne_zero_of_mul hm)
  have h1 : Summable fun l => ν (l - 1) * g l :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.2 (hs fun m => g (m + 1))).congr
      fun l => by simp
  have h2 : Summable fun l => ν (l + 1) * g l :=
    ((Equiv.addRight (1 : ℤ)).summable_iff.2 (hs fun m => g (m - 1))).congr
      fun l => by simp
  have e1 : ∑' l, ν (l - 1) * g l = ∑' m, ν m * g (m + 1) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    simp
  have e2 : ∑' l, ν (l + 1) * g l = ∑' m, ν m * g (m - 1) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    simp
  have l : (fun l => walkStep ν l * g l)
      = fun l => (ν (l - 1) * g l + ν (l + 1) * g l) / 2 := by
    funext l
    rw [walkStep]
    ring
  have r : (fun m => ν m * ((g (m + 1) + g (m - 1)) / 2))
      = fun m => (ν m * g (m + 1) + ν m * g (m - 1)) / 2 := by
    funext m
    ring
  rw [l, r, tsum_div_const, tsum_div_const, h1.tsum_add h2,
    (hs fun m => g (m + 1)).tsum_add (hs fun m => g (m - 1)), e1, e2]

/-- **The binomial distribution**: after `n` steps from the point `0`. -/
theorem iterate_walkStep_single (n : ℕ) (l : ℤ) :
    walkStep^[n] (Pi.single 0 1) l
      = ∑ k ∈ range (n + 1), if 2 * (k : ℤ) - n = l then (n.choose k : ℝ) / 2 ^ n else 0 := by
  induction n generalizing l with
  | zero => simp [Pi.single_apply, eq_comm]
  | succ n ih =>
    set f : ℕ → ℝ := fun k => if 2 * (k : ℤ) - (n + 1 : ℕ) = l then 1 / 2 ^ (n + 1) else 0
      with hf
    have hR : (∑ k ∈ range (n + 1 + 1),
          if 2 * (k : ℤ) - (n + 1 : ℕ) = l then ((n + 1).choose k : ℝ) / 2 ^ (n + 1) else 0)
        = ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ) * f k := by
      refine sum_congr rfl fun k _ => ?_
      rw [hf, mul_ite, mul_one_div, mul_zero]
    rw [iterate_succ_apply', walkStep, ih, ih, hR, sum_choose_succ_mul (fun k _ => f k),
      ← sum_add_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    have h3 : (2 * (k : ℤ) - n = l - 1) ↔ (2 * ((k + 1 : ℕ) : ℤ) - (n + 1 : ℕ) = l) := by
      push_cast
      omega
    have h4 : (2 * (k : ℤ) - n = l + 1) ↔ (2 * (k : ℤ) - (n + 1 : ℕ) = l) := by
      push_cast
      omega
    simp only [hf, ← h3, ← h4]
    split_ifs <;> ring

theorem tsum_iterate_walkStep_mul_one {ν : ℤ → ℝ} (h : (support ν).Finite) (n : ℕ) :
    ∑' l, walkStep^[n] ν l = ∑' l, ν l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := tsum_walkStep_mul (finite_support_iterate_walkStep h n) 1
    simp only [Pi.one_apply, mul_one, one_add_one_eq_two, div_self (two_ne_zero' ℝ)] at this
    rw [iterate_succ_apply', this, ih]

/-- **The mean square displacement** of the walk after `n` steps is `n`. -/
theorem tsum_sq_mul_iterate_walkStep_single (n : ℕ) :
    ∑' l : ℤ, (l : ℝ) ^ 2 * walkStep^[n] (Pi.single 0 1) l = n := by
  have h0 : (support (Pi.single (0 : ℤ) (1 : ℝ))).Finite :=
    (Set.finite_singleton 0).subset Pi.support_single_subset
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    refine (tsum_congr fun l => ?_).trans tsum_zero
    rw [iterate_zero_apply, Pi.single_apply]
    split_ifs with h
    · simp [h]
    · rw [mul_zero]
  | succ n ih =>
    have hf := finite_support_iterate_walkStep h0 n
    set ν := walkStep^[n] (Pi.single (0 : ℤ) (1 : ℝ)) with hν
    have hs : ∀ f : ℤ → ℝ, Summable fun m => ν m * f m := fun f =>
      summable_of_hasFiniteSupport (hf.subset fun m hm => left_ne_zero_of_mul hm)
    have h1 : ∑' l, ν l = 1 := by
      rw [hν, tsum_iterate_walkStep_mul_one h0, tsum_pi_single]
    have hsq : ∀ m : ℤ, ν m * ((((m + 1 : ℤ) : ℝ) ^ 2 + ((m - 1 : ℤ) : ℝ) ^ 2) / 2)
        = ν m * (m : ℝ) ^ 2 + ν m := by
      intro m
      push_cast
      ring
    have h := tsum_walkStep_mul hf fun m => (m : ℝ) ^ 2
    simp only [hsq] at h
    have hsum : Summable ν := (hs 1).congr fun m => mul_one _
    rw [(hs _).tsum_add hsum, h1] at h
    simp only [mul_comm _ ((_ : ℝ) ^ 2)] at h
    simp only [iterate_succ_apply', ← hν]
    rw [h, ih, Nat.cast_succ]

/-- **The entropy does not decrease**: `-∑ ν log ν` of a nonnegative function with finite support
does not decrease under a step of the walk. -/
theorem entropy_le_entropy_walkStep {ν : ℤ → ℝ} (h : (support ν).Finite) (h0 : ∀ l, 0 ≤ ν l) :
    ∑' l, negMulLog (ν l) ≤ ∑' l, negMulLog (walkStep ν l) := by
  have hfin : ∀ μ : ℤ → ℝ, (support μ).Finite → Summable fun l => negMulLog (μ l) := by
    intro μ hμ
    refine summable_of_hasFiniteSupport (hμ.subset fun l hl h => hl ?_)
    simp only [h, negMulLog_zero]
  have hs := hfin ν h
  have h1 : Summable fun l => negMulLog (ν (l - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hs
  have h2 : Summable fun l => negMulLog (ν (l + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.2 hs
  have e1 : ∑' l, negMulLog (ν (l - 1)) = ∑' l, negMulLog (ν l) :=
    (Equiv.subRight (1 : ℤ)).tsum_eq fun l => negMulLog (ν l)
  have e2 : ∑' l, negMulLog (ν (l + 1)) = ∑' l, negMulLog (ν l) :=
    (Equiv.addRight (1 : ℤ)).tsum_eq fun l => negMulLog (ν l)
  have hle : ∀ l, (negMulLog (ν (l - 1)) + negMulLog (ν (l + 1))) / 2
      ≤ negMulLog (walkStep ν l) := by
    intro l
    have := concaveOn_negMulLog.2 (h0 (l - 1)) (h0 (l + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : walkStep ν l = 1 / 2 * ν (l - 1) + 1 / 2 * ν (l + 1) := by
      rw [walkStep]
      ring
    rw [e]
    linarith
  have h3 := Summable.tsum_le_tsum hle ((h1.add h2).div_const 2)
    (hfin _ (finite_support_walkStep h))
  rw [tsum_div_const, h1.tsum_add h2, e1, e2] at h3
  linarith

/-- The integral over the unit interval of a function glued from two compressed copies. -/
theorem intervalIntegral_ite_halves {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a MeasureTheory.volume 0 1)
    (hb : IntervalIntegrable b MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun y => if y < 1 / 2 then a (2 * y) else b (2 * y - 1))
        MeasureTheory.volume 0 1
      ∧ ∫ y in (0 : ℝ)..1, (if y < 1 / 2 then a (2 * y) else b (2 * y - 1))
        = ((∫ y in (0 : ℝ)..1, a y) + ∫ y in (0 : ℝ)..1, b y) / 2 := by
  set f : ℝ → ℝ := fun y => if y < 1 / 2 then a (2 * y) else b (2 * y - 1) with hf
  have hne : ∀ᵐ y : ℝ, y ≠ 1 / 2 := MeasureTheory.volume.ae_ne _
  have eL : ∀ᵐ y : ℝ, y ∈ Set.uIoc 0 (1 / 2 : ℝ) → a (2 * y) = f y := by
    refine hne.mono fun y hy hmem => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    simp only [hf, lt_of_le_of_ne hmem.2 hy, ite_true]
  have eR : ∀ᵐ y : ℝ, y ∈ Set.uIoc (1 / 2 : ℝ) 1 → b (2 * y - 1) = f y := by
    refine Filter.Eventually.of_forall fun y hmem => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    simp only [hf, not_lt.2 hmem.1.le, ite_false]
  have iL : IntervalIntegrable (fun y => a (2 * y)) MeasureTheory.volume 0 (1 / 2) := by
    have := ha.comp_mul_left (c := 2)
    rwa [zero_div] at this
  have iR : IntervalIntegrable (fun y => b (2 * y - 1)) MeasureTheory.volume (1 / 2) 1 := by
    have := (hb.comp_sub_right 1).comp_mul_left (c := 2)
    rwa [zero_add, one_add_one_eq_two, div_self (two_ne_zero' ℝ)] at this
  have fL : IntervalIntegrable f MeasureTheory.volume 0 (1 / 2) :=
    iL.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 eL)
  have fR : IntervalIntegrable f MeasureTheory.volume (1 / 2) 1 :=
    iR.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 eR)
  refine ⟨fL.trans fR, ?_⟩
  have hL : ∫ y in (0 : ℝ)..1 / 2, a (2 * y) = (∫ y in (0 : ℝ)..1, a y) / 2 := by
    rw [intervalIntegral.integral_comp_mul_left a two_ne_zero, mul_zero,
      mul_one_div_cancel (two_ne_zero' ℝ), smul_eq_mul, inv_mul_eq_div]
  have hR : ∫ y in (1 / 2 : ℝ)..1, b (2 * y - 1) = (∫ y in (0 : ℝ)..1, b y) / 2 := by
    rw [intervalIntegral.integral_comp_mul_sub b two_ne_zero, mul_one_div_cancel (two_ne_zero' ℝ),
      mul_one, sub_self, smul_eq_mul, inv_mul_eq_div]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals fL fR,
    ← intervalIntegral.integral_congr_ae eL, ← intervalIntegral.integral_congr_ae eR, hL, hR,
    add_div]

end PhysicsMath.Mathematics
