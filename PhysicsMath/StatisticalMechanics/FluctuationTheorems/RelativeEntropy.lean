module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic

/-!
# Relative entropy on a finite set

This file contains no physical assumption.

## Main definitions
- `relEntropy`: `D (p ‖ q) = ∑ pᵢ log (pᵢ / qᵢ)`

## Main results
- `sum_mul_log_div_le`: the log sum inequality
- `relEntropy_nonneg`: `D (p ‖ q) ≥ 0`
- `eq_of_relEntropy_eq_zero`: it vanishes only for equal distributions
- `relEntropy_push_le`: a Markov step does not increase the relative entropy to a positive
  stationary distribution

## References
- T. M. Cover, J. A. Thomas, *Elements of Information Theory*, §2.7, §4.4
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι]

/-- The relative entropy (Kullback–Leibler divergence) `∑ pᵢ log (pᵢ / qᵢ)`. It has its
mathematical meaning only if `qᵢ = 0` implies `pᵢ = 0`; otherwise the true value is infinite, while
in Lean `log 0 = 0`. -/
noncomputable def relEntropy (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * log (p i / q i)

/-- The **log sum inequality** `(∑ a) log (∑ a / ∑ b) ≤ ∑ aᵢ log (aᵢ / bᵢ)`. -/
theorem sum_mul_log_div_le {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, b i = 0 → a i = 0) :
    (∑ i, a i) * log ((∑ i, a i) / ∑ i, b i) ≤ ∑ i, a i * log (a i / b i) := by
  set A := ∑ i, a i with hA
  set B := ∑ i, b i with hB
  rcases (Finset.sum_nonneg fun i _ => ha i : 0 ≤ ∑ i, a i).eq_or_lt with h₀ | hApos
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp h₀.symm
    have h : ∑ i, a i * log (a i / b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [h, hA, ← h₀, zero_mul]
  · have hBpos : 0 < B := by
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hApos.ne'
      exact Finset.sum_pos' (fun i _ => hb i)
        ⟨i, Finset.mem_univ i, (hb i).lt_of_ne' fun h => hi (hab i h)⟩
    have hterm : ∀ i, a i * log (A / B) + (a i - b i * (A / B)) ≤ a i * log (a i / b i) := by
      intro i
      rcases (ha i).eq_or_lt with hi | hi
      · rw [← hi]
        simpa using mul_nonneg (hb i) (div_pos hApos hBpos).le
      have hbi : 0 < b i := (hb i).lt_of_ne' fun h => hi.ne' (hab i h)
      have h := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (mul_pos hbi hApos) (mul_pos hi hBpos))) hi.le
      have hlog : log (b i * A / (a i * B)) = log (A / B) - log (a i / b i) := by
        rw [log_div (mul_pos hbi hApos).ne' (mul_pos hi hBpos).ne', log_mul hbi.ne' hApos.ne',
          log_mul hi.ne' hBpos.ne', log_div hApos.ne' hBpos.ne', log_div hi.ne' hbi.ne']
        ring
      have hfrac : a i * (b i * A / (a i * B) - 1) = b i * (A / B) - a i := by
        have := hi.ne'
        field_simp
      rw [hlog, hfrac, mul_sub] at h
      linarith
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hA,
      ← hB, mul_div_cancel₀ _ hBpos.ne', sub_self, add_zero] at h

/-- The relative entropy of two probability distributions is nonnegative. -/
theorem relEntropy_nonneg {p q : ι → ℝ} (hp : IsDistribution p) (hq : IsDistribution q)
    (hpq : ∀ i, q i = 0 → p i = 0) : 0 ≤ relEntropy p q := by
  have h := sum_mul_log_div_le hp.nonneg hq.nonneg hpq
  rwa [hp.sum_eq_one, hq.sum_eq_one, div_one, log_one, mul_zero] at h

/-- For `q > 0` and two weights of the same total, the relative entropy vanishes only if the
weights are equal. -/
theorem eq_of_relEntropy_eq_zero {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) (h : relEntropy p q = 0) : p = q := by
  have e : ∀ i, q i * InformationTheory.klFun (p i / q i)
      = p i * log (p i / q i) + (q i - p i) := fun i => by
    have := (hq i).ne'
    rw [InformationTheory.klFun]
    field_simp
    ring
  have h0 : ∑ i, q i * InformationTheory.klFun (p i / q i) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hsum, sub_self, add_zero]
    exact h
  funext i
  have hpq : 0 ≤ p i / q i := div_nonneg (hp i) (hq i).le
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hq i).le (InformationTheory.klFun_nonneg (div_nonneg (hp i) (hq i).le))).1 h0 i
    (Finset.mem_univ i)
  have h1 :=
    (InformationTheory.klFun_eq_zero_iff hpq).1 ((mul_eq_zero.1 hi).resolve_left (hq i).ne')
  rwa [div_eq_one_iff_eq (hq i).ne'] at h1

/-- **H-theorem**: a Markov step does not increase the relative entropy to a stationary
distribution `q` whose support contains that of `p`. -/
theorem relEntropy_push_le {p q : ι → ℝ} {M : ι → ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, q i = 0 → p i = 0) (hM : IsTransitionMatrix M)
    (hstat : push q M = q) :
    relEntropy (push p M) q ≤ relEntropy p q := by
  have hstep : ∀ y, push p M y * log (push p M y / q y)
      ≤ ∑ x, p x * M x y * log (p x / q x) := by
    intro y
    have h := sum_mul_log_div_le (a := fun x => p x * M x y) (b := fun x => q x * M x y)
      (fun x => mul_nonneg (hp x) (hM.nonneg x y))
      (fun x => mul_nonneg (hq x) (hM.nonneg x y))
      (fun x hx => by
        rcases mul_eq_zero.mp hx with h | h
        · rw [hpq x h, zero_mul]
        · rw [h, mul_zero])
    have hy : ∑ x, q x * M x y = q y := congrFun hstat y
    rw [hy] at h
    refine h.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    rcases eq_or_ne (M x y) 0 with hx | hx
    · simp [hx]
    · rw [mul_div_mul_right _ _ hx]
  refine (Finset.sum_le_sum fun y _ => hstep y).trans_eq ?_
  rw [Finset.sum_comm, relEntropy]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hM.sum_row, mul_one]

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
