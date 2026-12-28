module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance

/-!
# The Qi–Wu–Zhang model: gap and trivial phases

The Hamiltonian, the values of `m` at which the gap closes, and the vanishing of the Chern number
for `|m| > 2`. See `QiWuZhang.lean`.
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang

open Matrix Set Complex
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate Topology

/-- `d(k) = (sin k₁, sin k₂, m - cos k₁ - cos k₂)`. -/
noncomputable def d (m : ℝ) (k : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin k.1, Real.sin k.2, m - Real.cos k.1 - Real.cos k.2]

/-- `d(k) = 0` needs `sin k₁ = sin k₂ = 0` and `m = cos k₁ + cos k₂`. -/
theorem d_eq_zero_iff (m : ℝ) (k : ℝ × ℝ) :
    d m k = 0 ↔ Real.sin k.1 = 0 ∧ Real.sin k.2 = 0 ∧ m = Real.cos k.1 + Real.cos k.2 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [d] at h0 h1 h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [d, h0, h1, h2]

/-- **The gap closes exactly for `m ∈ {-2, 0, 2}`.** -/
theorem exists_gap_closing_iff (m : ℝ) : (∃ k, d m k = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2, h3⟩ := (d_eq_zero_iff m k).1 hk
    have hc : ∀ x, Real.sin x = 0 → Real.cos x = 1 ∨ Real.cos x = -1 := fun x hx => by
      have := Real.sin_sq_add_cos_sq x
      rw [hx] at this
      exact sq_eq_one_iff.1 (by linarith)
    rcases hc _ h1 with a | a <;> rcases hc _ h2 with b | b <;> rw [a, b] at h3 <;>
      norm_num at h3 <;> simp [h3]
  · rintro (h | h | h)
    · exact ⟨(π, π), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩
    · exact ⟨(π, 0), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩
    · exact ⟨(0, 0), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩

/-- The model is a gapped two-band model for `m ∉ {-2, 0, 2}`. -/
theorem isGapped {m : ℝ} (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) : IsGappedTwoBand (d m) where
  smooth i := by
    fin_cases i
    · exact Real.contDiff_sin.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_snd
    · exact (contDiff_const.sub (Real.contDiff_cos.comp contDiff_fst)).sub
        (Real.contDiff_cos.comp contDiff_snd)
  ne_zero k hk := by
    rcases (exists_gap_closing_iff m).1 ⟨k, hk⟩ with h | h | h
    exacts [h1 h, h2 h, h3 h]
  periodic_fst k := by simp [d]
  periodic_snd k := by simp [d]

theorem dNorm_sq_eq (m : ℝ) (k : ℝ × ℝ) : dNorm (d m) k ^ 2
    = Real.sin k.1 ^ 2 + Real.sin k.2 ^ 2 + (m - Real.cos k.1 - Real.cos k.2) ^ 2 := by
  rw [IsGappedTwoBand.dNorm_sq, Fin.sum_univ_three]
  simp [d]

theorem abs_third_le_dNorm (m : ℝ) (k : ℝ × ℝ) : |d m k 2| ≤ dNorm (d m) k := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [dNorm_sq_eq]
  simp only [d, cons_val]
  nlinarith [sq_nonneg (Real.sin k.1), sq_nonneg (Real.sin k.2)]

/-- **`C = 0` for `m > 2`.** -/
theorem chernNumber_of_two_lt {m : ℝ} (h : 2 < m) : chernNumber (lowerBand (d m)) = 0 := by
  have hd := isGapped (m := m) (by linarith) (by linarith) h.ne'
  refine hd.chernNumber_eq_zero_of_north fun k => ?_
  have h2 : 0 < d m k 2 := by
    simp only [d, cons_val]
    linarith [Real.cos_le_one k.1, Real.cos_le_one k.2]
  linarith [hd.dNorm_pos k]

/-- **`C = 0` for `m < -2`.** -/
theorem chernNumber_of_lt_neg_two {m : ℝ} (h : m < -2) : chernNumber (lowerBand (d m)) = 0 := by
  have hd := isGapped (m := m) h.ne (by linarith) (by linarith)
  refine hd.chernNumber_eq_zero_of_south fun k => ?_
  have h2 : d m k 2 < 0 := by
    simp only [d, cons_val]
    linarith [Real.neg_one_le_cos k.1, Real.neg_one_le_cos k.2]
  linarith [hd.dNorm_pos k]

end PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang
