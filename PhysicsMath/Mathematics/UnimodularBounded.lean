module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Mathematics.UnimodularRecurrence

/-!
# Bounded solutions of `Ψ n = M Ψ (n+1)` on `ℤ` for a unimodular `2 × 2` matrix

For a complex `2 × 2` matrix `M` with `det M = 1` and real trace `T`, the recurrence has a nonzero
bounded solution on all of `ℤ` exactly if `|T| ≤ 2`. If `|T| > 2`, the powers of `M` are given by
its two real eigenvalues. Pure algebra; no physical assumption is used.

## Main results
- `exists_bounded_ne_zero_iff`: a nonzero bounded solution exists iff `|T| ≤ 2`
- `exists_eigenvalues_of_two_lt`: for `|T| > 2`, real eigenvalues `λ`, `1/λ` with `|λ| > 1`, and
  `(λ - 1/λ) Mⁿ = λⁿ (M - 1/λ) - (1/λ)ⁿ (M - λ)`
- `exists_mul_pow_le_norm_apply_pow`: a linear functional of the powers grows like `|λ|ⁿ`
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.Mathematics

variable {M : Matrix (Fin 2) (Fin 2) ℂ}

/-- `(M - a) (M - b) = 0` for the roots `a`, `b` of the characteristic polynomial. -/
private theorem sub_mul_sub_eq_zero (hd : M.det = 1) {a b : ℂ} (hs : a + b = M.trace)
    (hp : a * b = 1) : (M - a • 1) * (M - b • 1) = 0 := by
  have h := mul_self_add_det_smul_one M
  rw [hd, one_smul] at h
  rw [sub_mul, mul_sub, mul_sub, smul_one_mul, smul_one_mul, mul_smul_comm, mul_one, smul_smul,
    hp, one_smul, eq_sub_of_add_eq h, ← hs, add_smul]
  abel

/-- A matrix with `det M = 1` and real trace `|T| > 2` has two real eigenvalues `l`, `1/l` with
`|l| > 1`. -/
theorem exists_eigenvalues_of_two_lt {T : ℝ} (hT : M.trace = T) (h2 : 2 < |T|) :
    ∃ l : ℝ, 1 < |l| ∧ (l : ℂ) + (l : ℂ)⁻¹ = M.trace := by
  have hsq : 0 ≤ T ^ 2 - 4 := by
    have : (2 : ℝ) ^ 2 < |T| ^ 2 := by
      exact pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
    rw [sq_abs] at this
    linarith
  have key : ∀ l : ℝ, l ^ 2 - T * l + 1 = 0 → l ≠ 0 ∧ (l : ℂ) + (l : ℂ)⁻¹ = M.trace := by
    intro l hl
    have hl0 : l ≠ 0 := by
      rintro rfl
      norm_num at hl
    have : l + l⁻¹ = T := by
      field_simp
      linear_combination hl
    refine ⟨hl0, ?_⟩
    rw [hT, ← this, ofReal_add, ofReal_inv]
  have hs := Real.sq_sqrt hsq
  have hs0 := Real.sqrt_nonneg (T ^ 2 - 4)
  rcases le_or_gt 0 T with h | h
  · refine ⟨(T + √(T ^ 2 - 4)) / 2, ?_, (key _ (by linear_combination hs / 4)).2⟩
    rw [abs_of_nonneg h] at h2
    rw [abs_of_nonneg (by positivity)]
    linarith
  · refine ⟨(T - √(T ^ 2 - 4)) / 2, ?_, (key _ (by linear_combination hs / 4)).2⟩
    rw [abs_of_neg h] at h2
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The powers of a unimodular matrix with eigenvalues `a ≠ b`. -/
theorem sub_smul_pow_eq (hd : M.det = 1) {a b : ℂ} (hs : a + b = M.trace) (hp : a * b = 1)
    (n : ℕ) : (a - b) • M ^ n = a ^ n • (M - b • 1) - b ^ n • (M - a • 1) := by
  have key : ∀ x y : ℂ, x + y = M.trace → x * y = 1 →
      M ^ n * (M - y • 1) = x ^ n • (M - y • 1) := by
    intro x y hs hp
    have h1 : M * (M - y • 1) = x • (M - y • 1) := by
      have h := sub_mul_sub_eq_zero hd hs hp
      rwa [sub_mul, smul_one_mul, sub_eq_zero] at h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, h1, mul_smul_comm, ih, smul_smul, pow_succ']
  have h : M ^ n * ((M - b • 1) - (M - a • 1)) = (a - b) • M ^ n := by
    rw [sub_sub_sub_cancel_left, ← sub_smul, mul_smul_comm, mul_one]
  rw [← h, mul_sub, key a b hs hp, key b a (by rw [add_comm, hs]) (by rw [mul_comm, hp])]

/-- **Exponential growth of a linear entry of the powers**: for eigenvalues `a`, `b` with
`|a| > 1`, a linear functional `F` that does not vanish on `M - b`, the projection to the growing
part, nor on any power of `M` satisfies `c |a|ⁿ ≤ |F (Mⁿ)|` for some `c > 0`. -/
theorem exists_mul_pow_le_norm_apply_pow (hd : M.det = 1) {a b : ℂ} (hs : a + b = M.trace)
    (hp : a * b = 1) (ha : 1 < ‖a‖) (F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hF : F (M - b • 1) ≠ 0) (h0 : ∀ n : ℕ, F (M ^ n) ≠ 0) :
    ∃ c, 0 < c ∧ ∀ n : ℕ, c * ‖a‖ ^ n ≤ ‖F (M ^ n)‖ := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hbn : ‖b‖ = ‖a‖⁻¹ := by rw [eq_inv_of_mul_eq_one_right hp, norm_inv]
  have hab : a - b ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have e : ‖a‖ = ‖a‖⁻¹ := by rw [← hbn, ← h]
    exact (ha.trans (e ▸ inv_lt_one_of_one_lt₀ ha)).false
  have hba : ‖b / a‖ < 1 := by
    rw [norm_div, hbn, div_lt_one han]
    exact (inv_lt_one_of_one_lt₀ ha).trans ha
  set u : ℕ → ℝ := fun n => ‖F (M ^ n)‖ / ‖a‖ ^ n with hu
  have hupos : ∀ n, 0 < u n := fun n => div_pos (norm_pos_iff.2 (h0 n)) (pow_pos han n)
  have e : ∀ n, u n = ‖F (M - b • 1) - (b / a) ^ n * F (M - a • 1)‖ / ‖a - b‖ := by
    intro n
    have h := congrArg F (sub_smul_pow_eq hd hs hp n)
    rw [map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    have h' : F (M - b • 1) - (b / a) ^ n * F (M - a • 1) = (a - b) * F (M ^ n) / a ^ n := by
      rw [h, div_pow]
      field_simp
    rw [h', norm_div, norm_mul, norm_pow, mul_div_assoc,
      mul_div_cancel_left₀ _ (norm_pos_iff.2 hab).ne']
  have hlim : Filter.Tendsto u Filter.atTop (nhds (‖F (M - b • 1)‖ / ‖a - b‖)) := by
    have := ((tendsto_const_nhds (x := F (M - b • 1))).sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hba).mul_const
        (F (M - a • 1)))).norm.div_const ‖a - b‖
    rw [zero_mul, sub_zero] at this
    exact this.congr fun n => (e n).symm
  have hL : 0 < ‖F (M - b • 1)‖ / ‖a - b‖ :=
    div_pos (norm_pos_iff.2 hF) (norm_pos_iff.2 hab)
  obtain ⟨B, hB⟩ := (hlim.inv₀ hL.ne').bddAbove_range
  have hB0 : 0 < B := (inv_pos.2 (hupos 0)).trans_le (hB ⟨0, rfl⟩)
  refine ⟨B⁻¹, inv_pos.2 hB0, fun n => ?_⟩
  exact (le_div_iff₀ (pow_pos han n)).1 (inv_le_of_inv_le₀ (hupos n) (hB ⟨n, rfl⟩))

/-- A bounded sequence `v` on `ℤ` with `v n = l v (n+1)` and `|l| ≠ 1` vanishes. -/
private theorem eq_zero_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : ℤ → E} {l : ℂ} (h : ∀ n, v n = l • v (n + 1)) (hl : ‖l‖ ≠ 1) (hl0 : l ≠ 0)
    {C : ℝ} (hC : ∀ n, ‖v n‖ ≤ C) (n : ℤ) : v n = 0 := by
  have hk : ∀ (m : ℤ) (k : ℕ), v m = l ^ k • v (m + k) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, h (m + k), smul_smul, ← pow_succ, Nat.cast_succ, add_assoc]
  by_contra hn
  have hv : 0 < ‖v n‖ := norm_pos_iff.2 hn
  have hln : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have bound : ∀ r : ℝ, 1 < r → (∀ k : ℕ, r ^ k * ‖v n‖ ≤ C) → False := by
    intro r hr hb
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖v n‖) hr
    rw [div_lt_iff₀ hv] at hk
    exact absurd (hb k) (not_le.2 hk)
  rcases lt_or_gt_of_ne hl with h1 | h1
  · -- `|l| < 1`: going up the solution grows
    refine bound ‖l‖⁻¹ ((one_lt_inv₀ hln).2 h1) fun k => ?_
    have e := congrArg norm (hk n k)
    rw [norm_smul, norm_pow] at e
    rw [e, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hln.ne')]
    exact hC _
  · refine bound ‖l‖ h1 fun k => ?_
    have e := congrArg norm (hk (n - k) k)
    rw [norm_smul, norm_pow, sub_add_cancel] at e
    rw [← e]
    exact hC _

/-- **Bounded solutions**: for `det M = 1` and real trace `T`, the recurrence `Ψ n = M Ψ (n+1)`
on `ℤ` has a nonzero bounded solution exactly if `|T| ≤ 2`. -/
theorem exists_bounded_ne_zero_iff (hd : M.det = 1) {T : ℝ} (hT : M.trace = T) :
    (∃ Ψ : ℤ → Fin 2 → ℂ, (∀ n, Ψ n = M *ᵥ Ψ (n + 1)) ∧ (∃ n, Ψ n ≠ 0) ∧ ∃ C, ∀ n, ‖Ψ n‖ ≤ C)
      ↔ |T| ≤ 2 := by
  constructor
  · rintro ⟨Ψ, hΨ, ⟨n0, hn0⟩, C, hC⟩
    by_contra h2
    obtain ⟨l, hl, hs⟩ := exists_eigenvalues_of_two_lt hT (not_le.1 h2)
    have hl0 : (l : ℂ) ≠ 0 := by
      refine ofReal_ne_zero.2 fun h => ?_
      rw [h, abs_zero] at hl
      linarith
    have hln : ‖(l : ℂ)‖ ≠ 1 := by
      rw [norm_real]
      exact hl.ne'
    have hli : ‖(l : ℂ)⁻¹‖ ≠ 1 := by rwa [norm_inv, Ne, inv_eq_one]
    set a : ℂ := (l : ℂ) with ha
    have hp : a * a⁻¹ = 1 := mul_inv_cancel₀ hl0
    -- first the part `(M - 1/l) Ψ` vanishes
    set N := M - a⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hN
    have hcomm : N * M = M * N := by
      rw [hN, sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one]
    have hMN : M * N = a • N := by
      have h := sub_mul_sub_eq_zero hd hs hp
      rwa [sub_mul, smul_one_mul, sub_eq_zero] at h
    have hrec : ∀ n, N *ᵥ Ψ n = a • (N *ᵥ Ψ (n + 1)) := by
      intro n
      rw [hΨ n, mulVec_mulVec, hcomm, hMN, smul_mulVec]
    have hbound : ∃ C', ∀ n, ‖N *ᵥ Ψ n‖ ≤ C' := by
      refine ⟨‖(toLin' N).toContinuousLinearMap‖ * C, fun n => ?_⟩
      exact ((toLin' N).toContinuousLinearMap.le_opNorm (Ψ n)).trans
        (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
    obtain ⟨C', hC'⟩ := hbound
    have h0 : ∀ n, N *ᵥ Ψ n = 0 := eq_zero_of_bounded (v := fun n => N *ᵥ Ψ n) hrec hln hl0 hC'
    -- then `M Ψ = Ψ / l`
    have hrec' : ∀ n, Ψ n = a⁻¹ • Ψ (n + 1) := by
      intro n
      have h := h0 (n + 1)
      rw [hN, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← hΨ n] at h
      exact h
    exact hn0 (eq_zero_of_bounded hrec' hli (inv_ne_zero hl0) hC n0)
  · intro h2
    -- an eigenvalue of modulus one
    set l : ℂ := (T / 2 : ℝ) + (√(1 - (T / 2) ^ 2) : ℝ) * I with hl
    have h1 : 0 ≤ 1 - (T / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg T) h2 2
      rw [sq_abs] at this
      linarith
    have hs := Real.sq_sqrt h1
    have hln : ‖l‖ = 1 := by
      rw [norm_def, hl, normSq_add_mul_I, hs, add_sub_cancel, Real.sqrt_one]
    have hroot : l ^ 2 - T * l + 1 = 0 := by
      have hs' : ((√(1 - (T / 2) ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (T / 2) ^ 2 := by exact_mod_cast hs
      rw [hl]
      push_cast
      linear_combination ((√(1 - (T / 2) ^ 2) : ℝ) : ℂ) ^ 2 * I_sq - hs'
    have hl0 : l ≠ 0 := by
      intro h
      rw [h, norm_zero] at hln
      exact zero_ne_one hln
    have hdet : (M - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [det_fin_two] at hd ⊢
      rw [trace_fin_two] at hT
      simp
      linear_combination hd + hroot - l * hT
    obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMv
    refine ⟨fun n => l ^ (-n) • v, fun n => ?_, ⟨0, by simpa using hv⟩, ‖v‖, fun n => ?_⟩
    · rw [mulVec_smul, hMv, smul_smul, ← zpow_add_one₀ hl0]
      rw [neg_add, neg_add_cancel_right]
    · rw [norm_smul, norm_zpow, hln, _root_.one_zpow, one_mul]

end PhysicsMath.Mathematics
