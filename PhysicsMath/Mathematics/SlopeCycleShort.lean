module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# Slope cycles with few bonds

The inequality `Θ ≤ ρ ∑ log (e/p)` for a slope cycle (`SlopeCycleCalculus.lean`) is never sharp,
because no bond stays at the slope `ρ`. The loss is estimated here for every bond. For at most six
bonds, `ρ ≤ 1` and a total angle of at least `2π` this gives `7.2 ≤ ρ ∑ log (e/p)`. Pure
mathematics; no physical assumption is used.

## Main results
- `IsSlopeCycle.angle_add_le`
- `IsSlopeCycle.le_sum_log_of_le_six`
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- `log (25/9) > 1.0214`, from the value of `e`. -/
private theorem lt_log_aux : 1.0214 < log (25 / 9) := by
  have h1 := one_sub_inv_le_log_of_pos (show 0 < 25 / 9 / exp 1 by positivity)
  rw [log_div (by norm_num) (exp_pos 1).ne', log_exp, inv_div] at h1
  have h2 := exp_one_lt_d9
  have h3 : exp 1 / (25 / 9) < 2.7182818286 / (25 / 9) := by gcongr
  norm_num at h3 ⊢
  linarith

/-- The loss on one bond: `ρ log (e/p) - (1 + 4c²/15) φ + s/ρ ≥ -3c²ρ/16`, where `φ` is the angle of
the bond, `s` its logarithmic length and `c² = 1 + ρ²`. -/
private theorem bond_loss {ρ p e : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hpe : p ≤ e) :
    -((1 + ρ ^ 2) * (3 / 16 * ρ)) ≤ ρ * (log e - log p)
      - (1 + 4 / 15 * (1 + ρ ^ 2)) * (arctan (e - ρ) - arctan (p - ρ))
      + 1 / (2 * ρ) * (log (slopeQuad ρ e) - log (slopeQuad ρ p)) := by
  have hc : 0 < 1 + ρ ^ 2 := by positivity
  set H : ℝ → ℝ := fun t => ρ * log t - (1 + 4 / 15 * (1 + ρ ^ 2)) * arctan (t - ρ)
    + 1 / (2 * ρ) * log (slopeQuad ρ t) with hH
  set L : ℝ → ℝ := fun t => (1 + ρ ^ 2) * (4 / 15 * t - (t ^ 2 / 2 - 2 * ρ * t + ρ ^ 2 * log t) / ρ)
    with hL
  have dH : ∀ t, 0 < t → HasDerivAt H ((1 + ρ ^ 2) * ((t - ρ) ^ 2 / (ρ * t) - 4 / 15)
      / slopeQuad ρ t) t := fun t ht => by
    have hQ := slopeQuad_pos ρ t
    refine ((((hasDerivAt_log ht.ne').const_mul ρ).sub
      ((hasDerivAt_arctan_sub ρ t).const_mul _)).add
      ((hasDerivAt_log_slopeQuad ρ t).const_mul _)).congr_deriv ?_
    field_simp
    unfold slopeQuad
    ring
  have dL : ∀ t, 0 < t → HasDerivAt L ((1 + ρ ^ 2) * (4 / 15 - (t - ρ) ^ 2 / (ρ * t))) t :=
    fun t ht => by
    refine ((((hasDerivAt_id t).const_mul (4 / 15)).sub
      ((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).const_mul (2 * ρ))).add
        ((hasDerivAt_log ht.ne').const_mul (ρ ^ 2)) |>.div_const ρ)).const_mul
        (1 + ρ ^ 2)).congr_deriv ?_
    push_cast
    field_simp
    ring
  -- outside of the interval between `3ρ/5` and `5ρ/3` the function `H` increases
  have hout : ∀ t, 0 < t → t ≤ 3 / 5 * ρ ∨ 5 / 3 * ρ ≤ t → 4 / 15 ≤ (t - ρ) ^ 2 / (ρ * t) :=
    fun t ht h => by
    rw [le_div_iff₀ (by positivity)]
    rcases h with h | h <;> nlinarith
  have hin : ∀ t, 3 / 5 * ρ ≤ t → t ≤ 5 / 3 * ρ → (t - ρ) ^ 2 / (ρ * t) ≤ 4 / 15 :=
    fun t h1 h2 => by
    have ht : 0 < t := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have mono : ∀ x y, 0 < x → x ≤ y → (y ≤ 3 / 5 * ρ ∨ 5 / 3 * ρ ≤ x) → H x ≤ H y :=
    fun x y hx hxy h => apply_le_apply_of_hasDerivAt_nonneg hxy
      (fun t ht => dH t (hx.trans_le ht.1)) fun t ht =>
      div_nonneg (mul_nonneg hc.le (sub_nonneg.2 (hout t (hx.trans_le ht.1)
        (h.imp ht.2.trans fun h => h.trans ht.1)))) (slopeQuad_pos ρ t).le
  have monoL : ∀ x y, 3 / 5 * ρ ≤ x → x ≤ y → y ≤ 5 / 3 * ρ → L x ≤ L y :=
    fun x y hx hxy hy => apply_le_apply_of_hasDerivAt_nonneg hxy
      (fun t ht => dL t (by linarith [ht.1])) fun t ht =>
      mul_nonneg hc.le (sub_nonneg.2 (hin t (hx.trans ht.1) (ht.2.trans hy)))
  have monoHL : ∀ x y, 3 / 5 * ρ ≤ x → x ≤ y → y ≤ 5 / 3 * ρ → H x + L x ≤ H y + L y :=
    fun x y hx hxy hy => apply_le_apply_of_hasDerivAt_nonneg (f := fun t => H t + L t) hxy
      (fun t ht => (dH t (by linarith [ht.1])).add (dL t (by linarith [ht.1]))) fun t ht => by
      have h1 := mul_nonneg hc.le (sub_nonneg.2 (hin t (hx.trans ht.1) (ht.2.trans hy)))
      have h2 : 1 ≤ slopeQuad ρ t := le_add_of_nonneg_left (sq_nonneg _)
      have h3 := div_le_self h1 h2
      rw [← neg_sub (4 / 15 : ℝ), mul_neg, neg_div]
      linarith
  have hLL : L (5 / 3 * ρ) - L (3 / 5 * ρ) ≤ (1 + ρ ^ 2) * (3 / 16 * ρ) := by
    have h1 := lt_log_aux
    have h2 : log (5 / 3 * ρ) - log (3 / 5 * ρ) = log (25 / 9) := by
      rw [← log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    have h3 : L (5 / 3 * ρ) - L (3 / 5 * ρ)
        = (1 + ρ ^ 2) * ((272 / 225 - log (25 / 9)) * ρ) := by
      rw [← h2, hL]
      field_simp
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hρ.le) hc.le
    norm_num at h1 ⊢
    linarith
  have key : -((1 + ρ ^ 2) * (3 / 16 * ρ)) ≤ H e - H p := by
    have h0 : 0 ≤ (1 + ρ ^ 2) * (3 / 16 * ρ) := by positivity
    rcases le_total e (3 / 5 * ρ) with h1 | h1
    · linarith [mono p e hp hpe (Or.inl h1)]
    rcases le_total (5 / 3 * ρ) p with h2 | h2
    · linarith [mono p e hp hpe (Or.inr h2)]
    have hab : 3 / 5 * ρ ≤ 5 / 3 * ρ := by linarith
    have h3 : H p ≤ H (max p (3 / 5 * ρ)) := by
      rcases le_total p (3 / 5 * ρ) with h | h
      · rw [max_eq_right h]
        exact mono _ _ hp h (Or.inl le_rfl)
      · rw [max_eq_left h]
    have h4 : H (min e (5 / 3 * ρ)) ≤ H e := by
      rcases le_total e (5 / 3 * ρ) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact mono _ _ (by positivity) h (Or.inr le_rfl)
    have h5 : max p (3 / 5 * ρ) ≤ min e (5 / 3 * ρ) := max_le (le_min hpe h2) (le_min h1 hab)
    have h6 := monoHL _ _ (le_max_right _ _) h5 (min_le_right _ _)
    have h7 := monoL _ _ le_rfl (le_max_right p (3 / 5 * ρ)) (max_le h2 hab)
    have h8 := monoL _ _ (le_min h1 hab) (min_le_right e (5 / 3 * ρ)) le_rfl
    linarith
  refine key.trans_eq ?_
  rw [hH]
  ring

namespace IsSlopeCycle

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

/-- **The loss in the bound for the angle**:
`Θ + (1 + ρ²) (4Θ/15 - 3Nρ/16) ≤ ρ ∑ log (e/p)`. -/
theorem angle_add_le (h : IsSlopeCycle ρ Θ p e w) :
    Θ + (1 + ρ ^ 2) * (4 / 15 * Θ - 3 / 16 * N * ρ) ≤ ρ * ∑ i, log (e i / p i) := by
  have key := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    bond_loss h.rho_pos (h.p_pos i) (h.lt i).le
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_angle,
    h.sum_log, mul_zero, add_zero] at key
  rw [Finset.sum_congr rfl fun i _ => log_div (h.e_pos i).ne' (h.p_pos i).ne']
  linarith

/-- For at most six bonds, `ρ ≤ 1` and a total angle of at least `2π`. -/
theorem le_sum_log_of_le_six (h : IsSlopeCycle ρ Θ p e w) (hN : N ≤ 6) (hΘ : 2 * π ≤ Θ)
    (hρ : ρ ≤ 1) : 7.2 ≤ ρ * ∑ i, log (e i / p i) := by
  refine le_trans ?_ h.angle_add_le
  have h0 := h.rho_pos
  have h1 := pi_gt_d4
  have h2 : (N : ℝ) * ρ ≤ 6 * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) h0.le
  have h3 : 1.67 - 1.125 * ρ ≤ 4 / 15 * Θ - 3 / 16 * N * ρ := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + ρ ^ 2)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) h0.le, sq_nonneg (ρ - 1),
    mul_nonneg (sub_nonneg.2 hρ) (sq_nonneg ρ)]

end IsSlopeCycle

end PhysicsMath.Mathematics
