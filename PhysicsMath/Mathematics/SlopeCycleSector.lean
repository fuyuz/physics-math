module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# The sharp relation between the angle and the affinity of a polygon

For a closed polygon with the slopes of `SlopeCycle.lean`, with `N` corners, the total angle `Θ` and
`A = ∑ log (e i / p i)`, the angle `θ = Θ / 2N` satisfies `0 < θ < π/2` and
`tan θ ≤ ρ tanh (A / 2N)`. Equality holds if all bonds are equal.

On every bond `log (e/p)` is compared with its value for the symmetric bond with the slopes `ρ - τ`
and `ρ + τ`: for a suitable combination `g` of the three functions of the slope whose increments are
the affinity, the angle and the logarithm of the length, the derivative is negative only between
`ρ - τ` and `ρ + τ`, so the increment `g e - g p` is the smallest for these two slopes. Pure
mathematics; no physical assumption is used.

## Main results
- `IsSlopeCycle.angle_pos`, `IsSlopeCycle.angle_lt`: `0 < Θ < N π`
- `IsSlopeCycle.tan_le`: **`tan (Θ / 2N) ≤ ρ tanh (A / 2N)`**
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.Mathematics

/-- **The symmetric bond is the best one**: the sum of `log (e/p)` and multiples of the change of
the length and of the angle is the smallest for the bond with the slopes `ρ - τ` and `ρ + τ`. -/
theorem log_div_ge_of_symmetric {ρ τ p e : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) (hp : 0 < p)
    (hpe : p ≤ e) :
    2 * artanh (τ / ρ) + ρ * ((1 + τ ^ 2) / (ρ ^ 2 - τ ^ 2))
        * (arctan (e - ρ) - arctan (p - ρ) - 2 * arctan τ)
      - (1 + τ ^ 2) / (ρ ^ 2 - τ ^ 2) / 2 * (log (slopeQuad ρ e) - log (slopeQuad ρ p))
      ≤ log (e / p) := by
  have hρ : 0 < ρ := hτ.trans hτρ
  have hd : 0 < ρ ^ 2 - τ ^ 2 := by nlinarith
  set k := (1 + τ ^ 2) / (ρ ^ 2 - τ ^ 2) with hk
  set g : ℝ → ℝ := fun t => log t + k / 2 * log (slopeQuad ρ t) - ρ * k * arctan (t - ρ) with hg
  set g' : ℝ → ℝ := fun t => (1 + k) * ((t - (ρ - τ)) * (t - (ρ + τ))) / (t * slopeQuad ρ t)
    with hg'
  have hk0 : 0 < 1 + k := by positivity
  have hder : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht => by
    refine (((hasDerivAt_log ht.ne').add ((hasDerivAt_log_slopeQuad ρ t).const_mul _)).sub
      ((hasDerivAt_arctan_sub ρ t).const_mul _)).congr_deriv ?_
    have hQ := (slopeQuad_pos ρ t).ne'
    simp only [hg', hk]
    field_simp
    unfold slopeQuad
    ring
  have hup : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∀ t ∈ Set.Icc a b, 0 ≤ (t - (ρ - τ)) * (t - (ρ + τ))) → g a ≤ g b := fun {a b} ha hab h =>
    apply_le_apply_of_hasDerivAt_nonneg hab (fun t ht => hder t (ha.trans_le ht.1)) fun t ht =>
      div_nonneg (mul_nonneg hk0.le (h t ht)) (mul_pos (ha.trans_le ht.1) (slopeQuad_pos ρ t)).le
  have hdown : ∀ {a b : ℝ}, ρ - τ ≤ a → a ≤ b → b ≤ ρ + τ → g b ≤ g a := fun {a b} ha hab hb => by
    have ha0 : 0 < a := (sub_pos.2 hτρ).trans_le ha
    have h1 := apply_le_apply_of_hasDerivAt_nonneg hab
      (fun t ht => (hder t (ha0.trans_le ht.1)).neg) fun t ht => by
        rw [neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk0.le
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2])))
          (mul_pos (ha0.trans_le ht.1) (slopeQuad_pos ρ t)).le
    exact neg_le_neg_iff.1 h1
  have hleft : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ ρ - τ → g a ≤ g b := fun ha hab hb =>
    hup ha hab fun t ht => mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
  have hright : ∀ {a b : ℝ}, ρ + τ ≤ a → a ≤ b → g a ≤ g b := fun ha hab =>
    hup (by linarith) hab fun t ht => mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
  have hmid := hdown le_rfl (by linarith : ρ - τ ≤ ρ + τ) le_rfl
  have key : g (ρ + τ) - g (ρ - τ) ≤ g e - g p := by
    rcases le_total e (ρ - τ) with h1 | h1
    · linarith [hleft hp hpe h1]
    rcases le_total (ρ + τ) p with h2 | h2
    · linarith [hright h2 hpe]
    have h3 : g p ≤ g (ρ - τ) := by
      rcases le_total p (ρ - τ) with h | h
      · exact hleft hp h le_rfl
      · exact hdown le_rfl h h2
    have h4 : g (ρ + τ) ≤ g e := by
      rcases le_total e (ρ + τ) with h | h
      · exact hdown h1 h le_rfl
      · exact hright le_rfl h
    linarith
  have h1 : log (ρ + τ) - log (ρ - τ) = 2 * artanh (τ / ρ) := by
    have h2 : τ / ρ < 1 := (div_lt_one hρ).2 hτρ
    have h3 : 0 < τ / ρ := div_pos hτ hρ
    rw [artanh_eq_half_log ⟨by linarith, h2.le⟩, ← log_div (by linarith) (sub_pos.2 hτρ).ne']
    have h4 : (1 + τ / ρ) / (1 - τ / ρ) = (ρ + τ) / (ρ - τ) := by
      have := (sub_pos.2 hτρ).ne'
      have := (sub_pos.2 h2).ne'
      field_simp
    rw [h4]
    ring
  have h2 : slopeQuad ρ (ρ + τ) = slopeQuad ρ (ρ - τ) := by
    unfold slopeQuad
    ring
  simp only [hg, h2, add_sub_cancel_left, sub_sub_cancel_left, arctan_neg] at key
  rw [log_div (hp.trans_le hpe).ne' hp.ne']
  linarith

namespace IsSlopeCycle

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

theorem angle_pos (h : IsSlopeCycle ρ Θ p e w) : 0 < Θ :=
  h.sum_angle ▸ sum_pos (fun i _ => sub_pos.2 (arctan_strictMono (by linarith [h.lt i])))
    univ_nonempty

/-- Every bond turns by less than `π`. -/
theorem angle_lt (h : IsSlopeCycle ρ Θ p e w) : Θ < N * π := by
  have h1 := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ Finset.univ) =>
    sub_lt_sub (arctan_lt_pi_div_two (e i - ρ)) (neg_pi_div_two_lt_arctan (p i - ρ))
  rw [h.sum_angle, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  linarith

/-- **The sharp relation between the angle and the affinity**: `tan (Θ / 2N) ≤ ρ tanh (A / 2N)`. -/
theorem tan_le (h : IsSlopeCycle ρ Θ p e w) :
    tan (Θ / (2 * N)) ≤ ρ * tanh ((∑ i, log (e i / p i)) / (2 * N)) := by
  have hρ := h.rho_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set θ := Θ / (2 * N) with hθ
  set T := tanh ((∑ i, log (e i / p i)) / (2 * N)) with hT
  have hθ2 : θ < π / 2 := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    linarith [h.angle_lt]
  have hθ1 : 0 < θ := div_pos h.angle_pos (by positivity)
  have hT0 : 0 < T := by
    rw [hT, tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (div_pos (sum_pos (fun i _ => log_pos
      ((one_lt_div (h.p_pos i)).2 (h.lt i))) univ_nonempty) (by positivity))) (cosh_pos _)
  by_contra! hcon
  obtain ⟨τ, h1, h2⟩ := exists_between (lt_min hcon (mul_lt_of_lt_one_right hρ (tanh_lt_one _)))
  have hτ : 0 < τ := (mul_pos hρ hT0).trans h1
  have hτρ : τ < ρ := h2.trans_le (min_le_right _ _)
  have h3 : arctan τ ≤ θ := by
    rw [← arctan_tan (by linarith) hθ2]
    exact arctan_strictMono.monotone (h2.trans_le (min_le_left _ _)).le
  have h4 := sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    log_div_ge_of_symmetric hτ hτρ (h.p_pos i) (h.lt i).le
  rw [sum_sub_distrib, ← mul_sum _ _ ((1 + τ ^ 2) / (ρ ^ 2 - τ ^ 2) / 2), h.sum_log,
    sum_add_distrib, ← mul_sum _ _ (ρ * _), sum_sub_distrib, h.sum_angle, sum_const, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, mul_zero, sub_zero] at h4
  have h5 : 0 ≤ ρ * ((1 + τ ^ 2) / (ρ ^ 2 - τ ^ 2)) * (Θ - N * (2 * arctan τ)) := by
    have h6 : 0 < ρ ^ 2 - τ ^ 2 := by nlinarith
    have h7 : Θ = θ * (2 * N) := by rw [hθ]; field_simp
    refine mul_nonneg (by positivity) ?_
    rw [h7]
    nlinarith
  have h6 : artanh (τ / ρ) ≤ artanh T := by
    rw [hT, artanh_tanh, le_div_iff₀ (by positivity)]
    linarith
  have h7 := (artanh_le_artanh_iff ⟨by linarith [div_pos hτ hρ], (div_lt_one hρ).2 hτρ⟩
    ⟨by linarith, tanh_lt_one _⟩).1 h6
  rw [div_le_iff₀ hρ] at h7
  linarith

end IsSlopeCycle

end PhysicsMath.Mathematics
