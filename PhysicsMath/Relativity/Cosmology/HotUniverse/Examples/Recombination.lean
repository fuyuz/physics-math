module

public import PhysicsMath.Relativity.Cosmology.HotUniverse.Recombination
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hydrogen recombines at about 3750 K

With `η = 6.1·10⁻¹⁰`, `B = 13.6057 eV` and `m_e = 510999 eV`, half of the atoms are ionized at a
temperature between `0.32` and `0.33 eV`, that is between `3700` and `3830 K`, at a redshift
`1 + z = T/2.7255 K` between `1350` and `1410`. This is forty times below the binding energy,
because there are more than `10⁹` photons for each baryon.

## Inputs
The measured `η`, `B`, `m_e`, `k_B = 8.617333262·10⁻⁵ eV/K` and today's temperature `2.7255 K`.
The equilibrium of `Recombination.lean`; the true ionized fraction stays larger at late times
(Peebles).

## References
- S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110, 030001
  (2024): the measured numbers
- D. J. Fixsen, *The Temperature of the Cosmic Microwave Background*, Astrophys. J. 707, 916 (2009)
- P. J. E. Peebles, *Recombination of the Primeval Plasma*, Astrophys. J. 153, 1 (1968)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Relativity.Cosmology

private theorem exp_half_bounds : (1.625 : ℝ) ≤ exp (1 / 2) ∧ exp (3 / 4) ≤ 2.13 := by
  constructor
  · have h := quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := exp_bound' (x := 3 / 4) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h.trans (by norm_num)

private theorem exp_42_bounds : (1.7e18 : ℝ) ≤ exp 42 ∧ exp 42 ≤ 1.75e18 := by
  have h : exp 42 = exp 1 ^ 42 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [h]
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 42)
  · exact le_trans (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 42) (by norm_num)

private theorem sqrt_ratio_bounds : (1.2 : ℝ) ≤ √π / √2 ∧ √π / √2 ≤ 1.3 := by
  rw [← sqrt_div pi_pos.le]
  constructor
  · refine le_sqrt_of_sq_le ?_
    have := pi_gt_three
    have := pi_gt_d2
    norm_num
    linarith
  · refine (sqrt_le_left (by norm_num)).2 ?_
    have := pi_lt_d2
    norm_num
    linarith

private theorem parameter_eq (T : ℝ) (hT : 0 < T) :
    recombinationParameter 6.1e-10 510999 13.6057 T
      = √π / √2 / (4 * zetaThree) * (1 / 6.1e-10) * (510999 / T * √(510999 / T))
        / exp (13.6057 / T) := by
  have h32 : (510999 / T) ^ (3 / 2 : ℝ) = 510999 / T * √(510999 / T) := by
    have h : 0 < 510999 / T := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add h, rpow_one, sqrt_eq_rpow]
  rw [recombinationParameter, h32, neg_div, exp_neg, one_div]
  ring

private theorem parameter_low : recombinationParameter 6.1e-10 510999 13.6057 0.32 < 1 / 2 := by
  rw [parameter_eq _ (by norm_num)]
  have hz := zetaThree_mem_Icc
  have hs : √(510999 / 0.32) ≤ 1264 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have he : (2.7e18 : ℝ) ≤ exp (13.6057 / 0.32) := by
    have h1 : (42 : ℝ) + 1 / 2 ≤ 13.6057 / 0.32 := by norm_num
    refine le_trans ?_ (exp_le_exp.2 h1)
    rw [exp_add]
    refine le_trans (by norm_num) (mul_le_mul exp_42_bounds.1 exp_half_bounds.1 (by norm_num)
      (exp_pos _).le)
  have h1 : √π / √2 / (4 * zetaThree) ≤ 1.3 / 4 :=
    div_le_div₀ (by norm_num) sqrt_ratio_bounds.2 (by norm_num) (by linarith [hz.1])
  have h2 : √π / √2 / (4 * zetaThree) * (1 / 6.1e-10) * (510999 / 0.32 * √(510999 / 0.32))
      ≤ 1.3 / 4 * (1 / 6.1e-10) * (510999 / 0.32 * 1264) := by
    have := zetaThree_pos
    refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity) (by norm_num)
  rw [div_lt_iff₀ (exp_pos _)]
  refine h2.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left he (by norm_num)))
  norm_num

private theorem parameter_high : 1 / 2 < recombinationParameter 6.1e-10 510999 13.6057 0.33 := by
  rw [parameter_eq _ (by norm_num)]
  have hz := zetaThree_mem_Icc
  have hs : (1244 : ℝ) ≤ √(510999 / 0.33) := le_sqrt_of_sq_le (by norm_num)
  have he : exp (13.6057 / 0.33) ≤ 8.3e17 := by
    have h1 : (13.6057 : ℝ) / 0.33 + 3 / 4 ≤ 42 := by norm_num
    have h2 := (exp_le_exp.2 h1).trans exp_42_bounds.2
    rw [exp_add] at h2
    have h3 : (2.11 : ℝ) ≤ exp (3 / 4) := by
      have h := sum_le_exp_of_nonneg (x := 3 / 4) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact le_trans (by norm_num) h
    have h4 := (mul_le_mul_of_nonneg_left h3 (exp_pos (13.6057 / 0.33)).le).trans h2
    linarith
  have h1 : (1.2 : ℝ) / 8 ≤ √π / √2 / (4 * zetaThree) :=
    div_le_div₀ (by positivity) sqrt_ratio_bounds.1 (by have := zetaThree_pos; positivity)
      (by linarith [hz.2])
  have h2 : 1.2 / 8 * (1 / 6.1e-10) * (510999 / 0.33 * 1244)
      ≤ √π / √2 / (4 * zetaThree) * (1 / 6.1e-10) * (510999 / 0.33 * √(510999 / 0.33)) := by
    have := zetaThree_pos
    refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num) (by positivity)
  rw [lt_div_iff₀ (exp_pos _)]
  refine lt_of_lt_of_le ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_lt ?_) h2
  norm_num

/-- **Half of the hydrogen is ionized at a temperature between `0.32` and `0.33 eV`**: below
`2B/3` there is exactly one temperature with `x = 1/2`, and it lies there. -/
theorem recombination_temperature :
    (∃ T ∈ Ioo (0.32 : ℝ) 0.33, ionizedFraction 6.1e-10 510999 13.6057 T = 1 / 2) ∧
      ∀ T ∈ Ioc (0 : ℝ) (2 * 13.6057 / 3), ionizedFraction 6.1e-10 510999 13.6057 T = 1 / 2 →
        T ∈ Ioo (0.32 : ℝ) 0.33 := by
  have hmono := strictMonoOn_recombinationParameter (η := 6.1e-10) (mₑ := 510999) (B := 13.6057)
    (by norm_num) (by norm_num)
  have h1 : (0.32 : ℝ) ∈ Ioc (0 : ℝ) (2 * 13.6057 / 3) := ⟨by norm_num, by norm_num⟩
  have h2 : (0.33 : ℝ) ∈ Ioc (0 : ℝ) (2 * 13.6057 / 3) := ⟨by norm_num, by norm_num⟩
  constructor
  · have hc : ContinuousOn (recombinationParameter 6.1e-10 510999 13.6057)
        (Icc 0.32 0.33) := by
      intro T hT
      have hT0 : T ≠ 0 := (lt_of_lt_of_le (by norm_num) hT.1).ne'
      have hm : (510999 : ℝ) / T ≠ 0 := div_ne_zero (by norm_num) hT0
      unfold recombinationParameter
      exact ((continuousAt_const.mul ((continuousAt_const.div continuousAt_id hT0).rpow_const
        (Or.inl hm))).mul (continuousAt_const.div continuousAt_id hT0).rexp).continuousWithinAt
    obtain ⟨T, hT, hS⟩ := intermediate_value_Ioo (by norm_num) hc
      ⟨parameter_low, parameter_high⟩
    exact ⟨T, hT, (ionizedFraction_eq_half_iff (by norm_num) (by norm_num)
      (lt_trans (by norm_num) hT.1)).2 hS⟩
  · intro T hT hx
    have hS := (ionizedFraction_eq_half_iff (by norm_num) (by norm_num) hT.1).1 hx
    exact ⟨(hmono.lt_iff_lt h1 hT).1 (hS ▸ parameter_low),
      (hmono.lt_iff_lt hT h2).1 (hS ▸ parameter_high)⟩

/-- In kelvin and as a redshift: a temperature between `0.32` and `0.33 eV` is between `3700` and
`3830 K`, `1 + z` with today's `2.7255 K` lies between `1350` and `1410`, and the binding energy is
between `41` and `43` times larger. -/
theorem recombination_temperature_units {T : ℝ} (hT : T ∈ Ioo (0.32 : ℝ) 0.33) :
    T / 8.617333262e-5 ∈ Ioo (3700 : ℝ) 3830 ∧
      T / 8.617333262e-5 / 2.7255 ∈ Ioo (1350 : ℝ) 1410 ∧ 13.6057 / T ∈ Ioo (41 : ℝ) 43 := by
  have hT0 : 0 < T := lt_trans (by norm_num) hT.1
  obtain ⟨h1, h2⟩ := hT
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    linarith
  · rw [lt_div_iff₀ hT0]
    linarith
  · rw [div_lt_iff₀ hT0]
    linarith

end PhysicsMath.Relativity.Cosmology
