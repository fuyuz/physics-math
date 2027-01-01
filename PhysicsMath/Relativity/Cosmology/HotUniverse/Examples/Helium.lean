module

public import PhysicsMath.Relativity.Cosmology.HotUniverse.Examples.Neutrons
public import PhysicsMath.Relativity.Cosmology.HotUniverse.Helium
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deuterons form at 0.065 MeV, and about a quarter of the mass becomes helium

With `B_d = 2.2246 MeV`, `m_p = 938.272 MeV`, `η = 6.1·10⁻¹⁰` and `X_p = 0.88`, there are as many
deuterons as free neutrons at a temperature between `0.06` and `0.07 MeV`, thirty times below the
binding energy. With the neutron fraction `X_∞` of the measured numbers (`Examples/Neutrons.lean`),
`τ_n = 879 s` and `180 s ≤ t_d ≤ 300 s` the mass fraction of helium lies between `0.17` and `0.28`
(observed: about `0.245`, a quarter).

## Inputs
The measured `B_d`, `m_p`, `η`, `τ_n`; `X_p`; the time `t_d` at which the deuterons burn to helium,
which is not derived here; for `X_∞` the inputs of `Examples/Neutrons.lean`.

## References
- S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110, 030001
  (2024): the measured numbers; the lifetime of the neutron, `878.4 s` there, is rounded
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Relativity.Cosmology

private theorem deuteronRatio_eq (T : ℝ) (hT : 0 < T) :
    deuteronRatio 6.1e-10 0.88 938.272 2.2246 T
      = zetaThree * (12 / √π * 0.88 * 6.1e-10) * (T / 938.272 * √(T / 938.272))
        * exp (2.2246 / T) := by
  have h : 0 < T / 938.272 := by positivity
  have h32 : (T / 938.272) ^ (3 / 2 : ℝ) = T / 938.272 * √(T / 938.272) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add h, rpow_one, sqrt_eq_rpow]
  rw [deuteronRatio, h32]
  ring

private theorem sqrt_pi_bounds : (1.77 : ℝ) ≤ √π ∧ √π ≤ 1.78 := by
  constructor
  · refine le_sqrt_of_sq_le ?_
    have := pi_gt_d2
    norm_num
    linarith
  · refine (sqrt_le_left (by norm_num)).2 ?_
    have := pi_lt_d2
    norm_num
    linarith

private theorem deuteron_low : 1 < deuteronRatio 6.1e-10 0.88 938.272 2.2246 0.06 := by
  rw [deuteronRatio_eq _ (by norm_num)]
  have hz := zetaThree_mem_Icc.1
  have hs : (0.0079 : ℝ) ≤ √(0.06 / 938.272) := le_sqrt_of_sq_le (by norm_num)
  have hπ : (12 : ℝ) / 1.78 ≤ 12 / √π :=
    div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 pi_pos) sqrt_pi_bounds.2
  have he : (8e15 : ℝ) ≤ exp (2.2246 / 0.06) := by
    have h1 : (37 : ℝ) ≤ 2.2246 / 0.06 := by norm_num
    refine le_trans ?_ (exp_le_exp.2 h1)
    have h : exp 37 = exp 1 ^ 37 := by
      rw [← exp_natCast_mul]
      norm_num
    rw [h]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 37)
  have h1 : 1 * (12 / 1.78 * 0.88 * 6.1e-10) * (0.06 / 938.272 * 0.0079) * 8e15
      ≤ zetaThree * (12 / √π * 0.88 * 6.1e-10) * (0.06 / 938.272 * √(0.06 / 938.272))
        * exp (2.2246 / 0.06) := by
    have := zetaThree_pos
    refine mul_le_mul (mul_le_mul (mul_le_mul hz ?_ (by norm_num) this.le)
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num) (by positivity)) he
      (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by norm_num)
  refine lt_of_lt_of_le ?_ h1
  norm_num

private theorem deuteron_high : deuteronRatio 6.1e-10 0.88 938.272 2.2246 0.07 < 1 := by
  rw [deuteronRatio_eq _ (by norm_num)]
  have hz := zetaThree_mem_Icc.2
  have hs : √(0.07 / 938.272) ≤ 0.0087 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have hπ : 12 / √π ≤ (12 : ℝ) / 1.77 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) sqrt_pi_bounds.1
  have he : exp (2.2246 / 0.07) ≤ 8e13 := by
    have h1 : (2.2246 : ℝ) / 0.07 ≤ 32 := by norm_num
    refine (exp_le_exp.2 h1).trans ?_
    have h : exp 32 = exp 1 ^ 32 := by
      rw [← exp_natCast_mul]
      norm_num
    rw [h]
    exact le_trans (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 32) (by norm_num)
  have h1 : zetaThree * (12 / √π * 0.88 * 6.1e-10) * (0.07 / 938.272 * √(0.07 / 938.272))
        * exp (2.2246 / 0.07)
      ≤ 2 * (12 / 1.77 * 0.88 * 6.1e-10) * (0.07 / 938.272 * 0.0087) * 8e13 := by
    have := zetaThree_pos
    refine mul_le_mul (mul_le_mul (mul_le_mul hz ?_ (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity) (by norm_num)) he
      (exp_pos _).le (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by norm_num)
  refine h1.trans_lt ?_
  norm_num

/-- **There are as many deuterons as neutrons between `0.06` and `0.07 MeV`**: below `2B/3` there is
exactly one such temperature, and it lies there. -/
theorem deuteron_temperature :
    (∃ T ∈ Ioo (0.06 : ℝ) 0.07, deuteronRatio 6.1e-10 0.88 938.272 2.2246 T = 1) ∧
      ∀ T ∈ Ioc (0 : ℝ) (2 * 2.2246 / 3), deuteronRatio 6.1e-10 0.88 938.272 2.2246 T = 1 →
        T ∈ Ioo (0.06 : ℝ) 0.07 := by
  have hanti := strictAntiOn_deuteronRatio (η := 6.1e-10) (X_p := 0.88) (m := 938.272)
    (B := 2.2246) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (0.06 : ℝ) ∈ Ioc (0 : ℝ) (2 * 2.2246 / 3) := ⟨by norm_num, by norm_num⟩
  have h2 : (0.07 : ℝ) ∈ Ioc (0 : ℝ) (2 * 2.2246 / 3) := ⟨by norm_num, by norm_num⟩
  constructor
  · have hc : ContinuousOn (deuteronRatio 6.1e-10 0.88 938.272 2.2246) (Icc 0.06 0.07) := by
      intro T hT
      have hT0 : T ≠ 0 := (lt_of_lt_of_le (by norm_num) hT.1).ne'
      have hm : T / 938.272 ≠ 0 := div_ne_zero hT0 (by norm_num)
      unfold deuteronRatio
      exact ((continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const
        (Or.inl hm))).mul (continuousAt_const.div continuousAt_id hT0).rexp).continuousWithinAt
    exact intermediate_value_Ioo' (by norm_num) hc ⟨deuteron_high, deuteron_low⟩
  · intro T hT h
    exact ⟨(hanti.lt_iff_gt hT h1).1 (h ▸ deuteron_low),
      (hanti.lt_iff_gt h2 hT).1 (h ▸ deuteron_high)⟩

/-- At the temperature of `deuteron_temperature` the binding energy is between `31` and `38` times
the temperature. -/
theorem deuteron_binding_ratio {T : ℝ} (hT : T ∈ Ioo (0.06 : ℝ) 0.07) :
    2.2246 / T ∈ Ioo (31 : ℝ) 38 := by
  have hT0 : 0 < T := lt_trans (by norm_num) hT.1
  obtain ⟨h1, h2⟩ := hT
  exact ⟨by rw [lt_div_iff₀ hT0]; linarith, by rw [div_lt_iff₀ hT0]; linarith⟩

/-- **The mass fraction of helium lies between `0.17` and `0.28`**, for the neutrons that the
measured numbers give. -/
theorem helium_bounds {t_d : ℝ} (ht : t_d ∈ Icc (180 : ℝ) 300) :
    heliumMassFraction (neutronFreezeOut (neutronParameter 879 (hubbleAtThreshold
      (6.582119569e-22 / 1.220890e22 ^ 2) 6.582119569e-22 10.75 1.29333))) t_d 879
      ∈ Ioo (0.17 : ℝ) 0.28 := by
  obtain ⟨hX1, hX2⟩ := neutronFreezeOut_measured_mem
  set X := neutronFreezeOut (neutronParameter 879 (hubbleAtThreshold
    (6.582119569e-22 / 1.220890e22 ^ 2) 6.582119569e-22 10.75 1.29333))
  obtain ⟨ht1, ht2⟩ := ht
  have hlow : (0.7 : ℝ) ≤ exp (-t_d / 879) := by
    have h1 : -(0.342 : ℝ) ≤ -t_d / 879 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    refine le_trans ?_ (exp_le_exp.2 h1)
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    have h := exp_bound' (x := 0.342) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    norm_num
    exact h.trans (by norm_num)
  have hup : exp (-t_d / 879) ≤ 0.82 := by
    have h1 : -t_d / 879 ≤ -(0.2 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    refine (exp_le_exp.2 h1).trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h := quadratic_le_exp_of_nonneg (x := 0.2) (by norm_num)
    exact le_trans (by norm_num) h
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX1.le
  have he := (exp_pos (-t_d / 879)).le
  unfold heliumMassFraction
  constructor
  · have := mul_le_mul (mul_le_mul_of_nonneg_left hX1.le zero_le_two) hlow (by norm_num)
      (by linarith)
    exact lt_of_lt_of_le (by norm_num) this
  · have := mul_le_mul (mul_le_mul_of_nonneg_left hX2.le zero_le_two) hup he (by norm_num)
    exact lt_of_le_of_lt this (by norm_num)

end PhysicsMath.Relativity.Cosmology
