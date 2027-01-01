module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.DalitzTriangle
public import PhysicsMath.Mathematics.RegulatedTwoPole

/-!
# The three energies of two massless and one massive particle by their fractions

At the total `T = e₁ + e₂ + e₃ ≥ μ`, with the third mass `μ` and `xᵢ = 2eᵢ/T`, the triangle of
the energies is `regulatedTriangle (μ²/T²)`. Pure mathematics; no physical assumption is used.

## Main results
- `mem_energyTriangle_two_massless_iff`: the triangle inequalities, squared
- `mem_energyTriangle_fractions_iff`: they are the inequalities of `regulatedTriangle`
- `setLIntegral_energyTriangle_fractions`: an integral over the energies of total at most `E`
  as an integral over `T` and the two fractions
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set MeasureTheory
open scoped ENNReal

/-- With two masses zero and the third `μ`, the triangle inequalities for the momenta, squared:
`(a - b)² ≤ c² - μ² ≤ (a + b)²`. -/
theorem mem_energyTriangle_two_massless_iff {μ : ℝ} (hμ : 0 ≤ μ) (a b c : ℝ) :
    (a, b, c) ∈ energyTriangle 0 0 μ ↔
      0 ≤ a ∧ 0 ≤ b ∧ μ ≤ c ∧ (a - b) ^ 2 ≤ c ^ 2 - μ ^ 2 ∧ c ^ 2 - μ ^ 2 ≤ (a + b) ^ 2 := by
  have h0 : ∀ e : ℝ, 0 ≤ e → shellRadius 0 e = e := fun e he => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq he]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hc => ?_
  have hr : 0 ≤ c ^ 2 - μ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hμ hc 2)
  dsimp only
  rw [h0 a ha, h0 b hb, shellRadius, le_sqrt (abs_nonneg _) hr, sq_abs,
    sqrt_le_left (add_nonneg ha hb)]

/-- The energies `T x₁/2`, `T x₂/2` and `T - T x₁/2 - T x₂/2` obey the triangle inequalities
exactly if `(x₁, x₂)` lies in `regulatedTriangle (μ²/T²)`. -/
theorem mem_energyTriangle_fractions_iff {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 0 < T) (hμT : μ ≤ T)
    (x₁ x₂ : ℝ) :
    (T / 2 * x₁, T / 2 * x₂, T - T / 2 * x₁ - T / 2 * x₂) ∈ energyTriangle 0 0 μ ↔
      (x₁, x₂) ∈ regulatedTriangle (μ ^ 2 / T ^ 2) := by
  set β := μ ^ 2 / T ^ 2 with hβ
  have hT2 : 0 < T ^ 2 := pow_pos hT 2
  have hμβ : μ ^ 2 = β * T ^ 2 := by rw [hβ]; field_simp
  set e₁ := T / 2 * x₁ with he₁
  set e₂ := T / 2 * x₂ with he₂
  set e₃ := T - e₁ - e₂ with he₃
  -- the two inequalities of the triangle in the fractions
  have d : (e₁ - e₂) ^ 2 ≤ e₃ ^ 2 - μ ^ 2 ↔ β ≤ (1 - x₁) * (1 - x₂) := by
    have e : e₃ ^ 2 - μ ^ 2 - (e₁ - e₂) ^ 2 = T ^ 2 * ((1 - x₁) * (1 - x₂) - β) := by
      rw [hμβ, he₃, he₁, he₂]
      ring
    rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hT2, sub_nonneg]
  have s : e₃ ^ 2 - μ ^ 2 ≤ (e₁ + e₂) ^ 2 ↔ (1 - x₁) + (1 - x₂) ≤ 1 + β := by
    have e : (e₁ + e₂) ^ 2 - (e₃ ^ 2 - μ ^ 2) = T ^ 2 * (1 + β - ((1 - x₁) + (1 - x₂))) := by
      rw [hμβ, he₃, he₁, he₂]
      ring
    rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hT2, sub_nonneg]
  rw [mem_energyTriangle_two_massless_iff hμ, d, s]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have he3 : 0 ≤ e₃ := hμ.trans h3
    have h6 : |e₁ - e₂| ≤ e₃ :=
      abs_le_of_sq_le_sq ((d.2 h4).trans (sub_le_self _ (sq_nonneg _))) he3
    have hx : ∀ x : ℝ, T / 2 * x ≤ T / 2 → x ≤ 1 := fun x h =>
      le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (half_pos hT)
    exact ⟨hx x₁ (by linarith [(abs_le.1 h6).2]), hx x₂ (by linarith [(abs_le.1 h6).1]), h4, h5⟩
  · intro h
    have hβ1 : β ≤ 1 := (div_le_one hT2).2 (pow_le_pow_left₀ hμ hμT 2)
    obtain ⟨ha, hb⟩ := one_sub_mem_Icc_of_mem_regulatedTriangle hβ1 h
    obtain ⟨-, -, h4, h5⟩ := h
    dsimp only at ha hb h4 h5
    have hβ0 : 0 ≤ β := by positivity
    have h1 : 0 ≤ e₁ := mul_nonneg (half_pos hT).le (by linarith [ha.2])
    have h2 : 0 ≤ e₂ := mul_nonneg (half_pos hT).le (by linarith [hb.2])
    have he3 : e₃ = T / 2 * ((1 - x₁) + (1 - x₂)) := by rw [he₃, he₁, he₂]; ring
    refine ⟨h1, h2, ?_, h4, h5⟩
    refine (pow_le_pow_iff_left₀ hμ (he3 ▸ mul_nonneg (half_pos hT).le
      (add_nonneg (hβ0.trans ha.1) (hβ0.trans hb.1))) two_ne_zero).1 ?_
    have : 4 * β ≤ ((1 - x₁) + (1 - x₂)) ^ 2 := by
      nlinarith [sq_nonneg ((1 - x₁) - (1 - x₂))]
    rw [hμβ, he3]
    nlinarith [mul_le_mul_of_nonneg_left this hT2.le]

/-- The integral over the energies of two massless particles and one of mass `μ` of total at
most `E`, as an integral over the total `T` and the fractions `xᵢ = 2eᵢ/T`. -/
theorem setLIntegral_energyTriangle_fractions {μ E : ℝ} (hμ : 0 ≤ μ) {F : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ e in energyTriangle 0 0 μ ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E}, F e
      = ∫⁻ T in Ioc μ E, ENNReal.ofReal (T ^ 2 / 4)
        * ∫⁻ x in regulatedTriangle (μ ^ 2 / T ^ 2),
          F (T / 2 * x.1, T / 2 * x.2, T - T / 2 * x.1 - T / 2 * x.2) := by
  set D := energyTriangle 0 0 μ ∩ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} with hD
  have hDm : MeasurableSet D := (measurableSet_energyTriangle 0 0 μ).inter
    (measurableSet_le (by fun_prop) measurable_const)
  have hGm : Measurable (D.indicator F) := hF.indicator hDm
  have h1 : ∀ T, ∫⁻ a, ∫⁻ b, D.indicator F (b, a, T - a - b)
      = ∫⁻ e : ℝ × ℝ, D.indicator F (e.1, e.2, T - e.1 - e.2) := by
    intro T
    have hm : Measurable fun e : ℝ × ℝ => D.indicator F (e.1, e.2, T - e.1 - e.2) :=
      hGm.comp (by fun_prop)
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    rw [sub_right_comm]
  have hsum : ∀ T a b : ℝ, b + a + (T - b - a) = T := fun T a b => by ring
  rw [← lintegral_indicator hDm, lintegral_total_energy hGm, ← lintegral_indicator
    measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume μ] with T hT0 hTμ
  rw [h1]
  by_cases hT : T ∈ Ioc μ E
  · rw [indicator_of_mem hT]
    have hTpos : 0 < T := hμ.trans_lt hT.1
    have hT2 : 0 < T / 2 := half_pos hTpos
    have hm : Measurable fun e : ℝ × ℝ => D.indicator F (e.1, e.2, T - e.1 - e.2) :=
      hGm.comp (by fun_prop)
    have hscale : ∫⁻ e : ℝ × ℝ, D.indicator F (e.1, e.2, T - e.1 - e.2)
        = ENNReal.ofReal (T ^ 2 / 4) * ∫⁻ x : ℝ × ℝ,
          D.indicator F (((T / 2) • x).1, ((T / 2) • x).2,
            T - ((T / 2) • x).1 - ((T / 2) • x).2) := by
      rw [← lintegral_map hm (measurable_const_smul (T / 2)),
        Measure.map_addHaar_smul volume hT2.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), Module.finrank_prod, Module.finrank_self,
        abs_inv, abs_of_pos (pow_pos hT2 _)]
      rw [show T ^ 2 / 4 * ((T / 2) ^ (1 + 1))⁻¹ = 1 by
        have := hTpos.ne'
        field_simp
        ring, ENNReal.ofReal_one, one_mul]
    rw [hscale, ← lintegral_indicator (isClosed_regulatedTriangle _).measurableSet]
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hiff : (T / 2 * x.1, T / 2 * x.2, T - T / 2 * x.1 - T / 2 * x.2) ∈ D
        ↔ x ∈ regulatedTriangle (μ ^ 2 / T ^ 2) := by
      have hle : (T / 2 * x.1, T / 2 * x.2, T - T / 2 * x.1 - T / 2 * x.2)
          ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} := by
        rw [mem_ofPred_eq]
        exact (hsum T _ _).trans_le hT.2
      rw [hD, mem_inter_iff, and_iff_left hle, mem_energyTriangle_fractions_iff hμ hTpos hT.1.le]
    by_cases hx : x ∈ regulatedTriangle (μ ^ 2 / T ^ 2)
    · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hiff.1 hx)]
  · rw [indicator_of_notMem hT]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun e => ?_)
    refine indicator_of_notMem (fun h => hT ?_) F
    obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h
    have h5 : e.1 + e.2 + (T - e.1 - e.2) = T := by ring
    have h6 : e.1 + e.2 + (T - e.1 - e.2) ≤ E := h4
    dsimp only at h1 h2 h3
    exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hTμ), by linarith⟩

end PhysicsMath.Mathematics
