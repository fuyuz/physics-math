module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.DalitzTriangle
public import PhysicsMath.Mathematics.RegulatedTwoPole

/-!
# The three energies of two massless and one massive particle by their fractions

At the total `T = e₁ + e₂ + e₃ ≥ μ`, with the third mass `μ` and `xᵢ = 2eᵢ/T`, the triangle of
the energies is `regulatedTriangle (μ²/T²)`. Pure mathematics; no physical assumption is used.

## Main results
- `mem_energyTriangle_fractions_iff`
- `setLIntegral_energyTriangle_fractions`: an integral over the energies of total at most `E`
  as an integral over `T` and the two fractions
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set MeasureTheory
open scoped ENNReal

theorem mem_energyTriangle_fractions_iff {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 0 < T) (hμT : μ ≤ T)
    (x₁ x₂ : ℝ) :
    (T / 2 * x₁, T / 2 * x₂, T - T / 2 * x₁ - T / 2 * x₂) ∈ energyTriangle 0 0 μ ↔
      (x₁, x₂) ∈ regulatedTriangle (μ ^ 2 / T ^ 2) := by
  have h0 : ∀ e : ℝ, 0 ≤ e → shellRadius 0 e = e := fun e he => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq he]
  set β := μ ^ 2 / T ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hμβ : μ ^ 2 = β * T ^ 2 := by rw [hβ]; field_simp
  have hT2 : 0 < T ^ 2 := pow_pos hT 2
  set e₁ := T / 2 * x₁ with he₁
  set e₂ := T / 2 * x₂ with he₂
  set e₃ := T - e₁ - e₂ with he₃
  -- the two inequalities of the triangle, squared
  have d : e₃ ^ 2 - μ ^ 2 - (e₁ - e₂) ^ 2 = T ^ 2 * ((1 - x₁) * (1 - x₂) - β) := by
    rw [hμβ, he₃, he₁, he₂]
    ring
  have s : (e₁ + e₂) ^ 2 - (e₃ ^ 2 - μ ^ 2) = T ^ 2 * (β + 1 - (1 - x₁) - (1 - x₂)) := by
    rw [hμβ, he₃, he₁, he₂]
    ring
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [h0 _ h1, h0 _ h2] at h4 h5
    have hr : shellRadius μ e₃ ^ 2 = e₃ ^ 2 - μ ^ 2 := by
      rw [shellRadius, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hμ h3 2))]
    have hr0 : 0 ≤ shellRadius μ e₃ := sqrt_nonneg _
    have h6 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    have h7 := pow_le_pow_left₀ hr0 h5 2
    rw [hr] at h6 h7
    have hprod : β ≤ (1 - x₁) * (1 - x₂) :=
      sub_nonneg.1 (nonneg_of_mul_nonneg_right (d ▸ sub_nonneg.2 h6) hT2)
    have hsum : (1 - x₁) + (1 - x₂) ≤ 1 + β := by
      have := nonneg_of_mul_nonneg_right (s ▸ sub_nonneg.2 h7) hT2
      linarith
    have he3 : 0 ≤ e₃ := hμ.trans h3
    have hr3 : shellRadius μ e₃ ≤ e₃ := by
      refine (pow_le_pow_iff_left₀ hr0 he3 two_ne_zero).1 ?_
      rw [hr]
      exact sub_le_self _ (sq_nonneg _)
    have hx₁ : x₁ ≤ 1 := by
      have : e₁ ≤ e₂ + e₃ := by linarith [(abs_le.1 h4).2, hr3]
      rw [he₃] at this
      have : T * x₁ ≤ T * 1 := by rw [he₁] at this; linarith
      exact le_of_mul_le_mul_left this hT
    have hx₂ : x₂ ≤ 1 := by
      have : e₂ ≤ e₁ + e₃ := by linarith [(abs_le.1 h4).1, hr3]
      rw [he₃] at this
      have : T * x₂ ≤ T * 1 := by rw [he₂] at this; linarith
      exact le_of_mul_le_mul_left this hT
    exact ⟨hx₁, hx₂, hprod, hsum⟩
  · rintro ⟨hx₁, hx₂, hprod, hsum⟩
    dsimp only at hx₁ hx₂ hprod hsum
    set a := 1 - x₁ with ha
    set b := 1 - x₂ with hb
    have ha0 : 0 ≤ a := sub_nonneg.2 hx₁
    have hb0 : 0 ≤ b := sub_nonneg.2 hx₂
    have hβ1 : β ≤ 1 := by
      rw [hβ, div_le_one hT2]
      exact pow_le_pow_left₀ hμ hμT 2
    have hab : a ≤ 1 ∧ b ≤ 1 := by
      constructor
      · by_contra h
        rw [not_le] at h
        have hbβ : b < β := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) hb0,
          mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hbβ.le)]
      · by_contra h
        rw [not_le] at h
        have haβ : a < β := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) ha0,
          mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 haβ.le)]
    have hx₁0 : 0 ≤ x₁ := by linarith [hab.1]
    have hx₂0 : 0 ≤ x₂ := by linarith [hab.2]
    have h1 : 0 ≤ e₁ := mul_nonneg (by linarith) hx₁0
    have h2 : 0 ≤ e₂ := mul_nonneg (by linarith) hx₂0
    have he3 : e₃ = T / 2 * (a + b) := by rw [he₃, he₁, he₂, ha, hb]; ring
    have h3 : μ ≤ e₃ := by
      refine (pow_le_pow_iff_left₀ hμ (he3 ▸ mul_nonneg (by linarith) (add_nonneg ha0 hb0))
        two_ne_zero).1 ?_
      rw [hμβ, he3, mul_pow, div_pow]
      have : 4 * β ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      nlinarith [mul_le_mul_of_nonneg_left this hT2.le]
    have hr : shellRadius μ e₃ ^ 2 = e₃ ^ 2 - μ ^ 2 := by
      rw [shellRadius, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hμ h3 2))]
    have hr0 : 0 ≤ shellRadius μ e₃ := sqrt_nonneg _
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · dsimp only
      rw [h0 _ h1, h0 _ h2]
      refine abs_le_of_sq_le_sq ?_ hr0
      rw [hr]
      exact sub_nonneg.1 (d ▸ mul_nonneg hT2.le (sub_nonneg.2 hprod))
    · dsimp only
      rw [h0 _ h1, h0 _ h2]
      refine (pow_le_pow_iff_left₀ hr0 (add_nonneg h1 h2) two_ne_zero).1 ?_
      rw [hr]
      exact sub_nonneg.1 (s ▸ mul_nonneg hT2.le (by linarith))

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
