module

public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# The region of the three energies at a given total

The triangle of the energies (`energyTriangle`), described by the total `T = e₁ + e₂ + e₃` and two
of the energies, without masses and with one mass. Pure mathematics; no physical assumption is
used.

## Main results
- `lintegral_total_energy`: the total of the three energies as a variable
- `setLIntegral_energyTriangle_zero`: without masses the region is Dalitz's triangle `eᵢ ≤ T/2`
- `mem_energyTriangle_one_mass_iff`: the bounds with one mass

-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real
open scoped ENNReal

/-- Without masses and at the total `T = a + b + c`, the triangle inequality says that each value
is at most `T/2`. -/
theorem mem_energyTriangle_zero_iff (a b T : ℝ) :
    ((b, a, T - a - b) ∈ energyTriangle 0 0 0) ↔
      (a ∈ Icc 0 (T / 2) ∧ b ∈ Icc (T / 2 - a) (T / 2)) := by
  have h : ∀ x : ℝ, 0 ≤ x → shellRadius 0 x = x := fun x hx => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hx]
  constructor
  · rintro ⟨hb, ha, hc, h1, h2⟩
    have hb' : 0 ≤ b := hb
    have ha' : 0 ≤ a := ha
    have hc' : 0 ≤ T - a - b := hc
    simp only [h b hb', h a ha', h (T - a - b) hc'] at h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨⟨ha', by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨ha, ha'⟩, hb, hb'⟩
    have hb0 : 0 ≤ b := by linarith
    have hc : 0 ≤ T - a - b := by linarith
    refine ⟨hb0, ha, hc, ?_⟩
    simp only [h b hb0, h a ha, h (T - a - b) hc]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- An integral over three energies can be taken over their total `T` and two of them. -/
theorem lintegral_total_energy {G : ℝ × ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G e = ∫⁻ T, ∫⁻ a, ∫⁻ b, G (b, a, T - a - b) := by
  have h1 : ∫⁻ e, G e = ∫⁻ a, ∫⁻ b, ∫⁻ c, G (b, a, c) := by
    have h2 : ∫⁻ e, G e = ∫⁻ b, ∫⁻ a, ∫⁻ c, G (b, a, c) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun b => ?_
      have hm : Measurable fun y : ℝ × ℝ => G (b, y) := hG.comp measurable_prodMk_left
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    rw [h2]
    have h3 : Measurable fun y : (ℝ × ℝ) × ℝ => G (y.1.1, y.1.2, y.2) := hG.comp (by fun_prop)
    exact lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable
  have h4 : ∀ a b : ℝ, ∫⁻ c, G (b, a, c) = ∫⁻ T, G (b, a, T - a - b) := by
    intro a b
    simp only [sub_sub]
    exact (lintegral_sub_right_eq_self (fun c => G (b, a, c)) (a + b)).symm
  have h6 : ∀ a : ℝ, ∫⁻ b, ∫⁻ T, G (b, a, T - a - b) = ∫⁻ T, ∫⁻ b, G (b, a, T - a - b) := by
    intro a
    have hm : Measurable fun y : ℝ × ℝ => G (y.1, a, y.2 - a - y.1) := hG.comp (by fun_prop)
    exact lintegral_lintegral_swap hm.aemeasurable
  have hm : Measurable fun y : (ℝ × ℝ) × ℝ => G (y.2, y.1.1, y.1.2 - y.1.1 - y.2) :=
    hG.comp (by fun_prop)
  rw [h1]
  simp only [h4, h6]
  exact lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable

/-- A region of the energies of total at most `E`, given by intervals for the total `T` and two
of the energies, as an iterated integral. -/
theorem setLIntegral_total_energy {D : Set (ℝ × ℝ × ℝ)} (hD : MeasurableSet D)
    {I : Set ℝ} {J : ℝ → Set ℝ} {K : ℝ → ℝ → Set ℝ} (hI : MeasurableSet I)
    (hJ : ∀ T, MeasurableSet (J T)) (hK : ∀ T a, MeasurableSet (K T a))
    (hmem : ∀ T a b, (b, a, T - a - b) ∈ D ↔ T ∈ I ∧ a ∈ J T ∧ b ∈ K T a)
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e in D, F e = ∫⁻ T in I, ∫⁻ a in J T, ∫⁻ b in K T a, F (b, a, T - a - b) := by
  rw [← lintegral_indicator hD, lintegral_total_energy (hF.indicator hD),
    ← lintegral_indicator hI]
  refine lintegral_congr fun T => ?_
  by_cases hT : T ∈ I
  · rw [indicator_of_mem hT, ← lintegral_indicator (hJ T)]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ J T
    · rw [indicator_of_mem ha, ← lintegral_indicator (hK T a)]
      refine lintegral_congr fun b => ?_
      by_cases hb : b ∈ K T a
      · rw [indicator_of_mem hb, indicator_of_mem ((hmem T a b).2 ⟨hT, ha, hb⟩)]
      · rw [indicator_of_notMem hb]
        exact indicator_of_notMem (fun h => hb ((hmem T a b).1 h).2.2) F
    · rw [indicator_of_notMem ha]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
      exact indicator_of_notMem (fun h => ha ((hmem T a b).1 h).2.1) F
  · rw [indicator_of_notMem hT]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
    exact indicator_of_notMem (fun h => hT ((hmem T a b).1 h).1) F

/-- **Dalitz's triangle**: without masses the integral over the energies of total at most `E` can
be taken over the total `T` and two energies with `a ≤ T/2`, `T/2 - a ≤ b ≤ T/2`. -/
theorem setLIntegral_energyTriangle_zero {E : ℝ} {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e in energyTriangle 0 0 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E}, F e
      = ∫⁻ T in Icc 0 E, ∫⁻ a in Icc 0 (T / 2), ∫⁻ b in Icc (T / 2 - a) (T / 2),
          F (b, a, T - a - b) := by
  refine setLIntegral_total_energy ((measurableSet_energyTriangle 0 0 0).inter
    (measurableSet_le (by fun_prop) measurable_const)) measurableSet_Icc
    (fun _ => measurableSet_Icc) (fun _ _ => measurableSet_Icc) (fun T a b => ?_) hF
  have h : b + a + (T - a - b) = T := by ring
  rw [mem_inter_iff, mem_energyTriangle_zero_iff,
    show (b, a, T - a - b) ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} ↔ T ≤ E by
      rw [mem_ofPred_eq, h]]
  constructor
  · rintro ⟨⟨ha, hb⟩, hE⟩
    exact ⟨⟨by linarith [ha.1, ha.2], hE⟩, ha, hb⟩
  · rintro ⟨hT, ha, hb⟩
    exact ⟨⟨ha, hb⟩, hT.2⟩

/-- With one mass, at the total `T`: `a` runs from `m` to `(T² + m²)/(2T)`, and `b` through an
interval of the length `√(a² - m²)`. -/
theorem mem_energyTriangle_one_mass_iff {m : ℝ} (hm : 0 < m) (a b T : ℝ) :
    ((b, a, T - a - b) ∈ energyTriangle 0 m 0) ↔
      (m ≤ T ∧ a ∈ Icc m ((T ^ 2 + m ^ 2) / (2 * T)) ∧
        b ∈ Icc ((T - a - shellRadius m a) / 2) ((T - a + shellRadius m a) / 2)) := by
  have h : ∀ x : ℝ, 0 ≤ x → shellRadius 0 x = x := fun x hx => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hx]
  set r := shellRadius m a with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : m ≤ a → r ^ 2 = a ^ 2 - m ^ 2 := fun ha => by
    rw [hr, shellRadius, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hm.le ha 2))]
  constructor
  · rintro ⟨hb, ha, hc, h1, h2⟩
    have hb' : 0 ≤ b := hb
    have ha' : m ≤ a := ha
    have hc' : 0 ≤ T - a - b := hc
    simp only [h b hb', h (T - a - b) hc', ← hr] at h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    have hrT : r ≤ T - a := by linarith
    have hT : m ≤ T := by linarith
    have hT0 : 0 < T := hm.trans_le hT
    refine ⟨hT, ⟨ha', ?_⟩, by linarith, by linarith⟩
    rw [le_div_iff₀ (mul_pos two_pos hT0)]
    have h5 := pow_le_pow_left₀ hr0 hrT 2
    rw [hr2 ha'] at h5
    nlinarith
  · rintro ⟨hT, ⟨ha, ha'⟩, hb, hb'⟩
    have hT0 : 0 < T := hm.trans_le hT
    rw [le_div_iff₀ (mul_pos two_pos hT0)] at ha'
    have haT : a ≤ T := by nlinarith
    have hrT : r ≤ T - a := by
      refine (pow_le_pow_iff_left₀ hr0 (sub_nonneg.2 haT) two_ne_zero).1 ?_
      rw [hr2 ha]
      nlinarith
    have hb0 : 0 ≤ b := by linarith
    have hc : 0 ≤ T - a - b := by linarith
    refine ⟨hb0, ha, hc, ?_⟩
    simp only [h b hb0, h (T - a - b) hc, ← hr]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end PhysicsMath.Mathematics
