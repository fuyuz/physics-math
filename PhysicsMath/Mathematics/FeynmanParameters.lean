module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Feynman's parameters

The product of three reciprocals is an integral over the triangle
`y, z ≥ 0`, `y + z ≤ 1` of the third power of the reciprocal of the weighted mean. Pure
mathematics; no physical assumption is used.

## Main definitions
- `unitTriangle`: the set `{(y, z) | y, z ≥ 0, y + z ≤ 1}`

## Main results
- `setIntegral_unitTriangle`: the integral over the triangle as an iterated integral
- `ae_unitTriangle_snd_lt_one`, `integrableOn_inv_one_sub_unitTriangle`: `1/(1-z)` is
  integrable over the triangle
- `integral_sub_two_mul_mul_eq_zero`, `setIntegral_unitTriangle_odd_eq_zero`: the odd part of a
  symmetric integrand vanishes
- `inv_mul_mul_eq_integral_triangle`:
  `1/(abc) = 2 ∫₀¹ dz ∫₀^{1-z} dy ((1-y-z) a + y b + z c)⁻³` for `a`, `b`, `c` in the upper half
  plane

## References
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Complex

/-- The triangle `y, z ≥ 0`, `y + z ≤ 1`; the pairs are `(y, z)`. -/
def unitTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem isCompact_unitTriangle : IsCompact unitTriangle := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨y, z⟩ ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, ⟨by dsimp only at *; linarith, by dsimp only at *; linarith⟩⟩

theorem measurableSet_unitTriangle : MeasurableSet unitTriangle :=
  isCompact_unitTriangle.isClosed.measurableSet

instance : IsFiniteMeasure (volume.restrict unitTriangle) :=
  isFiniteMeasure_restrict.2 isCompact_unitTriangle.measure_lt_top.ne

/-- The integral over the triangle as an iterated integral. -/
theorem setIntegral_unitTriangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : IntegrableOn f unitTriangle) :
    ∫ p in unitTriangle, f p = ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - z), f (y, z) := by
  have hi : Integrable (unitTriangle.indicator f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_unitTriangle).2 hf
  have hsection : ∀ z : ℝ, (∫ y, unitTriangle.indicator f (y, z))
      = (Icc (0 : ℝ) 1).indicator (fun z => ∫ y in (0 : ℝ)..(1 - z), f (y, z)) z := by
    intro z
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · have h1 : (fun y => unitTriangle.indicator f (y, z))
          = (Icc 0 (1 - z)).indicator fun y => f (y, z) := by
        funext y
        have : (y, z) ∈ unitTriangle ↔ y ∈ Icc 0 (1 - z) := by
          simp only [unitTriangle, mem_ofPred_eq, mem_Icc]
          constructor
          · rintro ⟨h1, _, h3⟩
            exact ⟨h1, by linarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, hz.1, by linarith⟩
        by_cases hy : y ∈ Icc 0 (1 - z)
        · rw [indicator_of_mem (this.2 hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun h => hy (this.1 h)), indicator_of_notMem hy]
      rw [indicator_of_mem hz, h1, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (sub_nonneg.2 hz.2)]
    · have h1 : (fun y => unitTriangle.indicator f (y, z)) = fun _ => 0 := by
        funext y
        have h2 : (y, z) ∉ unitTriangle := by
          simp only [unitTriangle, mem_ofPred_eq]
          rintro ⟨h3, h4, h5⟩
          exact hz ⟨h4, by linarith⟩
        exact indicator_of_notMem h2 _
      rw [indicator_of_notMem hz, h1, integral_zero]
  rw [← integral_indicator measurableSet_unitTriangle, Measure.volume_eq_prod,
    integral_prod_symm _ hi]
  simp only [hsection]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Almost every point of the triangle has `z < 1`. -/
theorem ae_unitTriangle_snd_lt_one :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict unitTriangle, p ∈ unitTriangle ∧ p.2 < 1 := by
  have h : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 1)
  filter_upwards [ae_restrict_mem measurableSet_unitTriangle, ae_restrict_of_ae h] with p hp h1
  refine ⟨hp, lt_of_le_of_ne ?_ h1⟩
  obtain ⟨h2, h3, h4⟩ := hp
  linarith

/-- The integral of `(L - 2y) f(y)` over `[0, L]` vanishes if `f` is symmetric about `L/2`. -/
theorem integral_sub_two_mul_mul_eq_zero {L : ℝ} (f : ℝ → ℂ) (hf : ∀ y, f (L - y) = f y) :
    ∫ y in (0 : ℝ)..L, (((L - 2 * y : ℝ)) : ℂ) * f y = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ => (((L - 2 * y : ℝ)) : ℂ) * f y) (a := 0) (b := L) L
  rw [sub_self, sub_zero] at h
  have e : ∀ y : ℝ, (((L - 2 * (L - y) : ℝ)) : ℂ) * f (L - y)
      = -((((L - 2 * y : ℝ)) : ℂ) * f y) := fun y => by
    rw [hf]
    push_cast
    ring
  simp only [e, intervalIntegral.integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- The integral over the triangle of `(1 - 2y - z) f` vanishes if `f` is symmetric under
`y ↦ 1 - z - y`. -/
theorem setIntegral_unitTriangle_odd_eq_zero {f : ℝ × ℝ → ℂ}
    (hf : IntegrableOn (fun p => ((1 - 2 * p.1 - p.2 : ℝ) : ℂ) * f p) unitTriangle)
    (hsym : ∀ y z, f (1 - z - y, z) = f (y, z)) :
    ∫ p in unitTriangle, ((1 - 2 * p.1 - p.2 : ℝ) : ℂ) * f p = 0 := by
  rw [setIntegral_unitTriangle hf]
  refine (intervalIntegral.integral_congr fun z _ => ?_).trans intervalIntegral.integral_zero
  refine (intervalIntegral.integral_congr fun y _ => ?_).trans
    (integral_sub_two_mul_mul_eq_zero (L := 1 - z) (fun y => f (y, z)) fun y => hsym y z)
  simp only [sub_right_comm]

/-- `1/(1 - z)` is integrable over the triangle, since the section at `z` has the length
`1 - z`. -/
theorem integrableOn_inv_one_sub_unitTriangle :
    IntegrableOn (fun p : ℝ × ℝ => (1 - p.2)⁻¹) unitTriangle := by
  set g : ℝ × ℝ → ℝ := unitTriangle.indicator fun p => (1 - p.2)⁻¹ with hg
  have hmeas : Measurable g :=
    Measurable.indicator (by fun_prop) measurableSet_unitTriangle
  have hsec : ∀ z : ℝ, (fun y => g (y, z))
      = (Icc (0 : ℝ) 1).indicator (fun _ => (Icc (0 : ℝ) (1 - z)).indicator
        (fun _ => (1 - z)⁻¹) (0 : ℝ)) z • (fun _ => 0) + fun y =>
          (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z
            * (Icc (0 : ℝ) (1 - z)).indicator (fun _ => (1 - z)⁻¹) y := by
    intro z
    funext y
    have hmem : (y, z) ∈ unitTriangle ↔ z ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) (1 - z) := by
      simp only [unitTriangle, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h2, by linarith⟩, h1, by linarith⟩
      · rintro ⟨⟨h2, _⟩, h1, h3⟩
        exact ⟨h1, h2, by linarith⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_zero, zero_add, hg]
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · by_cases hy : y ∈ Icc (0 : ℝ) (1 - z)
      · rw [indicator_of_mem (hmem.2 ⟨hz, hy⟩), indicator_of_mem hz, indicator_of_mem hy,
          one_mul]
      · rw [indicator_of_notMem (fun h => hy (hmem.1 h).2), indicator_of_notMem hy, mul_zero]
    · rw [indicator_of_notMem (fun h => hz (hmem.1 h).1), indicator_of_notMem hz, zero_mul]
  have hsec' : ∀ z : ℝ, (fun y => g (y, z)) = fun y =>
      (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z
        * (Icc (0 : ℝ) (1 - z)).indicator (fun _ => (1 - z)⁻¹) y := by
    intro z
    rw [hsec z]
    funext y
    simp
  have hi : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · rw [hsec' z]
      exact ((integrableOn_const (C := (1 - z)⁻¹) measure_Icc_lt_top.ne).integrable_indicator
        measurableSet_Icc).const_mul _
    · refine ((integrableOn_const (C := (1 : ℝ)) (measure_Icc_lt_top (a := (0 : ℝ))
        (b := 1)).ne).integrable_indicator measurableSet_Icc).mono'
        hmeas.aestronglyMeasurable.norm.prod_swap.integral_prod_right' (ae_of_all _ fun z => ?_)
      have hn : ∀ y, ‖g (y, z)‖ = g (y, z) := fun y => by
        refine Real.norm_of_nonneg (indicator_nonneg (fun p hp => ?_) _)
        obtain ⟨h1, h2, h3⟩ := hp
        exact inv_nonneg.2 (by linarith)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      simp only [hn]
      rw [hsec' z, integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc, sub_zero, smul_eq_mul]
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hz, one_mul, max_eq_left (sub_nonneg.2 hz.2)]
        exact mul_inv_le_one
      · rw [indicator_of_notMem hz, zero_mul]
  rw [← Measure.volume_eq_prod] at hi
  exact (integrable_indicator_iff measurableSet_unitTriangle).1 hi

/-- A weighted mean of three points of the upper half plane lies in the upper half plane. -/
private theorem im_weighted_pos {a b c : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hc : 0 < c.im)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y + z ≤ 1) :
    0 < (((1 : ℂ) - y - z) * a + y * b + z * c).im := by
  have e : (((1 : ℂ) - y - z) * a + y * b + z * c).im
      = (1 - y - z) * a.im + y * b.im + z * c.im := by
    simp only [add_im, mul_im, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, sub_self,
      zero_mul, add_zero]
  rw [e]
  set k : ℝ := min a.im (min b.im c.im) with hk
  have hk0 : 0 < k := lt_min ha (lt_min hb hc)
  have h1 := mul_le_mul_of_nonneg_left (min_le_left _ _ : k ≤ a.im)
    (show 0 ≤ 1 - y - z by linarith)
  have h2 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) : k ≤ b.im) hy
  have h3 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) : k ≤ c.im) hz
  linarith

/-- `∫₀^L (A + y B)⁻³ dy` when the denominator does not vanish. -/
private theorem integral_inv_cube_add_mul {A B : ℂ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y ∈ Icc (0 : ℝ) L, A + y * B ≠ 0) :
    ∫ y in (0 : ℝ)..L, ((A + y * B)⁻¹) ^ 3
      = L * (A + (A + L * B)) / (2 * A ^ 2 * (A + L * B) ^ 2) := by
  have hA : A ≠ 0 := by
    have := h 0 (left_mem_Icc.2 hL)
    rwa [ofReal_zero, zero_mul, add_zero] at this
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL
  have hderiv : ∀ y ∈ uIcc 0 L,
      HasDerivAt (fun y : ℝ => (y : ℂ) * (A + (A + y * B)) / (2 * A ^ 2 * (A + y * B) ^ 2))
        (((A + y * B)⁻¹) ^ 3) y := by
    intro y hy
    rw [hu] at hy
    have h0 := h y hy
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => A + y * B) B y := by
      simpa using (h1.mul_const B).const_add A
    have h3 := (h1.mul (h2.const_add A)).div ((h2.pow 2).const_mul (2 * A ^ 2))
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hA)) (pow_ne_zero _ h0))
    refine h3.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      one_mul]
    field_simp
    ring
  have hc : ContinuousOn (fun y : ℝ => ((A + y * B)⁻¹) ^ 3) (uIcc 0 L) := by
    rw [hu]
    exact (ContinuousOn.inv₀ (by fun_prop) h).pow 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable,
    ofReal_zero, zero_mul, zero_div, sub_zero]

/-- The integral over `y` of the third power of the combined denominator, with
`A = (1-z) a + z c` and `B = (1-z) b + z c`. -/
private theorem integral_inv_cube_weighted {a b c : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (hc : 0 < c.im) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..(1 - z), (((1 - y - z) * a + y * b + z * c)⁻¹) ^ 3
      = (1 - z) * (((1 - z) * a + z * c) + ((1 - z) * b + z * c))
        / (2 * ((1 - z) * a + z * c) ^ 2 * ((1 - z) * b + z * c) ^ 2) := by
  have hL : (0 : ℝ) ≤ 1 - z := sub_nonneg.2 hz.2
  have e : ∀ y : ℝ, (1 - y - z) * a + y * b + z * c
      = (1 - z) * a + z * c + y * (b - a) := fun y => by ring
  have hne : ∀ y ∈ Icc (0 : ℝ) (1 - z), (1 - z) * a + z * c + y * (b - a) ≠ 0 := by
    intro y hy h
    rw [← e] at h
    have := im_weighted_pos ha hb hc hy.1 hz.1 (by linarith [hy.2])
    rw [h, zero_im] at this
    exact lt_irrefl _ this
  have hend : (1 - z) * a + z * c + ((1 - z : ℝ) : ℂ) * (b - a) = (1 - z) * b + z * c := by
    push_cast
    ring
  simp only [e]
  rw [integral_inv_cube_add_mul hL hne, hend]
  push_cast
  ring

/-- **Feynman's parameters** for three denominators in the upper half plane. -/
theorem inv_mul_mul_eq_integral_triangle {a b c : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (hc : 0 < c.im) :
    (a * b * c)⁻¹ = 2 * ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - z),
      (((1 - y - z) * a + y * b + z * c)⁻¹) ^ 3 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set A : ℝ → ℂ := fun z => (1 - z) * a + z * c with hAdef
  set B : ℝ → ℂ := fun z => (1 - z) * b + z * c with hBdef
  have hne : ∀ d : ℂ, 0 < d.im → ∀ z ∈ Icc (0 : ℝ) 1, (1 - z) * d + z * c ≠ 0 := by
    intro d hd z hz h
    have := im_weighted_pos hd hd hc le_rfl hz.1 (by linarith [hz.2])
    rw [ofReal_zero, sub_zero, zero_mul, add_zero, h, zero_im] at this
    exact lt_irrefl _ this
  have hA : ∀ z ∈ Icc (0 : ℝ) 1, A z ≠ 0 := hne a ha
  have hB : ∀ z ∈ Icc (0 : ℝ) 1, B z ≠ 0 := hne b hb
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => -(1 - (z : ℂ)) ^ 2 / (A z * B z) / (2 * c))
        ((1 - z) * (A z + B z) / (2 * A z ^ 2 * B z ^ 2)) z := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 z := (hasDerivAt_id z).ofReal_comp
    have h2 : HasDerivAt A (c - a) z := by
      refine (((h1.const_sub 1).mul_const a).add (h1.mul_const c)).congr_deriv ?_
      ring
    have h3 : HasDerivAt B (c - b) z := by
      refine (((h1.const_sub 1).mul_const b).add (h1.mul_const c)).congr_deriv ?_
      ring
    have h4 := ((((h1.const_sub 1).pow 2).neg).div (h2.mul h3)
      (mul_ne_zero (hA z hz) (hB z hz))).div_const (2 * c)
    refine h4.congr_deriv ?_
    have eA : A z = (1 - z) * a + z * c := by simp only [hAdef]
    have eB : B z = (1 - z) * b + z * c := by simp only [hBdef]
    have hA0 := hA z hz
    have hB0 := hB z hz
    simp only [Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    field_simp
    rw [eA, eB]
    ring
  have hcont : ContinuousOn (fun z : ℝ => (1 - z) * (A z + B z) / (2 * A z ^ 2 * B z ^ 2))
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (hA z hz)))
      (pow_ne_zero _ (hB z hz))
  have h0 : (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - z),
      (((1 - y - z) * a + y * b + z * c)⁻¹) ^ 3)
        = ∫ z in (0 : ℝ)..1, (1 - z) * (A z + B z) / (2 * A z ^ 2 * B z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    simp only [hAdef, hBdef]
    exact integral_inv_cube_weighted ha hb hc hz
  rw [h0, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have eA0 : A 0 = a := by simp [hAdef]
  have eB0 : B 0 = b := by simp [hBdef]
  simp only [ofReal_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, ofReal_zero, sub_zero, one_pow, eA0, eB0, zero_sub]
  field_simp

end PhysicsMath.Mathematics
