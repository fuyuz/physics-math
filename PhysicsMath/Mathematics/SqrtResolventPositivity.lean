module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positivity of the kernel of `(M² - Δ)^{-1/2}`

For nonnegative continuous functions `g, h ≠ 0` with compact support and `M > 0`,

`∫ conj ĝ(ξ) ĥ(ξ) / √(M² + 4π²|ξ|²) dξ > 0`,

also if the supports of `g` and `h` are disjoint: the operator `(M² - Δ)^{-1/2}` is not local.
The proof writes `1/ω = π^{-1/2} ∫₀^∞ s^{-1/2} e^{-sω²} ds` and uses that the heat kernel is
positive.

## Main results
- `integral_exp_mul_fourier_pos`: the heat kernel is positive
- `integral_fourier_div_sqrt_pos`
-/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped InnerProductSpace ComplexConjugate Real

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {g h : E → ℝ}

/-- **The heat kernel is positive**: `∫ e^{-4π²s|ξ|²} conj ĝ ĥ dξ > 0` for `s > 0` and
nonnegative `g, h ≠ 0`. The value is real. -/
theorem integral_exp_mul_fourier_pos (hgc : Continuous g) (hhc : Continuous h)
    (hgs : HasCompactSupport g) (hhs : HasCompactSupport h) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hg0 : g ≠ 0) (hh0 : h ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∫ ξ, (Real.exp (-(4 * π ^ 2 * s) * ‖ξ‖ ^ 2) : ℂ)
      * (conj (𝓕 (fun x => (g x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ) = r := by
  set b : ℝ := 4 * π ^ 2 * s with hb
  have hb0 : 0 < b := by positivity
  set n : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hn
  set K : E × E → ℝ := fun p =>
    g p.1 * h p.2 * ((π / b) ^ n * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) with hK
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hhi : Integrable h := hhc.integrable_of_hasCompactSupport hhs
  have hKc : Continuous K := by
    rw [hK]
    fun_prop
  have hKs : HasCompactSupport K := by
    refine HasCompactSupport.intro (K := tsupport g ×ˢ tsupport h)
      (hgs.isCompact.prod hhs.isCompact) fun p hp => ?_
    rcases not_and_or.1 (mem_prod.not.1 hp) with h1 | h1
    · simp only [hK, image_eq_zero_of_notMem_tsupport h1, zero_mul]
    · simp only [hK, image_eq_zero_of_notMem_tsupport h1, mul_zero, zero_mul]
  refine ⟨∫ p, K p, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 hg0
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hh0
    refine hKc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hKs (fun p => ?_)
      (x := (x, y)) ?_
    · exact mul_nonneg (mul_nonneg (hg _) (hh _)) (mul_nonneg
        (Real.rpow_nonneg (div_nonneg Real.pi_pos.le hb0.le) _) (Real.exp_pos _).le)
    · exact mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero
        (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb0) _).ne' (Real.exp_pos _).ne')
  set F : E → E × E → ℂ := fun ξ p => ((g p.1 * h p.2 : ℝ) : ℂ)
    * Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 2 * π * Complex.I * (⟪p.1 - p.2, ξ⟫_ℝ : ℂ))
    with hF
  have hGauss : Integrable fun ξ : E => Real.exp (-b * ‖ξ‖ ^ 2) := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
      (by simpa using hb0) 0 0).norm
    refine this.congr (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [Complex.norm_exp, zero_mul, add_zero]
    norm_cast
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hGauss.mul_prod (hgi.norm.mul_prod hhi.norm)).mono' ?_ (ae_of_all _ fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def]
      fun_prop
    · have h1 : (-(b : ℂ) * (‖q.1‖ : ℂ) ^ 2
          + 2 * π * Complex.I * (⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℂ)).re = -b * ‖q.1‖ ^ 2 := by
        have e : 2 * (π : ℂ) * Complex.I * (⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℂ)
            = ((2 * π * ⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
        norm_cast
      simp only [hF, Function.uncurry_def, norm_mul, Complex.norm_exp, h1, Complex.norm_real]
      exact le_of_eq (by rw [mul_comm])
  have h1 : ∀ ξ, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ)
      * (conj (𝓕 (fun x => (g x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ) = ∫ p, F ξ p := by
    intro ξ
    have hG : conj (𝓕 (fun x => (g x : ℂ)) ξ)
        = ∫ x, (𝐞 ⟪x, ξ⟫_ℝ : ℂ) * (g x : ℂ) := by
      rw [Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
        ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    have hH : 𝓕 (fun x => (h x : ℂ)) ξ = ∫ y, (𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) * (h y : ℂ) := by
      rw [Real.fourier_eq]
      rfl
    rw [hG, hH, ← integral_prod_mul, ← Measure.volume_eq_prod, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e : Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2
        + 2 * π * Complex.I * (⟪p.1 - p.2, ξ⟫_ℝ : ℂ))
        = (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * (𝐞 ⟪p.1, ξ⟫_ℝ : ℂ) * (𝐞 (-⟪p.2, ξ⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add,
        ← Complex.exp_add, inner_sub_left]
      congr 1
      push_cast
      ring
    simp only [hF, e, Complex.ofReal_mul]
    ring
  have h2 : ∀ p : E × E, ∫ ξ, F ξ p = (K p : ℂ) := by
    intro p
    have h3 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
      (by simpa using hb0) (2 * π * Complex.I) (p.1 - p.2)
    have h4 : (2 * π * Complex.I) ^ 2 * (‖p.1 - p.2‖ : ℂ) ^ 2 / (4 * (b : ℂ))
        = ((-‖p.1 - p.2‖ ^ 2 / (4 * s) : ℝ) : ℂ) := by
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hb]
      push_cast
      field_simp
      rw [Complex.I_sq]
      ring
    have h5 : ((π : ℂ) / (b : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) = (((π / b) ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb0.le), hn]
      push_cast
      rfl
    simp only [hF]
    rw [integral_const_mul, h3, h4, h5, ← Complex.ofReal_exp]
    simp only [hK, Complex.ofReal_mul]
  rw [integral_congr_ae (ae_of_all _ h1), integral_integral_swap hFi,
    integral_congr_ae (ae_of_all _ h2), integral_complex_ofReal]

/-- **The kernel of `(M² - Δ)^{-1/2}` is positive everywhere**:
`∫ conj ĝ ĥ / √(M² + 4π²|ξ|²) dξ` has a positive real part for all nonnegative `g, h ≠ 0`. -/
theorem integral_fourier_div_sqrt_pos (hgc : Continuous g) (hhc : Continuous h)
    (hgs : HasCompactSupport g) (hhs : HasCompactSupport h) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hg0 : g ≠ 0) (hh0 : h ≠ 0) {M : ℝ} (hM : 0 < M)
    (hi : Integrable fun ξ : E =>
      conj (𝓕 (fun x => (g x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ) :
    0 < (∫ ξ : E, conj (𝓕 (fun x => (g x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ
      / (√(M ^ 2 + (2 * π * ‖ξ‖) ^ 2) : ℂ)).re := by
  set P : E → ℂ := fun ξ => conj (𝓕 (fun x => (g x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ with hP
  set ω : E → ℝ := fun ξ => √(M ^ 2 + (2 * π * ‖ξ‖) ^ 2) with hω
  have hω2 : ∀ ξ, ω ξ ^ 2 = M ^ 2 + (2 * π * ‖ξ‖) ^ 2 := fun ξ =>
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hMω : ∀ ξ, M ≤ ω ξ := fun ξ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hω0 : ∀ ξ, 0 < ω ξ := fun ξ => hM.trans_le (hMω ξ)
  set w : ℝ → E → ℝ := fun s ξ => s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(ω ξ ^ 2 * s)) with hw
  have hwint : ∀ ξ, ∫ s in Ioi 0, w s ξ = √π / ω ξ := by
    intro ξ
    rw [hw, Real.integral_rpow_mul_exp_neg_mul_Ioi one_half_pos (pow_pos (hω0 ξ) 2),
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (hω0 ξ).le, one_div_mul_eq_div]
  have hwi : ∀ ξ, IntegrableOn (fun s => w s ξ) (Ioi 0) := fun ξ => by
    refine Integrable.of_integral_ne_zero ?_
    rw [hwint]
    exact (div_pos (Real.sqrt_pos.2 Real.pi_pos) (hω0 ξ)).ne'
  have hw0 : ∀ s ∈ Ioi (0 : ℝ), ∀ ξ, 0 ≤ w s ξ := fun s hs ξ =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  have hnorm : ∀ ξ, ∫ s in Ioi 0, ‖(w s ξ : ℂ) * P ξ‖ = √π / ω ξ * ‖P ξ‖ := by
    intro ξ
    rw [← hwint, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 s hs ξ)]
  have hFi : Integrable (Function.uncurry fun s ξ => (w s ξ : ℂ) * P ξ)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun s ξ => (w s ξ : ℂ) * P ξ)
        ((volume.restrict (Ioi 0)).prod volume) := by
      have h1 : Measurable fun q : ℝ × E => (w q.1 q.2 : ℂ) := by
        simp only [hw, hω]
        fun_prop
      exact h1.aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun ξ => ?_, ?_⟩
    · exact (hwi ξ).ofReal.mul_const (P ξ)
    · refine (hi.norm.const_mul (√π / M)).mono' hm.norm.prod_swap.integral_prod_right'
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      change ∫ s in Ioi 0, ‖(w s ξ : ℂ) * P ξ‖ ≤ √π / M * ‖P ξ‖
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hM (hMω ξ)) (norm_nonneg _)
  -- the two orders of integration
  have h1 : ∫ ξ, ∫ s in Ioi 0, (w s ξ : ℂ) * P ξ = (√π : ℂ) * ∫ ξ, P ξ / (ω ξ : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [integral_mul_const, integral_complex_ofReal, hwint, Complex.ofReal_div]
    ring
  have h2 : ∀ s ∈ Ioi (0 : ℝ), ∃ r : ℝ, 0 < r ∧ ∫ ξ, (w s ξ : ℂ) * P ξ = r := by
    intro s hs
    obtain ⟨r, hr, hr'⟩ := integral_exp_mul_fourier_pos hgc hhc hgs hhs hg hh hg0 hh0 hs
    refine ⟨s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(M ^ 2 * s)) * r,
      mul_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)) hr, ?_⟩
    rw [Complex.ofReal_mul, ← hr', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have e : w s ξ = s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(M ^ 2 * s))
        * Real.exp (-(4 * π ^ 2 * s) * ‖ξ‖ ^ 2) := by
      simp only [hw]
      rw [mul_assoc, ← Real.exp_add, hω2]
      congr 2
      ring
    simp only [e, hP, Complex.ofReal_mul]
    ring
  have h3 : 0 < (∫ s in Ioi 0, ∫ ξ, (w s ξ : ℂ) * P ξ).re := by
    have hI : Integrable (fun s => ∫ ξ, (w s ξ : ℂ) * P ξ) (volume.restrict (Ioi 0)) :=
      hFi.integral_prod_left
    rw [← RCLike.re_to_complex, ← integral_re hI]
    have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < RCLike.re (∫ ξ, (w s ξ : ℂ) * P ξ) := by
      intro s hs
      obtain ⟨r, hr, hr'⟩ := h2 s hs
      rwa [hr']
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hpos s hs).le) hI.re).2 ?_
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun s => RCLike.re (∫ ξ, (w s ξ : ℂ) * P ξ))
        ∩ Ioi 0 := fun s hs => ⟨(hpos s hs).ne', hs⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_integral_swap hFi, h1, Complex.re_ofReal_mul] at h3
  exact pos_of_mul_pos_right h3 (Real.sqrt_nonneg _)

end PhysicsMath.Mathematics
