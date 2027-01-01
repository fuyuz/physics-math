module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Non-reciprocal alignment of two order parameters

Two complex order parameters (for two species of self-propelled particles, the mean directions of
motion),

`z_a' = (μ_a - |z_a|²) z_a + j_ab z_b`,  `z_b' = (μ_b - |z_b|²) z_b + j_ba z_a`,

with real `μ` and couplings `j`. If `j_ab ≠ j_ba` the action of one on the other is not returned.
For `j_ab j_ba < 0` (one wants to align, the other to anti-align) there are states that **rotate for
ever**, `z_a = r_a e^{iΩt}`, `z_b = r_b e^{i(Ωt + θ)}`. They come in mirror images `±Ω`: which
sense of rotation is realized breaks the symmetry. Where they meet the static aligned or opposed
states, the linearization has an exceptional point.

## Physical assumptions
The amplitude equations are an input that describes the system (Fruchart et al. 2021), with real
coefficients and without noise.

## Main results
- `isAlignmentMotion_rotating_iff`, `rotating_iff`: the algebraic equations of a rotating state
- `rotating_requires`, `rotating_frequency`: **rotation needs `j_ab j_ba < 0`**, then
  `r_a² = j_ab (μ_a + μ_b)/(j_ab - j_ba)`, `r_b² = -j_ba (μ_a + μ_b)/(j_ab - j_ba)` and
  `Ω² = -j_ab j_ba - (r_a² - μ_a)²`
- `exists_rotating_iff`: **rotating states exist iff `j_ab j_ba < 0`, `μ_a + μ_b > 0` and
  `(j_ab μ_b + j_ba μ_a)² < -j_ab j_ba (j_ab - j_ba)²`**, and then in both senses
- `static_symmetric`: for `j_ab = j_ba = j` the aligned and the opposed static state
- `exceptional_line`: **on the line `(j_ab μ_b + j_ba μ_a)² = -j_ab j_ba (j_ab - j_ba)²` there is a
  static state, aligned or opposed, whose linearization in the phases is a nilpotent matrix `≠ 0`**

## Not covered
Stability of the rotating and the static states, the spatially extended theory and fluctuations.

## References
- M. Fruchart, R. Hanai, P. B. Littlewood, V. Vitelli, *Non-reciprocal phase transitions*,
  Nature **592**, 363 (2021)
-/

@[expose] public section

open Real Complex Matrix

namespace PhysicsMath.SoftMatter.OddMatter

/-- The right-hand side `(μ - |z|²) z + j w` of one order parameter `z` that couples to `w`. -/
noncomputable def alignmentRate (μ j : ℝ) (z w : ℂ) : ℂ := ((μ - normSq z : ℝ) : ℂ) * z + j * w

/-- A motion of the two order parameters. -/
structure IsAlignmentMotion (μa μb jab jba : ℝ) (za zb : ℝ → ℂ) : Prop where
  eq_a : ∀ t, HasDerivAt za (alignmentRate μa jab (za t) (zb t)) t
  eq_b : ∀ t, HasDerivAt zb (alignmentRate μb jba (zb t) (za t)) t

variable {μa μb jab jba ra rb Ω θ : ℝ}

/-- The rotating state `z = r e^{i(Ωt + θ)}`. -/
noncomputable def rotatingState (r Ω θ : ℝ) : ℝ → ℂ := fun t => r * cexp ((Ω * t + θ : ℝ) * I)

private theorem hasDerivAt_rotatingState (r Ω θ t : ℝ) :
    HasDerivAt (rotatingState r Ω θ) (rotatingState r Ω θ t * (Ω * I)) t := by
  have h : HasDerivAt (fun s : ℝ => ((Ω * s + θ : ℝ) : ℂ) * I) (Ω * I) t := by
    have := (((hasDerivAt_id t).const_mul Ω).add_const θ).ofReal_comp.mul_const I
    simpa using this
  refine (h.cexp.const_mul (r : ℂ)).congr_deriv ?_
  rw [rotatingState]
  ring

private theorem normSq_rotatingState (r Ω θ t : ℝ) : normSq (rotatingState r Ω θ t) = r ^ 2 := by
  rw [rotatingState, map_mul, normSq_ofReal, normSq_eq_norm_sq (cexp _), norm_exp_ofReal_mul_I]
  ring

private theorem complex_eq_zero_iff (μ j r r' Ω θ : ℝ) :
    ((μ - r ^ 2 : ℝ) : ℂ) * r + j * (r' * cexp (θ * I)) = r * (Ω * I)
      ↔ (μ - r ^ 2) * r + j * r' * Real.cos θ = 0 ∧ j * r' * Real.sin θ = Ω * r := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.ext_iff]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_mul, zero_add, sub_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **The equations of a rotating state** `z_a = r_a e^{iΩt}`, `z_b = r_b e^{i(Ωt + θ)}`. -/
theorem isAlignmentMotion_rotating_iff :
    IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
      ↔ ((μa - ra ^ 2) * ra + jab * rb * Real.cos θ = 0 ∧ jab * rb * Real.sin θ = Ω * ra)
        ∧ ((μb - rb ^ 2) * rb + jba * ra * Real.cos θ = 0
          ∧ -(jba * ra * Real.sin θ) = Ω * rb) := by
  have hb : ∀ t, rotatingState rb Ω θ t
      = rotatingState rb Ω 0 t * cexp (θ * I) := by
    intro t
    rw [rotatingState, rotatingState, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have ha : ∀ t, rotatingState ra Ω 0 t * cexp (θ * I) = rotatingState ra Ω θ t := by
    intro t
    rw [rotatingState, rotatingState, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h0 : ∀ r t, rotatingState r Ω 0 t = r * cexp (Ω * t * I) := by
    intro r t
    rw [rotatingState]
    push_cast
    ring_nf
  have hθ : ∀ r t, rotatingState r Ω θ t = r * cexp (Ω * t * I) * cexp (θ * I) := by
    intro r t
    rw [mul_assoc, ← Complex.exp_add, rotatingState]
    push_cast
    ring_nf
  -- both sides of each equation carry the common phase `e^{iΩt}`
  have ea : ∀ t, alignmentRate μa jab (rotatingState ra Ω 0 t) (rotatingState rb Ω θ t)
        = rotatingState ra Ω 0 t * (Ω * I)
      ↔ ((μa - ra ^ 2 : ℝ) : ℂ) * ra + jab * (rb * cexp (θ * I)) = ra * (Ω * I) := by
    intro t
    rw [alignmentRate, normSq_rotatingState, hθ, h0]
    refine Iff.trans ?_ (mul_left_inj' (Complex.exp_ne_zero (Ω * t * I)))
    constructor <;> intro h <;> linear_combination h
  have eb : ∀ t, alignmentRate μb jba (rotatingState rb Ω θ t) (rotatingState ra Ω 0 t)
        = rotatingState rb Ω θ t * (Ω * I)
      ↔ ((μb - rb ^ 2 : ℝ) : ℂ) * rb + jba * (ra * cexp ((-θ : ℝ) * I)) = rb * (Ω * I) := by
    intro t
    have hinv : cexp ((-θ : ℝ) * I) * cexp (θ * I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      rw [neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [alignmentRate, normSq_rotatingState, hθ, h0]
    refine Iff.trans ?_ (mul_left_inj' (mul_ne_zero (Complex.exp_ne_zero (Ω * t * I))
      (Complex.exp_ne_zero (θ * I))))
    constructor
    · intro h
      linear_combination h + (jba : ℂ) * ra * cexp (Ω * t * I) * hinv
    · intro h
      linear_combination h - (jba : ℂ) * ra * cexp (Ω * t * I) * hinv
  have key : IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
      ↔ ((μa - ra ^ 2 : ℝ) : ℂ) * ra + jab * (rb * cexp (θ * I)) = ra * (Ω * I)
        ∧ ((μb - rb ^ 2 : ℝ) : ℂ) * rb + jba * (ra * cexp ((-θ : ℝ) * I)) = rb * (Ω * I) := by
    constructor
    · intro h
      exact ⟨(ea 0).1 ((h.eq_a 0).unique (hasDerivAt_rotatingState _ _ _ _)),
        (eb 0).1 ((h.eq_b 0).unique (hasDerivAt_rotatingState _ _ _ _))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun t => ?_, fun t => ?_⟩
      · rw [(ea t).2 h1]
        exact hasDerivAt_rotatingState _ _ _ _
      · rw [(eb t).2 h2]
        exact hasDerivAt_rotatingState _ _ _ _
  rw [key, complex_eq_zero_iff, complex_eq_zero_iff, Real.cos_neg, Real.sin_neg, mul_neg]

/-- For positive amplitudes and `Ω ≠ 0`, the four equations of a rotating state in solved form. -/
theorem rotating_iff (hra : 0 < ra) (hrb : 0 < rb) (hΩ : Ω ≠ 0) :
    IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
      ↔ jab * jba < 0 ∧ ra ^ 2 * (jab - jba) = jab * (μa + μb)
        ∧ rb ^ 2 * (jab - jba) = -jba * (μa + μb)
        ∧ jab * rb * Real.cos θ = (ra ^ 2 - μa) * ra ∧ Ω * ra = jab * rb * Real.sin θ := by
  rw [isAlignmentMotion_rotating_iff]
  constructor
  · rintro ⟨⟨r1, i1⟩, r2, i2⟩
    have hs : Real.sin θ ≠ 0 := by
      intro h
      rw [h, mul_zero] at i1
      exact mul_ne_zero hΩ hra.ne' i1.symm
    have hjab : jab ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul] at i1
      exact mul_ne_zero hΩ hra.ne' i1.symm
    have hjba : jba ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul, neg_zero] at i2
      exact mul_ne_zero hΩ hrb.ne' i2.symm
    have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
      have h : Real.sin θ * (jab * rb ^ 2 + jba * ra ^ 2) = 0 := by
        linear_combination rb * i1 - ra * i2
      have := (mul_eq_zero.1 h).resolve_left hs
      linear_combination this
    have hprod : jab * jba < 0 := by
      have h : jab * jba * rb ^ 2 = -(jba ^ 2 * ra ^ 2) := by linear_combination jba * hratio
      have hneg : jab * jba * rb ^ 2 < 0 := by
        rw [h, neg_lt_zero]
        positivity
      exact neg_of_mul_neg_left hneg (sq_nonneg rb)
    -- the two real parts add up to `ra² + rb² = μa + μb`
    have hsum : ra ^ 2 + rb ^ 2 = μa + μb := by
      have h : jab * rb ^ 2 * (ra ^ 2 + rb ^ 2 - (μa + μb)) = 0 := by
        have e1 : jab * rb * Real.cos θ = (ra ^ 2 - μa) * ra := by linear_combination r1
        have e2 : (μb - rb ^ 2) * rb ^ 2 + jba * ra * rb * Real.cos θ = 0 := by
          linear_combination rb * r2
        have e3 : jab * rb ^ 2 * (μb - rb ^ 2) + jba * ra ^ 2 * ((ra ^ 2 - μa)) * jab / jab = 0
            := by
          rw [mul_div_cancel_right₀ _ hjab]
          linear_combination jab * e2 - jba * ra * e1
        rw [mul_div_cancel_right₀ _ hjab] at e3
        linear_combination -e3 + (ra ^ 2 - μa) * hratio
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjab (pow_ne_zero 2 hrb.ne'))
      linarith
    refine ⟨hprod, by linear_combination jab * hsum - hratio,
      by linear_combination -jba * hsum + hratio, by linear_combination r1, i1.symm⟩
  · rintro ⟨hprod, ha, hb, hc, hs⟩
    have hj : jab - jba ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hprod
      exact absurd hprod (not_lt.2 (mul_self_nonneg jba))
    have hjab : jab ≠ 0 := left_ne_zero_of_mul hprod.ne
    have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
      refine mul_right_cancel₀ hj ?_
      linear_combination jab * hb + jba * ha
    have hsum : ra ^ 2 + rb ^ 2 = μa + μb := by
      refine mul_right_cancel₀ hj ?_
      linear_combination ha + hb
    refine ⟨⟨by linear_combination hc, hs.symm⟩, ?_, ?_⟩
    · have h : jab * rb * ((μb - rb ^ 2) * rb + jba * ra * Real.cos θ) = 0 := by
        linear_combination jba * ra * hc + (μb - rb ^ 2) * hratio + jba * ra ^ 2 * hsum
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjab hrb.ne')
    · have h : jab * rb * (-(jba * ra * Real.sin θ) - Ω * rb) = 0 := by
        have hs' : jab * rb * (Ω * rb) = jab * rb ^ 2 * (jab * rb * Real.sin θ) / ra := by
          rw [eq_div_iff hra.ne']
          linear_combination jab * rb ^ 2 * hs
        have hs'' : jab * rb ^ 2 * (jab * rb * Real.sin θ) / ra
            = -(jab * rb * (jba * ra * Real.sin θ)) := by
          rw [hratio, div_eq_iff hra.ne']
          ring
        linear_combination -hs' - hs''
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjab hrb.ne')
      linear_combination this

/-- **Rotation needs `j_ab j_ba < 0`**, and `μ_a + μ_b > 0`. -/
theorem rotating_requires (hra : 0 < ra) (hrb : 0 < rb) (hΩ : Ω ≠ 0)
    (h : IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)) :
    jab * jba < 0 ∧ 0 < μa + μb := by
  obtain ⟨hp, ha, hb, -, -⟩ := (rotating_iff hra hrb hΩ).1 h
  refine ⟨hp, ?_⟩
  have hsum : (ra ^ 2 + rb ^ 2 - (μa + μb)) * (jab - jba) = 0 := by linear_combination ha + hb
  have hj : jab - jba ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hp
    exact absurd hp (not_lt.2 (mul_self_nonneg jba))
  have := (mul_eq_zero.1 hsum).resolve_right hj
  have : 0 < ra ^ 2 + rb ^ 2 := by positivity
  linarith

/-- The frequency of a rotating state: `Ω² = -j_ab j_ba - (r_a² - μ_a)²`. -/
theorem rotating_frequency (hra : 0 < ra) (hrb : 0 < rb) (hΩ : Ω ≠ 0)
    (h : IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)) :
    Ω ^ 2 = -(jab * jba) - (ra ^ 2 - μa) ^ 2 := by
  obtain ⟨hp, ha, hb, hc, hs⟩ := (rotating_iff hra hrb hΩ).1 h
  have hj : jab - jba ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hp
    exact absurd hp (not_lt.2 (mul_self_nonneg jba))
  have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
    refine mul_right_cancel₀ hj ?_
    linear_combination jab * hb + jba * ha
  have h2 : ra ^ 2 * (Ω ^ 2 + (ra ^ 2 - μa) ^ 2 + jab * jba) = 0 := by
    linear_combination (Ω * ra + jab * rb * Real.sin θ) * hs
      - ((ra ^ 2 - μa) * ra + jab * rb * Real.cos θ) * hc
      + (jab * rb) ^ 2 * Real.sin_sq_add_cos_sq θ + jab * hratio
  have := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hra.ne')
  linear_combination this

/-- **Existence of rotating states**: there are positive amplitudes, a phase shift and a frequency
`Ω ≠ 0` iff `j_ab j_ba < 0`, `μ_a + μ_b > 0` and
`(j_ab μ_b + j_ba μ_a)² < -j_ab j_ba (j_ab - j_ba)²`. Then there is a pair of mirror images with
`±Ω`. -/
theorem exists_rotating_iff :
    (∃ ra rb Ω θ : ℝ, 0 < ra ∧ 0 < rb ∧ Ω ≠ 0 ∧
        IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
        ∧ IsAlignmentMotion μa μb jab jba (rotatingState ra (-Ω) 0) (rotatingState rb (-Ω) (-θ)))
      ↔ jab * jba < 0 ∧ 0 < μa + μb
        ∧ (jab * μb + jba * μa) ^ 2 < -(jab * jba) * (jab - jba) ^ 2 := by
  constructor
  · rintro ⟨ra, rb, Ω, θ, hra, hrb, hΩ, h, -⟩
    obtain ⟨hp, hμ⟩ := rotating_requires hra hrb hΩ h
    have hf := rotating_frequency hra hrb hΩ h
    obtain ⟨-, ha, -, -, -⟩ := (rotating_iff hra hrb hΩ).1 h
    refine ⟨hp, hμ, ?_⟩
    have hj : jab - jba ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0] at hp
      exact absurd hp (not_lt.2 (mul_self_nonneg jba))
    have hr : (ra ^ 2 - μa) * (jab - jba) = jab * μb + jba * μa := by linear_combination ha
    have hΩ2 : 0 < Ω ^ 2 := by positivity
    rw [← hr, mul_pow]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · rintro ⟨hp, hμ, hlt⟩
    have hj : jab - jba ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0] at hp
      exact absurd hp (not_lt.2 (mul_self_nonneg jba))
    have hjab : jab ≠ 0 := left_ne_zero_of_mul hp.ne
    have hjba : jba ≠ 0 := right_ne_zero_of_mul hp.ne
    have hsq : 0 < (jab - jba) ^ 2 := by positivity
    have hA : 0 < jab * (μa + μb) / (jab - jba) := by
      have : 0 < jab * (jab - jba) := by nlinarith [mul_self_pos.2 hjab]
      have h2 : jab * (μa + μb) / (jab - jba)
          = jab * (jab - jba) * (μa + μb) / (jab - jba) ^ 2 := by
        field_simp
      rw [h2]
      positivity
    have hB : 0 < -jba * (μa + μb) / (jab - jba) := by
      have : 0 < -jba * (jab - jba) := by nlinarith [mul_self_pos.2 hjba]
      have h2 : -jba * (μa + μb) / (jab - jba)
          = -jba * (jab - jba) * (μa + μb) / (jab - jba) ^ 2 := by
        field_simp
      rw [h2]
      positivity
    set ra := √(jab * (μa + μb) / (jab - jba)) with hra_def
    set rb := √(-jba * (μa + μb) / (jab - jba)) with hrb_def
    have hra : 0 < ra := Real.sqrt_pos.2 hA
    have hrb : 0 < rb := Real.sqrt_pos.2 hB
    have ha : ra ^ 2 * (jab - jba) = jab * (μa + μb) := by
      rw [hra_def, Real.sq_sqrt hA.le, div_mul_cancel₀ _ hj]
    have hb : rb ^ 2 * (jab - jba) = -jba * (μa + μb) := by
      rw [hrb_def, Real.sq_sqrt hB.le, div_mul_cancel₀ _ hj]
    have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
      refine mul_right_cancel₀ hj ?_
      linear_combination jab * hb + jba * ha
    set c := (ra ^ 2 - μa) * ra / (jab * rb) with hc_def
    have hc2 : c ^ 2 < 1 := by
      have hr : (ra ^ 2 - μa) * (jab - jba) = jab * μb + jba * μa := by linear_combination ha
      have h1 : (ra ^ 2 - μa) ^ 2 < -(jab * jba) := by
        rw [← hr, mul_pow] at hlt
        exact lt_of_mul_lt_mul_right hlt hsq.le
      have h2 : (jab * rb) ^ 2 = -(jab * jba) * ra ^ 2 := by linear_combination jab * hratio
      rw [hc_def, div_pow, div_lt_one (by positivity), h2, mul_pow]
      exact mul_lt_mul_of_pos_right h1 (by positivity)
    have habs : -1 < c ∧ c < 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one c).1 hc2)
    set θ := Real.arccos c with hθ
    have hcos : Real.cos θ = c := Real.cos_arccos habs.1.le habs.2.le
    have hsin : Real.sin θ ≠ 0 := by
      rw [hθ, Real.sin_arccos]
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    set Ω := jab * rb * Real.sin θ / ra with hΩdef
    have hΩ : Ω ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hjab hrb.ne') hsin) hra.ne'
    have hccos : jab * rb * Real.cos θ = (ra ^ 2 - μa) * ra := by
      rw [hcos, hc_def, mul_div_cancel₀ _ (mul_ne_zero hjab hrb.ne')]
    have hs : Ω * ra = jab * rb * Real.sin θ := by rw [hΩdef, div_mul_cancel₀ _ hra.ne']
    refine ⟨ra, rb, Ω, θ, hra, hrb, hΩ, (rotating_iff hra hrb hΩ).2 ⟨hp, ha, hb, hccos, hs⟩,
      (rotating_iff hra hrb (neg_ne_zero.2 hΩ)).2 ⟨hp, ha, hb, ?_, ?_⟩⟩
    · rwa [Real.cos_neg]
    · rw [Real.sin_neg, neg_mul, mul_neg, hs]

/-- **Static states for reciprocal coupling** `j_ab = j_ba = j` and `μ_a = μ_b = μ`: both
amplitudes `r` with `r² = μ + j` aligned, and with `r² = μ - j` opposed. -/
theorem static_symmetric {μ j r : ℝ} :
    (r ^ 2 = μ + j → IsAlignmentMotion μ μ j j (fun _ => (r : ℂ)) fun _ => (r : ℂ))
      ∧ (r ^ 2 = μ - j → IsAlignmentMotion μ μ j j (fun _ => (r : ℂ)) fun _ => ((-r : ℝ) : ℂ)) := by
  have key : ∀ a b : ℝ, (μ - a ^ 2) * a + j * b = 0 →
      alignmentRate μ j (a : ℂ) (b : ℂ) = 0 := by
    intro a b h
    rw [alignmentRate, normSq_ofReal, ← sq]
    exact_mod_cast h
  constructor <;> intro h
  · have h0 : (μ - r ^ 2) * r + j * r = 0 := by linear_combination -r * h
    exact ⟨fun t => (hasDerivAt_const t _).congr_deriv (key r r h0).symm,
      fun t => (hasDerivAt_const t _).congr_deriv (key r r h0).symm⟩
  · have h0 : (μ - r ^ 2) * r + j * -r = 0 := by linear_combination -r * h
    have h1 : (μ - (-r) ^ 2) * -r + j * r = 0 := by linear_combination r * h
    exact ⟨fun t => (hasDerivAt_const t _).congr_deriv (key r (-r) h0).symm,
      fun t => (hasDerivAt_const t _).congr_deriv (key (-r) r h1).symm⟩

/-- The matrix of the linearized phase (imaginary) perturbations at a real static state
`z_a = r_a`, `z_b = r_b`. -/
def alignmentPhaseMatrix (μa μb jab jba ra rb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![μa - ra ^ 2, jab; jba, μb - rb ^ 2]

/-- `alignmentPhaseMatrix` is the linearization: the derivative of the right-hand side at a real
state in imaginary directions. -/
theorem hasDerivAt_alignmentRate_phase (μ j r s y w : ℝ) :
    HasDerivAt (fun ε : ℝ => alignmentRate μ j (r + ε * y * I) (s + ε * w * I))
      ((((μ - r ^ 2) * y + j * w : ℝ) : ℂ) * I) 0 := by
  have hfun : (fun ε : ℝ => alignmentRate μ j (r + ε * y * I) (s + ε * w * I))
      = fun ε : ℝ => ((μ : ℂ) - ((r : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (y : ℂ) ^ 2)) * (r + ε * y * I)
        + j * (s + ε * w * I) := by
    funext ε
    rw [alignmentRate, show (r : ℂ) + ε * y * I = r + ((ε * y : ℝ) : ℂ) * I by push_cast; rfl,
      normSq_add_mul_I]
    push_cast
    ring
  have hε : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hl : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => (a : ℂ) + ε * b * I) (b * I) 0 := by
    intro a b
    simpa using ((hε.mul_const (b : ℂ)).mul_const I).const_add (a : ℂ)
  have hq : HasDerivAt (fun ε : ℝ => (μ : ℂ) - ((r : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (y : ℂ) ^ 2)) 0 0 := by
    have := (((hε.fun_pow 2).mul_const ((y : ℂ) ^ 2)).const_add ((r : ℂ) ^ 2)).const_sub (μ : ℂ)
    simpa using this
  rw [hfun]
  refine ((hq.fun_mul (hl r y)).fun_add ((hl s w).const_mul (j : ℂ))).congr_deriv ?_
  push_cast
  ring

/-- **The exceptional point where rotation begins.** On the line
`(j_ab μ_b + j_ba μ_a)² = -j_ab j_ba (j_ab - j_ba)²` (with `j_ab j_ba < 0`, `μ_a + μ_b > 0`) there
is a static state, aligned or opposed, and the matrix `M` of its phase perturbations satisfies
`M² = 0` and `M ≠ 0`. -/
theorem exceptional_line (hp : jab * jba < 0) (hμ : 0 < μa + μb)
    (hl : (jab * μb + jba * μa) ^ 2 = -(jab * jba) * (jab - jba) ^ 2) :
    ∃ ra rb : ℝ, 0 < ra ∧ rb ≠ 0
      ∧ IsAlignmentMotion μa μb jab jba (fun _ => (ra : ℂ)) (fun _ => (rb : ℂ))
      ∧ alignmentPhaseMatrix μa μb jab jba ra rb * alignmentPhaseMatrix μa μb jab jba ra rb = 0
      ∧ alignmentPhaseMatrix μa μb jab jba ra rb ≠ 0 := by
  have hj : jab - jba ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hp
    exact absurd hp (not_lt.2 (mul_self_nonneg jba))
  have hjab : jab ≠ 0 := left_ne_zero_of_mul hp.ne
  have hA : 0 < jab * (μa + μb) / (jab - jba) := by
    have : 0 < jab * (jab - jba) := by nlinarith [mul_self_pos.2 hjab]
    have h2 : jab * (μa + μb) / (jab - jba)
        = jab * (jab - jba) * (μa + μb) / (jab - jba) ^ 2 := by
      field_simp
    rw [h2]
    have : 0 < (jab - jba) ^ 2 := by positivity
    positivity
  set ra := √(jab * (μa + μb) / (jab - jba)) with hra_def
  have hra : 0 < ra := Real.sqrt_pos.2 hA
  have ha : ra ^ 2 * (jab - jba) = jab * (μa + μb) := by
    rw [hra_def, Real.sq_sqrt hA.le, div_mul_cancel₀ _ hj]
  have hr : (ra ^ 2 - μa) * (jab - jba) = jab * μb + jba * μa := by linear_combination ha
  have h1 : (ra ^ 2 - μa) ^ 2 = -(jab * jba) := by
    have h : ((ra ^ 2 - μa) ^ 2 + jab * jba) * (jab - jba) ^ 2 = 0 := by
      rw [← hr] at hl
      linear_combination hl
    have := (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hj)
    linear_combination this
  set rb := (ra ^ 2 - μa) * ra / jab with hrb_def
  have hd0 : ra ^ 2 - μa ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at h1
    exact hp.ne h1
  have hrb : rb ≠ 0 := div_ne_zero (mul_ne_zero hd0 hra.ne') hjab
  have hb1 : jab * rb = (ra ^ 2 - μa) * ra := by rw [hrb_def, mul_div_cancel₀ _ hjab]
  have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
    refine mul_left_cancel₀ hjab ?_
    linear_combination (jab * rb + (ra ^ 2 - μa) * ra) * hb1 + ra ^ 2 * h1
  have hsum : ra ^ 2 + rb ^ 2 = μa + μb := by
    refine mul_left_cancel₀ hjab (mul_right_cancel₀ hj ?_)
    linear_combination (jab - jba) * hratio + (jab - jba) * ha
  have hb2 : (μb - rb ^ 2) * rb + jba * ra = 0 := by
    have h : jab * ((μb - rb ^ 2) * rb + jba * ra) = 0 := by
      have e : μb - rb ^ 2 = ra ^ 2 - μa := by linear_combination -hsum
      rw [e]
      linear_combination (ra ^ 2 - μa) * hb1 + ra * h1
    exact (mul_eq_zero.1 h).resolve_left hjab
  refine ⟨ra, rb, hra, hrb, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · refine (hasDerivAt_const t _).congr_deriv ?_
    have h : (μa - ra ^ 2) * ra + jab * rb = 0 := by linear_combination hb1
    rw [alignmentRate, normSq_ofReal, ← sq]
    exact_mod_cast h.symm
  · refine (hasDerivAt_const t _).congr_deriv ?_
    rw [alignmentRate, normSq_ofReal, ← sq]
    exact_mod_cast hb2.symm
  · have e : μb - rb ^ 2 = -(μa - ra ^ 2) := by linear_combination -hsum
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignmentPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, e] <;>
      first
      | linear_combination h1
      | ring
  · intro h
    have := congrFun₂ h 0 1
    simp [alignmentPhaseMatrix] at this
    exact hjab this

end PhysicsMath.SoftMatter.OddMatter
