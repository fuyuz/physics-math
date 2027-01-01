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

/-- A common phase `u` of the two order parameters carries over to the right-hand side. -/
theorem alignmentRate_mul_phase (μ j : ℝ) {u : ℂ} (hu : normSq u = 1) (z w : ℂ) :
    alignmentRate μ j (u * z) (u * w) = u * alignmentRate μ j z w := by
  rw [alignmentRate, alignmentRate, map_mul, hu, one_mul]
  ring

/-- Two order parameters that turn with the frequency `Ω` are a motion exactly if their initial
values `z`, `w` obey `z' = iΩz`, `w' = iΩw`. -/
theorem isAlignmentMotion_phase_iff (z w : ℂ) :
    IsAlignmentMotion μa μb jab jba (fun t => cexp ((Ω * t : ℝ) * I) * z)
        (fun t => cexp ((Ω * t : ℝ) * I) * w)
      ↔ alignmentRate μa jab z w = z * (Ω * I) ∧ alignmentRate μb jba w z = w * (Ω * I) := by
  have hu : ∀ t : ℝ, normSq (cexp ((Ω * t : ℝ) * I)) = 1 := by
    intro t
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hd : ∀ (v : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => cexp ((Ω * s : ℝ) * I) * v)
      (cexp ((Ω * t : ℝ) * I) * (v * (Ω * I))) t := by
    intro v t
    have h : HasDerivAt (fun s : ℝ => ((Ω * s : ℝ) : ℂ) * I) (Ω * I) t := by
      simpa using (((hasDerivAt_id t).const_mul Ω).ofReal_comp.mul_const I)
    exact (h.cexp.mul_const v).congr_deriv (by ring)
  constructor
  · intro h
    have ha := (h.eq_a 0).unique (hd z 0)
    have hb := (h.eq_b 0).unique (hd w 0)
    rw [alignmentRate_mul_phase _ _ (hu 0)] at ha hb
    exact ⟨mul_left_cancel₀ (Complex.exp_ne_zero _) ha,
      mul_left_cancel₀ (Complex.exp_ne_zero _) hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun t => (hd z t).congr_deriv ?_, fun t => (hd w t).congr_deriv ?_⟩
    · rw [alignmentRate_mul_phase _ _ (hu t), ha]
    · rw [alignmentRate_mul_phase _ _ (hu t), hb]

/-- **The equations of a rotating state** `z_a = r_a e^{iΩt}`, `z_b = r_b e^{i(Ωt + θ)}`. -/
theorem isAlignmentMotion_rotating_iff :
    IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
      ↔ ((μa - ra ^ 2) * ra + jab * rb * Real.cos θ = 0 ∧ jab * rb * Real.sin θ = Ω * ra)
        ∧ ((μb - rb ^ 2) * rb + jba * ra * Real.cos θ = 0
          ∧ -(jba * ra * Real.sin θ) = Ω * rb) := by
  have hstate : ∀ r θ : ℝ, rotatingState r Ω θ
      = fun t : ℝ => cexp ((Ω * t : ℝ) * I) * (r * cexp (θ * I)) := by
    intro r θ
    funext t
    rw [rotatingState, mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have h0 : ∀ r : ℝ, (r : ℂ) * cexp ((0 : ℝ) * I) = r := by simp
  have hθ : normSq (cexp ((θ : ℝ) * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hinv : cexp (θ * I) * cexp ((-θ : ℝ) * I) = 1 := by
    rw [← Complex.exp_add]
    push_cast
    rw [neg_mul, add_neg_cancel, Complex.exp_zero]
  -- the equation of the second order parameter, turned back by `θ`
  have hb : alignmentRate μb jba (rb * cexp (θ * I)) ra = rb * cexp (θ * I) * (Ω * I)
      ↔ alignmentRate μb jba rb (ra * cexp ((-θ : ℝ) * I)) = rb * (Ω * I) := by
    have e : alignmentRate μb jba (rb * cexp (θ * I)) ra
        = cexp (θ * I) * alignmentRate μb jba rb (ra * cexp ((-θ : ℝ) * I)) := by
      rw [← alignmentRate_mul_phase _ _ hθ, mul_comm (cexp _), mul_left_comm (cexp _), hinv,
        mul_one]
    rw [e, mul_comm (rb : ℂ), mul_assoc]
    exact mul_right_inj' (Complex.exp_ne_zero _)
  rw [hstate ra, hstate rb, isAlignmentMotion_phase_iff, h0, hb]
  simp only [alignmentRate, normSq_ofReal, ← sq]
  rw [complex_eq_zero_iff, complex_eq_zero_iff, Real.cos_neg, Real.sin_neg, mul_neg]

private theorem sub_ne_zero_of_mul_neg {x y : ℝ} (h : x * y < 0) : x - y ≠ 0 := by
  intro h0
  rw [sub_eq_zero.1 h0] at h
  exact absurd h (not_lt.2 (mul_self_nonneg y))

/-- The two squared amplitudes in terms of the couplings determine their ratio and their sum. -/
private theorem amplitude_relations {x y : ℝ} (hj : jab - jba ≠ 0)
    (hx : x * (jab - jba) = jab * (μa + μb)) (hy : y * (jab - jba) = -jba * (μa + μb)) :
    jab * y = -(jba * x) ∧ x + y = μa + μb := by
  constructor
  · refine mul_right_cancel₀ hj ?_
    linear_combination jab * hy + jba * hx
  · refine mul_right_cancel₀ hj ?_
    linear_combination hx + hy

/-- A positive amplitude with `r² = j_ab (μ_a + μ_b)/(j_ab - j_ba)`. -/
private theorem exists_amplitude (hp : jab * jba < 0) (hμ : 0 < μa + μb) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 * (jab - jba) = jab * (μa + μb) := by
  have hj := sub_ne_zero_of_mul_neg hp
  have hA : 0 < jab * (μa + μb) / (jab - jba) := by
    have : 0 < jab * (jab - jba) := by
      nlinarith [mul_self_pos.2 (left_ne_zero_of_mul hp.ne)]
    have h2 : jab * (μa + μb) / (jab - jba)
        = jab * (jab - jba) * (μa + μb) / (jab - jba) ^ 2 := by
      field_simp
    rw [h2]
    have : 0 < (jab - jba) ^ 2 := by positivity
    positivity
  exact ⟨√(jab * (μa + μb) / (jab - jba)), Real.sqrt_pos.2 hA,
    by rw [Real.sq_sqrt hA.le, div_mul_cancel₀ _ hj]⟩

/-- For `r_a ≠ 0` and `Ω ≠ 0`, the four equations of a rotating state in solved form. -/
theorem rotating_iff (hra : ra ≠ 0) (hΩ : Ω ≠ 0) :
    IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)
      ↔ jab * jba < 0 ∧ ra ^ 2 * (jab - jba) = jab * (μa + μb)
        ∧ rb ^ 2 * (jab - jba) = -jba * (μa + μb)
        ∧ jab * rb * Real.cos θ = (ra ^ 2 - μa) * ra ∧ Ω * ra = jab * rb * Real.sin θ := by
  rw [isAlignmentMotion_rotating_iff]
  have hΩra : Ω * ra ≠ 0 := mul_ne_zero hΩ hra
  constructor
  · rintro ⟨⟨r1, i1⟩, r2, i2⟩
    have hjab : jab ≠ 0 := fun h => hΩra (by rw [← i1, h, zero_mul, zero_mul])
    have hrb : rb ≠ 0 := fun h => hΩra (by rw [← i1, h, mul_zero, zero_mul])
    have hs : Real.sin θ ≠ 0 := fun h => hΩra (by rw [← i1, h, mul_zero])
    have hjba : jba ≠ 0 := fun h => mul_ne_zero hΩ hrb
      (by rw [← i2, h, zero_mul, zero_mul, neg_zero])
    have hratio : jab * rb ^ 2 = -(jba * ra ^ 2) := by
      have h : Real.sin θ * (jab * rb ^ 2 + jba * ra ^ 2) = 0 := by
        linear_combination rb * i1 - ra * i2
      linear_combination (mul_eq_zero.1 h).resolve_left hs
    have hprod : jab * jba < 0 := by
      have h : jab * jba * rb ^ 2 = -(jba ^ 2 * ra ^ 2) := by linear_combination jba * hratio
      have hneg : jab * jba * rb ^ 2 < 0 := by
        rw [h, neg_lt_zero]
        positivity
      exact neg_of_mul_neg_left hneg (sq_nonneg rb)
    -- the two real parts add up to `ra² + rb² = μa + μb`
    have hsum : ra ^ 2 + rb ^ 2 = μa + μb := by
      have h : jba * ra ^ 2 * (μa + μb - (ra ^ 2 + rb ^ 2)) = 0 := by
        linear_combination jba * ra * r1 - jab * rb * r2 + (μb - rb ^ 2) * hratio
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjba (pow_ne_zero 2 hra))
      linarith
    exact ⟨hprod, by linear_combination jab * hsum - hratio,
      by linear_combination -jba * hsum + hratio, by linear_combination r1, i1.symm⟩
  · rintro ⟨hprod, ha, hb, hc, hs⟩
    obtain ⟨hratio, hsum⟩ := amplitude_relations (sub_ne_zero_of_mul_neg hprod) ha hb
    have hjab : jab ≠ 0 := left_ne_zero_of_mul hprod.ne
    have hrb : rb ≠ 0 := fun h => hΩra (by rw [hs, h, mul_zero, zero_mul])
    refine ⟨⟨by linear_combination hc, hs.symm⟩, ?_, ?_⟩
    · have h : jab * rb * ((μb - rb ^ 2) * rb + jba * ra * Real.cos θ) = 0 := by
        linear_combination jba * ra * hc + (μb - rb ^ 2) * hratio + jba * ra ^ 2 * hsum
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjab hrb)
    · have h : jab * rb * (-(jba * ra * Real.sin θ) - Ω * rb) = 0 := by
        linear_combination jba * ra * hs - Ω * hratio
      linear_combination (mul_eq_zero.1 h).resolve_left (mul_ne_zero hjab hrb)

/-- **Rotation needs `j_ab j_ba < 0`**, and `μ_a + μ_b > 0`. -/
theorem rotating_requires (hra : ra ≠ 0) (hΩ : Ω ≠ 0)
    (h : IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)) :
    jab * jba < 0 ∧ 0 < μa + μb := by
  obtain ⟨hp, ha, hb, -, -⟩ := (rotating_iff hra hΩ).1 h
  refine ⟨hp, ?_⟩
  rw [← (amplitude_relations (sub_ne_zero_of_mul_neg hp) ha hb).2]
  positivity

/-- The frequency of a rotating state: `Ω² = -j_ab j_ba - (r_a² - μ_a)²`. -/
theorem rotating_frequency (hra : ra ≠ 0) (hΩ : Ω ≠ 0)
    (h : IsAlignmentMotion μa μb jab jba (rotatingState ra Ω 0) (rotatingState rb Ω θ)) :
    Ω ^ 2 = -(jab * jba) - (ra ^ 2 - μa) ^ 2 := by
  obtain ⟨hp, ha, hb, hc, hs⟩ := (rotating_iff hra hΩ).1 h
  have hratio := (amplitude_relations (sub_ne_zero_of_mul_neg hp) ha hb).1
  have h2 : ra ^ 2 * (Ω ^ 2 + (ra ^ 2 - μa) ^ 2 + jab * jba) = 0 := by
    linear_combination (Ω * ra + jab * rb * Real.sin θ) * hs
      - ((ra ^ 2 - μa) * ra + jab * rb * Real.cos θ) * hc
      + (jab * rb) ^ 2 * Real.sin_sq_add_cos_sq θ + jab * hratio
  have := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hra)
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
  · rintro ⟨ra, rb, Ω, θ, hra, -, hΩ, h, -⟩
    obtain ⟨hp, hμ⟩ := rotating_requires hra.ne' hΩ h
    have hf := rotating_frequency hra.ne' hΩ h
    obtain ⟨-, ha, -, -, -⟩ := (rotating_iff hra.ne' hΩ).1 h
    refine ⟨hp, hμ, ?_⟩
    have hj := sub_ne_zero_of_mul_neg hp
    have hr : (ra ^ 2 - μa) * (jab - jba) = jab * μb + jba * μa := by linear_combination ha
    have hΩ2 : 0 < Ω ^ 2 := by positivity
    rw [← hr, mul_pow]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · rintro ⟨hp, hμ, hlt⟩
    have hj := sub_ne_zero_of_mul_neg hp
    have hjab : jab ≠ 0 := left_ne_zero_of_mul hp.ne
    have hsq : 0 < (jab - jba) ^ 2 := by positivity
    obtain ⟨ra, hra, ha⟩ := exists_amplitude hp hμ
    obtain ⟨rb, hrb, hb'⟩ := exists_amplitude (jab := jba) (jba := jab) (μa := μa) (μb := μb)
      (by rwa [mul_comm]) hμ
    have hb : rb ^ 2 * (jab - jba) = -jba * (μa + μb) := by linear_combination -hb'
    have hratio := (amplitude_relations hj ha hb).1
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
    refine ⟨ra, rb, Ω, θ, hra, hrb, hΩ, (rotating_iff hra.ne' hΩ).2 ⟨hp, ha, hb, hccos, hs⟩,
      (rotating_iff hra.ne' (neg_ne_zero.2 hΩ)).2 ⟨hp, ha, hb, ?_, ?_⟩⟩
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
  have hj := sub_ne_zero_of_mul_neg hp
  have hjab : jab ≠ 0 := left_ne_zero_of_mul hp.ne
  obtain ⟨ra, hra, ha⟩ := exists_amplitude hp hμ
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
