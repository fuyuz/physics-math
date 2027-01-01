module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.FluidDynamics.Rotating.EadyFlow
public import PhysicsMath.Mathematics.ComplexSecondOrderUnique
public import PhysicsMath.Mathematics.HyperbolicBounds

/-!
# The instability that makes the weather: Eady's problem

Eady's dimensionless problem (see `EadyFlow.lean`) is `φ'' = μ² φ` on `[0, 1]` with
`(z − c) φ' = φ` at `z = 0, 1`, where `μ = NH√(k² + l²)/f`. A nonzero solution exists iff
`(c − ½)² = ¼ − coth μ/μ + 1/μ²`.
It grows for some `c` exactly if `μ < μ_c ≈ 2.399`: **long waves are unstable**.

## Physical assumptions
The linear **quasi-geostrophic equations** between rigid plates without beta effect
(`IsEadyFlow`, `EadyFlow.lean`) are inputs that describe the system.

## Main definitions
- `eadyDiscriminant`, `eadyGrowthRate`

## Main results
- `exists_isEadyMode_iff`: `(ĉ − ½)² = ¼ − coth μ/μ + 1/μ²`; `eadyDiscriminant_eq`
- `exists_growing_isEadyMode_iff`, `exists_eady_cutoff`: growth exactly for `μ < μ_c`, where
  `(μ_c/2) tanh(μ_c/2) = 1`, `2.39 < μ_c < 2.41`
- `IsEadyMode.growthRate`: `μ Im ĉ = σ(μ)` with `σ² = μ coth μ − 1 − μ²/4`
- `eadyGrowthRate_ge`, `eadyGrowthRate_lt`: `σ(1.6) ≥ 0.309` and `σ < 0.32` for every `μ`
- `eady_weather`: with `f/N = 10⁻²` and `Λ = 3·10⁻³ s⁻¹` the wave with `μ = 1.6` grows by the
  factor `e` in 24 to 36 hours; its wavelength is about `4 NH/f`

## Not covered
The continuous spectrum of neutral disturbances, the beta effect (Charney's problem), and what
the growing wave does when it is large.

## References
- E. T. Eady, *Long Waves and Cyclone Waves*, Tellus **1**, 33 (1949)
- J. G. Charney, *The dynamics of long waves in a baroclinic westerly current*, J. Meteorol.
  **4**, 136 (1947)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open Complex (I ofRealCLM)

namespace PhysicsMath.FluidDynamics.Rotating

/-- `R(μ) = ¼ − coth μ/μ + 1/μ²`: the square of `c − ½`. -/
noncomputable def eadyDiscriminant (μ : ℝ) : ℝ :=
  1 / 4 - cosh μ / sinh μ / μ + 1 / μ ^ 2

/-- The dimensionless growth rate `σ(μ) = √(μ coth μ − 1 − μ²/4)`. -/
noncomputable def eadyGrowthRate (μ : ℝ) : ℝ :=
  √(μ * (cosh μ / sinh μ) - 1 - μ ^ 2 / 4)

private theorem hasDerivAt_hyperbolic (μ : ℝ) (A B : ℂ) (z : ℝ) :
    HasDerivAt (fun z => A * (cosh (μ * z) : ℂ) + B * (sinh (μ * z) : ℂ))
      (μ * B * (cosh (μ * z) : ℂ) + μ * A * (sinh (μ * z) : ℂ)) z := by
  have d : HasDerivAt (fun z => μ * z) μ z := by
    simpa using (hasDerivAt_id z).const_mul μ
  refine ((d.cosh.ofReal_comp.const_mul A).add (d.sinh.ofReal_comp.const_mul B)).congr_deriv ?_
  push_cast
  ring

private theorem contDiff_hyperbolic (μ : ℝ) (A B : ℂ) :
    ContDiff ℝ 3 fun z : ℝ => A * (cosh (μ * z) : ℂ) + B * (sinh (μ * z) : ℂ) := by
  have d : ContDiff ℝ 3 fun z : ℝ => μ * z := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (ofRealCLM.contDiff.comp d.cosh)).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp d.sinh))

/-- On `[0, 1]` a solution of Eady's problem is `φ(0) cosh μz + (φ'(0)/μ) sinh μz`. -/
private theorem IsEadyMode.eq_hyperbolic {μ : ℝ} {c : ℂ} {φ : ℝ → ℂ} (h : IsEadyMode μ c φ)
    (hμ : μ ≠ 0) :
    ∀ z ∈ Icc (0 : ℝ) 1, φ z - (φ 0 * (cosh (μ * z) : ℂ) + deriv φ 0 / μ * (sinh (μ * z) : ℂ))
      = 0 := by
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  set A := φ 0 with hA
  set B := deriv φ 0 / μ with hB
  set g : ℝ → ℂ := fun z => A * (cosh (μ * z) : ℂ) + B * (sinh (μ * z) : ℂ) with hg
  have cg : ContDiff ℝ 3 g := contDiff_hyperbolic μ A B
  have dg : deriv g = fun z : ℝ => μ * B * (cosh (μ * z) : ℂ) + μ * A * (sinh (μ * z) : ℂ) :=
    funext fun z => (hasDerivAt_hyperbolic μ A B z).deriv
  have ddg : ∀ z, deriv (deriv g) z = μ ^ 2 * g z := fun z => by
    rw [dg, (hasDerivAt_hyperbolic μ _ _ z).deriv]
    simp only [hg]
    ring
  have d0 : ∀ z, HasDerivAt (fun z => φ z - g z) (deriv φ z - deriv g z) z := fun z =>
    ((h.contDiff_amplitude.differentiable two_ne_zero z).hasDerivAt).sub
      (cg.differentiable (by norm_num) z).hasDerivAt
  have dd : deriv (fun z => φ z - g z) = fun z => deriv φ z - deriv g z :=
    funext fun z => (d0 z).deriv
  have φ1 := (contDiff_succ_iff_deriv.1
    (show ContDiff ℝ (1 + 1) φ from h.contDiff_amplitude)).2.2
  have g1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) g from cg)).2.2
  refine eq_zero_of_deriv_deriv_eq_mul (z₀ := 0) (a := fun _ => (μ : ℂ) ^ 2)
    (h.contDiff_amplitude.sub (cg.of_le (by norm_num))) continuousOn_const (fun z hz => ?_)
    ⟨le_rfl, zero_le_one⟩ (by simp [hA]) ?_
  · rw [dd]
    have e := ((φ1.differentiable one_ne_zero z).hasDerivAt).sub
      (g1.differentiable two_ne_zero z).hasDerivAt
    refine e.deriv.trans ?_
    rw [h.eq z hz, ddg, mul_sub]
  · rw [dd, dg]
    simp only [mul_zero, cosh_zero, sinh_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
      add_zero, hB]
    field_simp
    ring

/-- **The dispersion relation of Eady**: a nonzero solution exists iff
`(c − ½)² = ¼ − coth μ/μ + 1/μ²`. -/
theorem exists_isEadyMode_iff {μ : ℝ} (hμ : μ ≠ 0) (c : ℂ) :
    (∃ φ, IsEadyMode μ c φ ∧ ∃ z ∈ Icc (0 : ℝ) 1, φ z ≠ 0) ↔
      (c - 1 / 2) ^ 2 = eadyDiscriminant μ := by
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  have hS : (sinh μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sinh_ne_zero.2 hμ)
  -- the determinant of the two conditions at the ends
  have det : ∀ B : ℂ, (1 - c) * (μ * B * (cosh μ : ℂ) + μ * (-c * (μ * B)) * (sinh μ : ℂ))
        - (-c * (μ * B) * (cosh μ : ℂ) + B * (sinh μ : ℂ))
      = B * (μ ^ 2 * (sinh μ : ℂ)) * ((c - 1 / 2) ^ 2 - eadyDiscriminant μ) := by
    intro B
    have e : (eadyDiscriminant μ : ℂ)
        = 1 / 4 - (cosh μ : ℂ) / (sinh μ : ℂ) / μ + 1 / (μ : ℂ) ^ 2 := by
      rw [eadyDiscriminant]
      push_cast
      ring
    rw [e]
    field_simp
    ring
  constructor
  · rintro ⟨φ, h, z, hz, hne⟩
    have eq := h.eq_hyperbolic hμ
    set B := deriv φ 0 / μ with hB
    have hB' : deriv φ 0 = μ * B := by
      rw [hB]
      field_simp
    have h0 : φ 0 = -c * (μ * B) := by rw [← hB', h.lower]
    have B0 : B ≠ 0 := by
      intro h'
      apply hne
      have := eq z hz
      rw [h0, h'] at this
      simpa using this
    -- the value and the derivative at the upper end
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have v1 : φ 1 = φ 0 * (cosh μ : ℂ) + B * (sinh μ : ℂ) := by
      simpa [sub_eq_zero] using eq 1 one
    have w1 : deriv φ 1 = μ * B * (cosh μ : ℂ) + μ * φ 0 * (sinh μ : ℂ) := by
      have hd : HasDerivWithinAt (fun z => φ z - (φ 0 * (cosh (μ * z) : ℂ)
          + B * (sinh (μ * z) : ℂ))) (deriv φ 1 - (μ * B * (cosh (μ * 1) : ℂ)
          + μ * φ 0 * (sinh (μ * 1) : ℂ))) (Icc 0 1) 1 :=
        (((h.contDiff_amplitude.differentiable two_ne_zero 1).hasDerivAt).sub
          (hasDerivAt_hyperbolic μ _ _ 1)).hasDerivWithinAt
      have h0' : HasDerivWithinAt (fun z => φ z - (φ 0 * (cosh (μ * z) : ℂ)
          + B * (sinh (μ * z) : ℂ))) 0 (Icc 0 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) (0 : ℂ)).congr (fun z hz => eq z hz)
          (eq 1 one)
      have := (uniqueDiffOn_Icc zero_lt_one 1 one).eq_deriv _ hd h0'
      simpa [sub_eq_zero] using this
    have u := h.upper
    rw [w1, v1, h0, ← sub_eq_zero, det] at u
    have := (mul_eq_zero.1 u).resolve_left
      (mul_ne_zero B0 (mul_ne_zero (pow_ne_zero 2 hμ') hS))
    exact sub_eq_zero.1 this
  · intro hc
    set φ : ℝ → ℂ := fun z => -c * μ * (cosh (μ * z) : ℂ) + 1 * (sinh (μ * z) : ℂ) with hφ
    have dφ : deriv φ = fun z : ℝ =>
        μ * 1 * (cosh (μ * z) : ℂ) + μ * (-c * μ) * (sinh (μ * z) : ℂ) :=
      funext fun z => (hasDerivAt_hyperbolic μ _ _ z).deriv
    refine ⟨φ, ⟨(contDiff_hyperbolic μ _ _).of_le (by norm_num), fun z _ => ?_, ?_, ?_⟩, ?_⟩
    · rw [dφ, (hasDerivAt_hyperbolic μ _ _ z).deriv]
      simp only [hφ]
      ring
    · rw [dφ]
      simp [hφ]
    · have h := det 1
      rw [hc, sub_self, mul_zero, sub_eq_zero] at h
      rw [dφ]
      simp only [hφ, mul_one]
      simp only [mul_one, one_mul] at h ⊢
      exact h
    · by_cases h : c = 0
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        simp only [hφ, h, neg_zero, zero_mul, zero_add, one_mul, mul_one]
        exact Complex.ofReal_ne_zero.2 (sinh_ne_zero.2 hμ)
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp [hφ, h, hμ]

/-- The second form of the discriminant,
`(μ/2 − tanh(μ/2))(μ/2 − coth(μ/2))/μ²`. -/
theorem eadyDiscriminant_eq {μ : ℝ} (hμ : μ ≠ 0) :
    eadyDiscriminant μ = (μ / 2 - tanh (μ / 2)) * (μ / 2 - 1 / tanh (μ / 2)) / μ ^ 2 := by
  have hs : sinh (μ / 2) ≠ 0 := sinh_ne_zero.2 (div_ne_zero hμ two_ne_zero)
  have hc := cosh_pos (μ / 2)
  have e2 : μ = 2 * (μ / 2) := by ring
  have S : sinh μ = 2 * sinh (μ / 2) * cosh (μ / 2) := by
    conv_lhs => rw [e2]
    rw [sinh_two_mul]
  have C : cosh μ = cosh (μ / 2) ^ 2 + sinh (μ / 2) ^ 2 := by
    conv_lhs => rw [e2]
    rw [cosh_two_mul]
  rw [eadyDiscriminant, S, C, tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- The discriminant does not depend on the sign of `μ`. -/
theorem eadyDiscriminant_neg_arg (μ : ℝ) : eadyDiscriminant (-μ) = eadyDiscriminant μ := by
  simp only [eadyDiscriminant, cosh_neg, sinh_neg]
  ring

/-- The discriminant is negative exactly for `(μ/2) tanh(μ/2) < 1`. -/
theorem eadyDiscriminant_neg_iff {μ : ℝ} (hμ : μ ≠ 0) :
    eadyDiscriminant μ < 0 ↔ μ / 2 * tanh (μ / 2) < 1 := by
  -- both sides are even in `μ`
  wlog hpos : 0 < μ generalizing μ
  · have h := this (neg_ne_zero.2 hμ) (neg_pos.2 (hμ.lt_or_gt.resolve_right hpos))
    rwa [eadyDiscriminant_neg_arg, neg_div, tanh_neg, neg_mul_neg] at h
  have hx : 0 < μ / 2 := by positivity
  have ht : 0 < tanh (μ / 2) := by simpa using strictMono_tanh' hx
  have htx : tanh (μ / 2) < μ / 2 := by
    rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
    exact sinh_lt_mul_cosh hx
  have h1 : 0 < μ / 2 - tanh (μ / 2) := sub_pos.2 htx
  rw [eadyDiscriminant_eq hμ, div_lt_iff₀ (by positivity), zero_mul,
    ← smul_eq_mul, smul_neg_iff_of_pos_left h1, sub_neg, lt_div_iff₀ ht]

private theorem im_eq_of_sq {μ : ℝ} {c : ℂ} (h : (c - 1 / 2) ^ 2 = eadyDiscriminant μ)
    (hc : 0 < c.im) : eadyDiscriminant μ < 0 ∧ c.im = √(-eadyDiscriminant μ) ∧ c.re = 1 / 2 := by
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  rw [sq, Complex.ofReal_re, Complex.mul_re] at re
  rw [sq, Complex.ofReal_im, Complex.mul_im] at im
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero] at re im
  have r : c.re = 1 / 2 := by
    have : (c.re - 1 / 2) * c.im = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hc.ne')
  rw [r, sub_self, mul_zero, zero_sub] at re
  refine ⟨by nlinarith, ?_, r⟩
  rw [← re, neg_neg, sqrt_mul_self hc.le]

/-- **Instability exactly for long waves**: a solution with `Im c > 0` exists iff
`(μ/2) tanh(μ/2) < 1`. -/
theorem exists_growing_isEadyMode_iff {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ c : ℂ, 0 < c.im ∧ ∃ φ, IsEadyMode μ c φ ∧ ∃ z ∈ Icc (0 : ℝ) 1, φ z ≠ 0) ↔
      μ / 2 * tanh (μ / 2) < 1 := by
  rw [← eadyDiscriminant_neg_iff hμ]
  constructor
  · rintro ⟨c, hc, h⟩
    exact (im_eq_of_sq ((exists_isEadyMode_iff hμ c).1 h) hc).1
  · intro h
    have hs : 0 < √(-eadyDiscriminant μ) := sqrt_pos.2 (neg_pos.2 h)
    refine ⟨1 / 2 + √(-eadyDiscriminant μ) * I, by simpa using hs,
      (exists_isEadyMode_iff hμ _).2 ?_⟩
    have e : ((√(-eadyDiscriminant μ) : ℝ) : ℂ) ^ 2 = -(eadyDiscriminant μ : ℂ) := by
      exact_mod_cast sq_sqrt (neg_nonneg.2 h.le)
    rw [add_sub_cancel_left, mul_pow, Complex.I_sq, e]
    ring

/-- **The cutoff of Eady**: there is one `μ_c > 0` with `(μ_c/2) tanh(μ_c/2) = 1`, it lies between
`2.39` and `2.41`, and growing solutions exist exactly for `0 < μ < μ_c`. -/
theorem exists_eady_cutoff :
    ∃ μc : ℝ, 2.39 < μc ∧ μc < 2.41 ∧ μc / 2 * tanh (μc / 2) = 1
      ∧ (∀ μ, 0 < μ → μ / 2 * tanh (μ / 2) = 1 → μ = μc)
      ∧ ∀ μ, 0 < μ →
        ((∃ c : ℂ, 0 < c.im ∧ ∃ φ, IsEadyMode μ c φ ∧ ∃ z ∈ Icc (0 : ℝ) 1, φ z ≠ 0)
          ↔ μ < μc) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := exists_mul_tanh_eq_one
  have hx : 0 ≤ x := le_trans (by norm_num) h1.le
  have e : 2 * x / 2 = x := by ring
  refine ⟨2 * x, by linarith, by linarith, by rwa [e], fun μ hμ h => ?_, fun μ hμ => ?_⟩
  · linarith [h4 (μ / 2) (by positivity) h]
  · rw [exists_growing_isEadyMode_iff hμ.ne', ← h3]
    refine (strictMonoOn_mul_tanh.lt_iff_lt (show (0 : ℝ) ≤ μ / 2 by positivity) hx).trans ?_
    constructor <;> intro h <;> linarith

/-- The growth rate of a growing solution is `μ Im c = σ(μ)`, and its wave moves with the mean of
the velocities of the plates, `Re c = ½`. -/
theorem IsEadyMode.growthRate {μ : ℝ} (hμ : 0 < μ) {c : ℂ} {φ : ℝ → ℂ} (h : IsEadyMode μ c φ)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1, φ z ≠ 0) (hc : 0 < c.im) :
    μ * c.im = eadyGrowthRate μ ∧ c.re = 1 / 2 := by
  obtain ⟨-, e, r⟩ := im_eq_of_sq ((exists_isEadyMode_iff hμ.ne' c).1 ⟨φ, h, hne⟩) hc
  refine ⟨?_, r⟩
  have v : μ * (cosh μ / sinh μ) - 1 - μ ^ 2 / 4 = μ ^ 2 * -eadyDiscriminant μ := by
    rw [eadyDiscriminant]
    field_simp
    ring
  rw [eadyGrowthRate, v, sqrt_mul (sq_nonneg μ), sqrt_sq hμ.le, e]

/-- The wave with `μ = 1.6` grows at least at the rate `0.309`. -/
theorem eadyGrowthRate_ge : 0.309 ≤ eadyGrowthRate 1.6 := by
  have hs : 0 < sinh 1.6 := sinh_pos_iff.2 (by norm_num)
  have b : exp 3.2 < 24.6 := by
    have h1 := exp_one_lt_d9
    have p := exp_pos 1
    have lo : exp 0.2 ≤ 1.2215 := by
      refine (exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have e : exp 3.2 = exp 1 * exp 1 * exp 1 * exp 0.2 := by
      rw [← exp_add, ← exp_add, ← exp_add]
      norm_num
    have h3 : exp 1 * exp 1 * exp 1 < 20.0856 := by
      have := pow_lt_pow_left₀ h1 p.le three_ne_zero
      rw [pow_three, ← mul_assoc] at this
      exact this.trans (by norm_num)
    rw [e]
    nlinarith [exp_pos 0.2]
  have key : (0.095481 + 1.64) * sinh 1.6 ≤ 1.6 * cosh 1.6 := by
    have e : exp 3.2 = exp 1.6 * exp 1.6 := by rw [← exp_add]; norm_num
    have n : exp (-1.6) * exp 1.6 = 1 := by rw [← exp_add]; norm_num
    have p := exp_pos 1.6
    have q := exp_pos (-1.6)
    rw [sinh_eq, cosh_eq]
    refine le_of_mul_le_mul_right ?_ p
    nlinarith
  rw [eadyGrowthRate]
  refine le_sqrt_of_sq_le ?_
  rw [← mul_div_assoc, le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ hs]
  refine le_trans (le_of_eq ?_) key
  norm_num

/-- No wave grows faster than at the rate `0.32`. -/
theorem eadyGrowthRate_lt {μ : ℝ} (hμ : 0 < μ) : eadyGrowthRate μ < 0.32 := by
  have hs : 0 < sinh μ := sinh_pos_iff.2 hμ
  rw [eadyGrowthRate, sqrt_lt' (by norm_num), ← mul_div_assoc, sub_lt_iff_lt_add,
    sub_lt_iff_lt_add, div_lt_iff₀ hs]
  refine (mul_cosh_lt_mul_sinh hμ).trans_le (le_of_eq ?_)
  ring

/-- An Eady mode can be replaced by a smooth one with the same value at a given point of the
layer: inside the layer it is a combination of `cosh` and `sinh`. -/
theorem IsEadyMode.exists_contDiff {μ : ℝ} (hμ : μ ≠ 0) {d : ℂ} {χ : ℝ → ℂ}
    (hχ : IsEadyMode μ d χ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ ξ : ℝ → ℂ, ContDiff ℝ 3 ξ ∧ IsEadyMode μ d ξ ∧ ξ z = χ z := by
  set ξ : ℝ → ℂ := fun z => χ 0 * (cosh (μ * z) : ℂ)
    + deriv χ 0 / μ * (sinh (μ * z) : ℂ) with hξ
  have cξ : ContDiff ℝ 3 ξ := contDiff_hyperbolic _ _ _
  have dξ : deriv ξ = fun z : ℝ => μ * (deriv χ 0 / μ) * (cosh (μ * z) : ℂ)
      + μ * χ 0 * (sinh (μ * z) : ℂ) :=
    funext fun z => (hasDerivAt_hyperbolic _ _ _ z).deriv
  have eq : ∀ z ∈ Icc (0 : ℝ) 1, χ z = ξ z := fun z hz =>
    sub_eq_zero.1 (hχ.eq_hyperbolic hμ z hz)
  have dw : ∀ z ∈ Icc (0 : ℝ) 1, deriv χ z = deriv ξ z := fun z hz => by
    have u := uniqueDiffOn_Icc (zero_lt_one' ℝ) z hz
    have a := ((hχ.contDiff_amplitude.differentiable two_ne_zero z).hasDerivAt).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    have b := (((cξ.differentiable (by norm_num) z).hasDerivAt).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)).congr eq (eq z hz)
    exact u.eq_deriv _ a b
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ξ, cξ, ⟨cξ.of_le (by norm_num), fun z _ => ?_, ?_, ?_⟩, (eq z hz).symm⟩
  · rw [dξ, (hasDerivAt_hyperbolic _ _ _ z).deriv]
    simp only [hξ]
    ring
  · rw [← dw 0 zero, ← eq 0 zero]
    exact hχ.lower
  · rw [← dw 1 one, ← eq 1 one]
    exact hχ.upper

/-- At `k = 1.6 f/(N H)` the parameter `μ = N H k/f` of the normalized problem is `1.6`. -/
private theorem eady_mu {f N H : ℝ} (hf : 0 < f) (hN : 0 < N) (hH : 0 < H) :
    N * H * √((1.6 * f / (N * H)) ^ 2 + 0 ^ 2) / f = 1.6 := by
  rw [zero_pow two_ne_zero, add_zero, sqrt_sq (by positivity)]
  field_simp

private theorem eady_im (H : ℝ) (d : ℂ) :
    (((3 / 1000 : ℝ) : ℂ) * H * d).im = 3 / 1000 * H * d.im := by
  rw [← Complex.ofReal_mul, Complex.im_ofReal_mul]

/-- There is a growing flow at the wave number `1.6 f/(N H)`. -/
private theorem exists_growing_eady_weather {f N H : ℝ} (hf : 0 < f) (hN : 0 < N) (hH : 0 < H) :
    ∃ (c : ℂ) (φ : ℝ → ℂ), 0 < c.im
      ∧ IsEadyFlow f N (3 / 1000) H (eadyMode (1.6 * f / (N * H)) 0 c φ)
      ∧ ContDiff ℝ 3 φ ∧ ∃ z ∈ Icc 0 H, φ z ≠ 0 := by
  set k := 1.6 * f / (N * H) with hk'
  have hk : 0 < k := by positivity
  have μ0 : (0 : ℝ) < 1.6 := by norm_num
  have cut : (1.6 : ℝ) / 2 * tanh (1.6 / 2) < 1 := by
    have : tanh (1.6 / 2) < 1 := tanh_lt_one _
    linarith
  obtain ⟨d, hd, χ, hχ, z, hz, hne⟩ := (exists_growing_isEadyMode_iff μ0.ne').2 cut
  obtain ⟨ξ, cξ, hξ, e⟩ := hχ.exists_contDiff μ0.ne' hz
  have cond := (eadyMode_conditions_iff (k := k) (l := 0) hf.ne' hN.ne'
    (by norm_num : (3 / 1000 : ℝ) ≠ 0) hH (c := d) (cξ.of_le (by norm_num))).2
    ((eady_mu hf hN hH).symm ▸ hξ)
  have hc : 0 < (((3 / 1000 : ℝ) : ℂ) * H * d).im := by
    rw [eady_im]
    positivity
  have cφ : ContDiff ℝ 3 fun x => ξ (x / H) := cξ.comp (contDiff_id.div_const H)
  refine ⟨_, _, hc, (isEadyFlow_eadyMode_iff hk.ne' hc.ne' cφ).2 cond, cφ, H * z,
    ⟨mul_nonneg hH.le hz.1, mul_le_of_le_one_right hH.le hz.2⟩, ?_⟩
  simpa [hH.ne', e] using hne

/-- Every growing flow at this wave number has an e-folding time between 24 and 36 hours. -/
private theorem eady_weather_time {f N H : ℝ} (hf : 0 < f) (hN : 0 < N) (hH : 0 < H)
    (hfN : f / N = 1 / 100) {c : ℂ} {φ : ℝ → ℂ} (hc : 0 < c.im) (hφ : ContDiff ℝ 3 φ)
    (hne : ∃ z ∈ Icc 0 H, φ z ≠ 0)
    (h : IsEadyFlow f N (3 / 1000) H (eadyMode (1.6 * f / (N * H)) 0 c φ)) :
    24 * 3600 < 1 / (1.6 * f / (N * H) * c.im)
      ∧ 1 / (1.6 * f / (N * H) * c.im) < 36 * 3600 := by
  set k := 1.6 * f / (N * H) with hk'
  have hk : 0 < k := by positivity
  have μ0 : (0 : ℝ) < 1.6 := by norm_num
  have hΛ : (3 / 1000 : ℝ) ≠ 0 := by norm_num
  set d : ℂ := c / (((3 / 1000 : ℝ) : ℂ) * H) with hd
  have hcd : c = ((3 / 1000 : ℝ) : ℂ) * H * d := by
    rw [hd, mul_div_cancel₀]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hΛ) (Complex.ofReal_ne_zero.2 hH.ne')
  have hdim : c.im = 3 / 1000 * H * d.im := by rw [← eady_im, ← hcd]
  have hd0 : 0 < d.im := by
    rw [hdim] at hc
    exact pos_of_mul_pos_right hc (by positivity)
  set χ : ℝ → ℂ := fun z => φ (H * z) with hχ
  have cχ : ContDiff ℝ 2 χ := (hφ.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)
  have e : (fun x => χ (x / H)) = φ := by
    funext x
    simp only [hχ, mul_div_cancel₀ _ hH.ne']
  have cond := (isEadyFlow_eadyMode_iff hk.ne' hc.ne' hφ).1 h
  rw [← e, hcd] at cond
  have mode := (eadyMode_conditions_iff (k := k) (l := 0) hf.ne' hN.ne' hΛ hH
    (c := d) cχ).1 cond
  rw [hk', eady_mu hf hN hH] at mode
  have ne : ∃ z ∈ Icc (0 : ℝ) 1, χ z ≠ 0 := by
    obtain ⟨z, hz, h⟩ := hne
    refine ⟨z / H, ⟨div_nonneg hz.1 hH.le, div_le_one_of_le₀ hz.2 hH.le⟩, ?_⟩
    simpa only [hχ, mul_div_cancel₀ _ hH.ne'] using h
  have g := (mode.growthRate μ0 ne hd0).1
  have rate : k * c.im = 3 / 100000 * eadyGrowthRate 1.6 := by
    rw [← g, hdim]
    have : f = N / 100 := by
      rw [div_eq_iff hN.ne'] at hfN
      linarith
    simp only [hk', this]
    field_simp
    ring
  have lo := eadyGrowthRate_ge
  have hi := eadyGrowthRate_lt μ0
  have pos : 0 < 3 / 100000 * eadyGrowthRate 1.6 := by
    have : (0 : ℝ) < eadyGrowthRate 1.6 := lt_of_lt_of_le (by norm_num) lo
    positivity
  rw [rate, lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> nlinarith

/-- **The time scale of the weather**: with `f/N = 10⁻²` and `Λ = 3·10⁻³ s⁻¹`, the wave with
`k = 1.6 f/(NH)` (and `l = 0`, so `μ = 1.6`) has a growing solution of the equations; every such
solution grows by the factor `e` within 24 to 36 hours, and its wavelength `2π/k` is between
`3.9` and `4` times `NH/f`. -/
theorem eady_weather {f N H : ℝ} (hf : 0 < f) (hN : 0 < N) (hH : 0 < H) (hfN : f / N = 1 / 100) :
    let k := 1.6 * f / (N * H)
    (∃ (c : ℂ) (φ : ℝ → ℂ), 0 < c.im ∧ IsEadyFlow f N (3 / 1000) H (eadyMode k 0 c φ)
        ∧ ContDiff ℝ 3 φ ∧ ∃ z ∈ Icc 0 H, φ z ≠ 0)
      ∧ (∀ (c : ℂ) (φ : ℝ → ℂ), 0 < c.im → ContDiff ℝ 3 φ → (∃ z ∈ Icc 0 H, φ z ≠ 0) →
          IsEadyFlow f N (3 / 1000) H (eadyMode k 0 c φ) →
          24 * 3600 < 1 / (k * c.im) ∧ 1 / (k * c.im) < 36 * 3600)
      ∧ 3.9 * (N * H / f) < 2 * π / k ∧ 2 * π / k < 4 * (N * H / f) := by
  intro k
  refine ⟨exists_growing_eady_weather hf hN hH,
    fun c φ hc hφ hne h => eady_weather_time hf hN hH hfN hc hφ hne h, ?_⟩
  have e : 2 * π / k = 2 * π / 1.6 * (N * H / f) := by
    simp only [k]
    field_simp
  have s : 0 < N * H / f := by positivity
  have l := pi_gt_d2
  have u := pi_lt_d2
  rw [e]
  constructor <;> refine mul_lt_mul_of_pos_right ?_ s
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

end PhysicsMath.FluidDynamics.Rotating
