module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# A mode of a quantum field whose frequency changes: counting the quanta

A mode of a field in an external field that depends on time obeys `q'' + ω(t)² q = 0`. Its mode
function is a complex solution with the Wronskian `q̄ q' - q̄' q = -i`, which is the canonical
commutation relation of the quantized mode. Where the frequency is `w`, the solution is
`q = α f + β f̄` with the positive-frequency wave `f = e^(-iwt)/√(2w)`, `|α|² - |β|² = 1`, and the
energy of the mode in the vacuum of the early times is `w (|β|² + 1/2)`: `N = |β|²` quanta.

## Physical assumptions
The quantization of free fields of the library: a mode is a harmonic oscillator, its quantum state
is the vacuum of the positive-frequency wave at early times, and the number of quanta at a time is
defined with the instantaneous frequency. The external field, here `ω(t)`, is given and is not
changed by the particles (an approximation, an input). Units `ħ = c = 1`.

## Main definitions
- `IsModeSolution ω q p`: `q' = p`, `p' = -ω² q`, `q p̄ - q̄ p = i`
- `positiveAmplitude w x y`, `negativeAmplitude w x y`, `createdNumber w x y`
- `planeMode w`: `f = e^(-iwt)/√(2w)`

## Main results
- `normSq_positiveAmplitude_sub`: `|α|² - |β|² = 1`
- `energy_eq_createdNumber`: the energy is `w (N + 1/2)`
- `bogoliubov_decomposition`, `normSq_eq_createdNumber`: `q = α f + β f̄`; `N` does not depend on
  the phase of `f`
- `IsModeSolution.createdNumber_eq_of_const`: `N` is constant while the frequency is constant
- `exists_isModeSolution`: mode functions exist for every continuous frequency

## Not covered
Fields that oscillate (E. Brezin, C. Itzykson, Phys. Rev. D 2, 1191 (1970)); the reaction of the
particles on the external field.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open Complex MeasureTheory Set PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- A **mode function** of the frequency `ω(t)`: a solution of `q'' + ω² q = 0` with derivative
`p`, normalized by the Wronskian `q p̄ - q̄ p = i`. -/
structure IsModeSolution (ω : ℝ → ℝ) (q p : ℝ → ℂ) : Prop
    extends IsSecondOrderSolution (fun t => -ω t ^ 2) q p where
  /-- The normalization: the Wronskian with the complex conjugate. -/
  wronskian : ∀ t, q t * conj (p t) - conj (q t) * p t = I

/-- The amplitude `(w q + i q')/√(2w)` of the positive frequency at the frequency `w`. -/
noncomputable def positiveAmplitude (w : ℝ) (x y : ℂ) : ℂ := (w * x + I * y) / (√(2 * w) : ℝ)

/-- The amplitude `(w q - i q')/√(2w)` of the negative frequency at the frequency `w`. -/
noncomputable def negativeAmplitude (w : ℝ) (x y : ℂ) : ℂ := (w * x - I * y) / (√(2 * w) : ℝ)

/-- The **number of quanta** `|β|²` of a mode with value `x` and derivative `y`, at the frequency
`w`, in the state whose mode function this is. -/
noncomputable def createdNumber (w : ℝ) (x y : ℂ) : ℝ := ‖negativeAmplitude w x y‖ ^ 2

theorem createdNumber_nonneg (w : ℝ) (x y : ℂ) : 0 ≤ createdNumber w x y := sq_nonneg _

variable {w : ℝ} {x y : ℂ}

private theorem sqrt_two_mul_sq (hw : 0 < w) : ((√(2 * w) : ℝ) : ℂ) ^ 2 = 2 * w := by
  rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

private theorem sqrt_two_mul_ne (hw : 0 < w) : ((√(2 * w) : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

private theorem normSq_amplitude (hw : 0 < w) (z : ℂ) :
    ‖z / (√(2 * w) : ℝ)‖ ^ 2 = ‖z‖ ^ 2 / (2 * w) := by
  rw [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by positivity)]

theorem createdNumber_eq (hw : 0 < w) (x y : ℂ) :
    createdNumber w x y = ‖w * x - I * y‖ ^ 2 / (2 * w) :=
  normSq_amplitude hw _

/-- **`|α|² - |β|² = 1`**: the normalization of a mode function in terms of its amplitudes. -/
theorem normSq_positiveAmplitude_sub (hw : 0 < w) (h : x * conj y - conj x * y = I) :
    ‖positiveAmplitude w x y‖ ^ 2 - createdNumber w x y = 1 := by
  have key : ‖w * x + I * y‖ ^ 2 - ‖w * x - I * y‖ ^ 2 = 2 * w := by
    apply ofReal_injective
    push_cast
    simp only [← mul_conj', map_add, map_sub, map_mul, conj_ofReal, conj_I]
    linear_combination (-2 * (w : ℂ) * I) * h - (2 * (w : ℂ)) * I_mul_I
  rw [createdNumber_eq hw, positiveAmplitude, normSq_amplitude hw, ← sub_div, key,
    div_self (by positivity)]

/-- **The energy of the mode is `w (|β|² + 1/2)`**: `|β|²` quanta above the zero-point energy. -/
theorem energy_eq_createdNumber (hw : 0 < w) (h : x * conj y - conj x * y = I) :
    (‖y‖ ^ 2 + w ^ 2 * ‖x‖ ^ 2) / 2 = w * (createdNumber w x y + 1 / 2) := by
  have key : ‖w * x + I * y‖ ^ 2 + ‖w * x - I * y‖ ^ 2
      = 2 * (‖y‖ ^ 2 + w ^ 2 * ‖x‖ ^ 2) := by
    apply ofReal_injective
    push_cast
    simp only [← mul_conj', map_add, map_sub, map_mul, conj_ofReal, conj_I]
    linear_combination (-2 * y * conj y) * I_mul_I
  have h1 := normSq_positiveAmplitude_sub hw h
  rw [positiveAmplitude, normSq_amplitude hw, createdNumber_eq hw, ← sub_div,
    div_eq_one_iff_eq (by positivity)] at h1
  rw [createdNumber_eq hw]
  field_simp
  linarith

/-- The positive-frequency wave `f = e^(-iθ)/√(2w)` with the phase `θ`. -/
noncomputable def phasedWave (w θ : ℝ) : ℂ := cexp (-(I * θ)) / (√(2 * w) : ℝ)

/-- **`q = α f + β f̄`** with `|α|² - |β|² = 1` and `|β|² = N`, for the wave `f` with any phase. -/
theorem bogoliubov_decomposition (hw : 0 < w) (h : x * conj y - conj x * y = I) (θ : ℝ) :
    ∃ α β : ℂ, x = α * phasedWave w θ + β * conj (phasedWave w θ)
      ∧ y = -(I * w) * (α * phasedWave w θ - β * conj (phasedWave w θ))
      ∧ ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧ ‖β‖ ^ 2 = createdNumber w x y := by
  set e : ℂ := cexp (I * θ) with he
  have hee : e * cexp (-(I * θ)) = 1 := by rw [he, ← Complex.exp_add, add_neg_cancel, exp_zero]
  have hne : ‖e‖ = 1 := by rw [he, mul_comm, norm_exp_ofReal_mul_I]
  have hce : conj (cexp (-(I * θ))) = e := by
    rw [← exp_conj, map_neg, map_mul, conj_I, conj_ofReal, neg_mul, neg_neg]
  have hne' : ‖cexp (-(I * θ))‖ = 1 := by rw [← norm_conj, hce, hne]
  have hs := sqrt_two_mul_ne hw
  have hs2 := sqrt_two_mul_sq hw
  have hf : conj (phasedWave w θ) = e / (√(2 * w) : ℝ) := by
    rw [phasedWave, map_div₀, hce, conj_ofReal]
  have h1 : e * positiveAmplitude w x y * phasedWave w θ
      = (w * x + I * y) / (2 * w) := by
    rw [positiveAmplitude, phasedWave, ← hs2]
    field_simp
    linear_combination (w * x + I * y) * hee
  have h2 : cexp (-(I * θ)) * negativeAmplitude w x y * conj (phasedWave w θ)
      = (w * x - I * y) / (2 * w) := by
    rw [negativeAmplitude, hf, ← hs2]
    field_simp
    linear_combination (w * x - I * y) * hee
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  refine ⟨e * positiveAmplitude w x y, cexp (-(I * θ)) * negativeAmplitude w x y, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2]
    field_simp
    ring
  · rw [h1, h2]
    field_simp
    linear_combination (2 * y) * I_mul_I
  · rw [norm_mul, norm_mul, hne, hne', one_mul, one_mul]
    exact normSq_positiveAmplitude_sub hw h
  · rw [norm_mul, hne', one_mul, createdNumber]

/-- **The number of quanta does not depend on the choice of the phase of `f`**: in every
decomposition `q = α f + β f̄`, `q' = -iw (α f - β f̄)`, `|β|²` is `createdNumber`. -/
theorem normSq_eq_createdNumber (hw : 0 < w) {θ : ℝ} {α β : ℂ}
    (hx : x = α * phasedWave w θ + β * conj (phasedWave w θ))
    (hy : y = -(I * w) * (α * phasedWave w θ - β * conj (phasedWave w θ))) :
    ‖β‖ ^ 2 = createdNumber w x y := by
  have hn : ‖conj (phasedWave w θ)‖ ^ 2 = 1 / (2 * w) := by
    rw [norm_conj, phasedWave, normSq_amplitude hw, mul_comm I, ← neg_mul, ← ofReal_neg,
      norm_exp_ofReal_mul_I, one_pow]
  have h : (w : ℂ) * x - I * y = (2 * w : ℝ) * (β * conj (phasedWave w θ)) := by
    rw [hx, hy]
    push_cast
    linear_combination (w * (α * phasedWave w θ - β * conj (phasedWave w θ))) * I_mul_I
  rw [createdNumber_eq hw, h, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow (2 * w), mul_pow ‖β‖, hn]
  field_simp

/-! ### Mode functions -/

/-- The positive-frequency wave `e^(-iwt)/√(2w)`. -/
noncomputable def planeMode (w : ℝ) (t : ℝ) : ℂ := phasedWave w (w * t)

theorem hasDerivAt_exp_I_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (I * a * s)) (I * a * cexp (I * a * t)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).const_mul (I * a)).cexp.comp_ofReal
  exact h.congr_deriv (by rw [id_eq, mul_one, mul_comm])

/-- `e^(-iwt)/√(2w)` is a mode function of the constant frequency `w`. -/
theorem isModeSolution_planeMode (hw : 0 < w) :
    IsModeSolution (fun _ => w) (planeMode w) fun t => -(I * w) * planeMode w t := by
  have hd : ∀ t, HasDerivAt (planeMode w) (-(I * w) * planeMode w t) t := fun t => by
    have h := (hasDerivAt_exp_I_mul (-w) t).div_const ((√(2 * w) : ℝ) : ℂ)
    have e : planeMode w = fun s : ℝ => cexp (I * (-w : ℝ) * s) / (√(2 * w) : ℝ) := by
      funext s
      rw [planeMode, phasedWave]
      push_cast
      ring_nf
    rw [e]
    refine h.congr_deriv ?_
    push_cast
    ring
  have hd2 : ∀ t, HasDerivAt (fun t => -(I * w) * planeMode w t)
      ((-w ^ 2 : ℝ) • planeMode w t) t := fun t => by
    refine ((hd t).const_mul _).congr_deriv ?_
    rw [real_smul]
    push_cast
    linear_combination ((w : ℂ) ^ 2 * planeMode w t) * I_mul_I
  refine ⟨⟨hd, continuous_iff_continuousAt.2 fun t => (hd2 t).continuousAt, ∅,
    countable_empty, fun t _ => hd2 t⟩, fun t => ?_⟩
  have hn : planeMode w t * conj (planeMode w t) = 1 / (2 * w) := by
    rw [mul_conj', planeMode, phasedWave, ← ofReal_pow, normSq_amplitude hw, mul_comm I,
      ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_pow]
    push_cast
    ring
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  rw [map_mul, map_neg, map_mul, conj_I, conj_ofReal]
  linear_combination (2 * I * w) * hn + I * (mul_one_div_cancel (mul_ne_zero two_ne_zero hw'))

/-- A solution with the Wronskian `i` at one time is a mode function. -/
theorem isModeSolution_of_wronskian_at {ω : ℝ → ℝ} {q p : ℝ → ℂ}
    (h : IsSecondOrderSolution (fun t => -ω t ^ 2) q p) {t₀ : ℝ}
    (h0 : q t₀ * conj (p t₀) - conj (q t₀) * p t₀ = I) : IsModeSolution ω q p := by
  have hc := h.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine ⟨h, fun t => ?_⟩
  have hW := h.wronskian_eq hc t t₀
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at hW
  linear_combination hW + h0

/-- **Mode functions exist** for every continuous frequency and all normalized initial values. -/
theorem exists_isModeSolution {ω : ℝ → ℝ} (hω : Continuous ω) (t₀ : ℝ) {x y : ℂ}
    (h : x * conj y - conj x * y = I) :
    ∃ q p : ℝ → ℂ, IsModeSolution ω q p ∧ q t₀ = x ∧ p t₀ = y := by
  obtain ⟨q, p, hs, hq, hp⟩ :=
    hasSecondOrderSolutions_of_continuous (E := ℂ) (hω.pow 2).neg t₀ x y
  exact ⟨q, p, isModeSolution_of_wronskian_at hs (t₀ := t₀) (by rw [hq, hp, h]), hq, hp⟩

/-- **While the frequency is constant, the number of quanta does not change.** -/
theorem IsModeSolution.createdNumber_eq_of_const {ω : ℝ → ℝ} {q p : ℝ → ℂ}
    (h : IsModeSolution ω q p) (hw : 0 < w) {a b : ℝ} (hab : a ≤ b)
    (hω : ∀ t ∈ Ioo a b, ω t = w) :
    createdNumber w (q b) (p b) = createdNumber w (q a) (p a) := by
  obtain ⟨s, hs, he⟩ := h.equation
  set g : ℝ → ℂ := fun t => ((w : ℂ) * q t - I * p t) * cexp (I * (-w : ℝ) * t) with hg
  have hgc : Continuous g :=
    ((continuous_const.mul h.toIsSecondOrderSolution.continuous).sub
      (continuous_const.mul h.continuous_deriv)).mul (by fun_prop)
  have key := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le g (fun _ => 0) hab
    hs hgc.continuousOn (fun t ht => ?_) intervalIntegrable_const
  · rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at key
    have hn : ∀ t, ‖g t‖ = ‖(w : ℂ) * q t - I * p t‖ := fun t => by
      simp only [hg]
      rw [norm_mul, mul_assoc I, ← ofReal_mul, mul_comm I ((-w * t : ℝ) : ℂ),
        norm_exp_ofReal_mul_I, mul_one]
    rw [createdNumber_eq hw, createdNumber_eq hw, ← hn, ← hn, key]
  · refine ((((h.hasDerivAt t).const_mul (w : ℂ)).sub ((he t ht.2).const_mul I)).mul
      (hasDerivAt_exp_I_mul (-w) t)).congr_deriv ?_
    rw [real_smul, hω t ht.1, Pi.sub_apply]
    push_cast
    linear_combination (w : ℂ) * p t * cexp (I * -w * t) * I_mul_I

end PhysicsMath.QuantumFieldTheory.ParticleCreation
