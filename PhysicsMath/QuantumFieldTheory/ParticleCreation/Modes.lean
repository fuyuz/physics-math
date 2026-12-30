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
- `IsModeSolution.createdNumber_eq_of_vacuum`: the vacuum of the past determines the numbers
- `IsModeSolution.rescale`: a linear change of the time keeps the number of quanta

## Not covered
Fields that oscillate (E. Brezin, C. Itzykson, Phys. Rev. D 2, 1191 (1970)); the reaction of the
particles on the external field.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open Complex Filter MeasureTheory Set PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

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

/-- **Rescaling of the time**: a mode function `q` of the frequency `ω(τ)` gives the mode function
`F^(-1/4) q((k + F t)/√F)` of the frequency `√F ω((k + F t)/√F)`, with the same number of
quanta. -/
theorem IsModeSolution.rescale {ω : ℝ → ℝ} {q p : ℝ → ℂ} (h : IsModeSolution ω q p) {F : ℝ}
    (hF : 0 < F) (k : ℝ) :
    ∃ Q P : ℝ → ℂ, IsModeSolution (fun t => √F * ω ((k + F * t) / √F)) Q P ∧
      ∀ t, createdNumber (√F * ω ((k + F * t) / √F)) (Q t) (P t)
        = createdNumber (ω ((k + F * t) / √F)) (q ((k + F * t) / √F)) (p ((k + F * t) / √F)) := by
  set r := √F with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hF
  have hr2 : r ^ 2 = F := Real.sq_sqrt hF.le
  set τ : ℝ → ℝ := fun t => (k + F * t) / r with hτ
  set a := √r with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hr0
  have ha2 : a ^ 2 = r := Real.sq_sqrt hr0.le
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have hr3 : (r : ℂ) = (a : ℂ) ^ 2 := by exact_mod_cast ha2.symm
  have hτd : ∀ t, HasDerivAt τ r t := fun t => by
    refine ((((hasDerivAt_id t).const_mul F).const_add k).div_const r).congr_deriv ?_
    rw [mul_one, ← hr2]
    field_simp
  obtain ⟨s, hs, he⟩ := h.equation
  have hτinj : τ.Injective := fun x y hxy => by
    have h1 := congrArg (· * r) hxy
    simp only [hτ, div_mul_cancel₀ _ hr0.ne'] at h1
    exact mul_left_cancel₀ hF.ne' (add_left_cancel h1)
  set Q : ℝ → ℂ := fun t => (a⁻¹ : ℝ) * q (τ t) with hQ
  set P : ℝ → ℂ := fun t => (a : ℝ) * p (τ t) with hP
  have hQd : ∀ t, HasDerivAt Q (P t) t := fun t => by
    refine (((h.hasDerivAt (τ t)).scomp t (hτd t)).const_mul _).congr_deriv ?_
    have e : a⁻¹ * r = a := by
      rw [← ha2]
      field_simp
    rw [real_smul, ← mul_assoc, ← ofReal_mul, e]
  refine ⟨Q, P, ⟨⟨hQd, continuous_const.mul (h.continuous_deriv.comp
    (continuous_iff_continuousAt.2 fun t => (hτd t).continuousAt)), τ ⁻¹' s,
    hs.preimage hτinj, fun t ht => ?_⟩, fun t => ?_⟩, fun t => ?_⟩
  · refine (((he (τ t) ht).scomp t (hτd t)).const_mul _).congr_deriv ?_
    simp only [hQ, hτ, real_smul]
    push_cast
    rw [hr3]
    field_simp
  · have hw := h.wronskian (τ t)
    simp only [hQ, hP, map_mul, conj_ofReal, ofReal_inv, map_inv₀]
    field_simp
    linear_combination hw
  · set w := ω (τ t) with hw
    have hsq : √(2 * (r * w)) = a * √(2 * w) := by
      rw [mul_left_comm, Real.sqrt_mul hr0.le]
    have hnum : ((r * w : ℝ) : ℂ) * Q t - I * P t
        = a * ((w : ℂ) * q (τ t) - I * p (τ t)) := by
      simp only [hQ, hP]
      push_cast
      rw [hr3]
      field_simp
    rw [createdNumber, createdNumber, negativeAmplitude, negativeAmplitude, hnum, hsq, ofReal_mul,
      mul_div_mul_left _ _ haC]

/-- **The vacuum of the past fixes the mode function up to a phase**: two mode functions without
quanta for `t → -∞` differ by a factor of modulus `1`, so they count the same quanta at all
times. -/
theorem IsModeSolution.createdNumber_eq_of_vacuum {ω : ℝ → ℝ} {q p u v : ℝ → ℂ}
    (h : IsModeSolution ω q p) (h' : IsModeSolution ω u v) (hω : Continuous ω)
    (hpos : ∀ᶠ t in atBot, 0 < ω t)
    (hq : Tendsto (fun t => createdNumber (ω t) (q t) (p t)) atBot (𝓝 0))
    (hu : Tendsto (fun t => createdNumber (ω t) (u t) (v t)) atBot (𝓝 0)) (w t : ℝ) :
    createdNumber w (q t) (p t) = createdNumber w (u t) (v t) := by
  have hc := h'.toIsSecondOrderSolution.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at hc
  set α : ℂ := -I * (q 0 * conj (v 0) - p 0 * conj (u 0)) with hα
  set β : ℂ := -I * (u 0 * p 0 - v 0 * q 0) with hβ
  have hW := h'.wronskian 0
  have hcomb := (h'.toIsSecondOrderSolution.map
    ((ContinuousLinearMap.mul ℂ ℂ α).restrictScalars ℝ)).add
    (hc.map ((ContinuousLinearMap.mul ℂ ℂ β).restrictScalars ℝ))
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply'] at hcomb
  have h0 : q 0 = α * u 0 + β * conj (u 0) := by
    rw [hα, hβ]
    linear_combination (I * q 0) * hW + (q 0) * I_mul_I
  have h1 : p 0 = α * v 0 + β * conj (v 0) := by
    rw [hα, hβ]
    linear_combination (I * p 0) * hW + (p 0) * I_mul_I
  have hext := h.toIsSecondOrderSolution.ext hcomb
    (isRegularCoefficient_of_continuous (hω.pow 2).neg) (x₀ := 0) h0 h1
  have e1 : ∀ t, q t = α * u t + β * conj (u t) := fun t => congrFun hext.1 t
  have e2 : ∀ t, p t = α * v t + β * conj (v t) := fun t => congrFun hext.2 t
  have hneg : ∀ (w t : ℝ), negativeAmplitude w (q t) (p t)
      = α * negativeAmplitude w (u t) (v t) + β * conj (positiveAmplitude w (u t) (v t)) := by
    intro w t
    rw [negativeAmplitude, negativeAmplitude, positiveAmplitude, e1, e2, map_div₀, map_add,
      map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I]
    ring
  have hnorm : ∀ {x : ℝ → ℂ} {y : ℝ → ℂ},
      Tendsto (fun t => createdNumber (ω t) (x t) (y t)) atBot (𝓝 0) →
      Tendsto (fun t => negativeAmplitude (ω t) (x t) (y t)) atBot (𝓝 0) := fun hx => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hx.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun t => Real.sqrt_sq (norm_nonneg _)
  have hpa : Tendsto (fun t => ‖positiveAmplitude (ω t) (u t) (v t)‖) atBot (𝓝 1) := by
    have := (hu.const_add 1).sqrt
    rw [add_zero, Real.sqrt_one] at this
    refine this.congr' ?_
    filter_upwards [hpos] with t ht
    rw [← normSq_positiveAmplitude_sub ht (h'.wronskian t), sub_add_cancel,
      Real.sqrt_sq (norm_nonneg _)]
  have hβ0 : β = 0 := by
    have h1 := ((hnorm hq).sub ((hnorm hu).const_mul α)).norm
    rw [mul_zero, sub_zero, norm_zero] at h1
    have h2 : Tendsto (fun t => ‖β‖ * ‖positiveAmplitude (ω t) (u t) (v t)‖) atBot (𝓝 0) := by
      refine h1.congr fun t => ?_
      rw [hneg, add_sub_cancel_left, norm_mul, norm_conj]
    exact norm_eq_zero.1 (mul_one ‖β‖ ▸ tendsto_nhds_unique (hpa.const_mul ‖β‖) h2)
  have hα1 : ‖α‖ ^ 2 = 1 := by
    have h2 := h.wronskian 0
    rw [e1, e2, hβ0] at h2
    simp only [zero_mul, add_zero, map_mul] at h2
    have h3 : ((‖α‖ ^ 2 : ℝ) : ℂ) * I = 1 * I := by
      rw [ofReal_pow, ← mul_conj']
      linear_combination h2 - (α * conj α) * hW
    exact_mod_cast mul_right_cancel₀ I_ne_zero h3
  rw [createdNumber, createdNumber, hneg, hβ0, zero_mul, add_zero, norm_mul, mul_pow, hα1,
    one_mul]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
