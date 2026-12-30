module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.CosineInversion
public import PhysicsMath.QuantumMechanics.MagneticResonance.MotionalNarrowing

/-!
# Jumps between two frequencies: coalescence and narrowing (Anderson)

The frequency of a spin jumps between `+δ` and `-δ` at the rate `k`, as for a nucleus that is
exchanged between two sites of a molecule. The mean signal from equal occupation of the two states
obeys `G'' + 2k G' + δ² G = 0`, `G 0 = 1`, `G' 0 = 0`,

`G t = e^{-kt} (cosh st + (k/s) sinh st)`, `s² = k² - δ²`,

and the line shape is `I ω = 2kδ²/(π((ω² - δ²)² + 4k²ω²))`, of area `1`. For `2k² < δ²` it has two
maxima, at `ω² = δ² - 2k²`; for `2k² ≥ δ²` only one, at `0`: the two lines coalesce. For `k → ∞`
it is a Lorentzian of the half width `δ²/(2k)`, which becomes narrow.

## Inputs
The frequencies and the rate are a model of the motion of the surroundings
(`MotionalNarrowing.lean`). No law of physics is used.

## Main definitions
- `twoSiteSignal k δ t`, `twoSiteLine k δ ω`, `exchangeLine k δ ω`

## Main results
- `twoSiteSignal_eq_of_solves`: **the equation of the signal**
- `twoSiteSignal_eq`, `twoSiteSignal_eq_critical`: the explicit signal
- `twoSiteLine_eq`: **the line shape**
- `integral_exchangeLine`: its area is `1`
- `isLocalMax_exchangeLine_two`, `isLocalMax_exchangeLine_one`: **coalescence**
- `tendsto_exchangeLine_narrow`: the narrow Lorentzian

## References
- P. W. Anderson, *A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion*,
  J. Phys. Soc. Jpn. **9**, 316 (1954)
- R. Kubo, *Note on the Stochastic Theory of Resonance Absorption*, J. Phys. Soc. Jpn. **9**, 935
  (1954)
-/

@[expose] public section

open Set Filter Complex MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

variable {k δ ω t : ℝ}

/-- **The mean signal** of a spin whose frequency jumps between `±δ` at the rate `k`, from equal
occupation. -/
noncomputable def twoSiteSignal (k δ t : ℝ) : ℂ :=
  jumpSignal (fun _ _ : Fin 2 => k) ![δ, -δ] (fun _ => 1 / 2) t

/-- **The signal is the solution of `F'' + 2k F' + δ² F = 0`** with `F 0 = 1`, `F' 0 = 0`. -/
theorem twoSiteSignal_eq_of_solves (hk : 0 ≤ k) (hδ : δ ≠ 0) {F F' : ℝ → ℂ}
    (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF' : ∀ t, HasDerivAt F' (-(2 * k) * F' t - (δ : ℂ) ^ 2 * F t) t)
    (h0 : F 0 = 1) (h1 : F' 0 = 0) (ht : 0 ≤ t) : twoSiteSignal k δ t = F t := by
  have hr : IsRateMatrix fun _ _ : Fin 2 => k := fun _ _ _ => hk
  have hd : (δ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hδ) I_ne_zero
  set g : Fin 2 → ℝ → ℂ := ![fun t => F t + F' t / (δ * I), fun t => F t - F' t / (δ * I)] with hg
  have g0 : ∀ i, g i 0 = 1 := fun i => by
    fin_cases i <;> simp [hg, h0, h1]
  have e0 : exitRate (fun _ _ : Fin 2 => k) 0 = k := by
    simp [exitRate, jumpRate, Fin.sum_univ_two]
  have e1 : exitRate (fun _ _ : Fin 2 => k) 1 = k := by
    simp [exitRate, jumpRate, Fin.sum_univ_two]
  have hF'' : ∀ t, HasDerivAt (fun t => F' t / (δ * I))
      (-(2 * k) * (F' t / (δ * I)) + δ * I * F t) t := fun t => by
    refine ((hF' t).div_const (δ * I)).congr_deriv ?_
    have := ofReal_ne_zero.2 hδ
    field_simp
    linear_combination (-(F t) * (δ : ℂ) ^ 2) * I_sq
  have gd : ∀ i t, HasDerivAt (g i) (phaseExponent (fun _ _ : Fin 2 => k) ![δ, -δ] i * g i t
      + ∑ j, (jumpRate (fun _ _ : Fin 2 => k) i j : ℂ) * g j t) t := by
    have hc : ∀ t, F' t = δ * I * (F' t / (δ * I)) := fun t => (mul_div_cancel₀ _ hd).symm
    intro i t
    fin_cases i
    · refine ((hF t).add (hF'' t)).congr_deriv ?_
      simp only [phaseExponent, Fin.zero_eta, e0, hg, jumpRate, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, zero_ne_one, ite_false, ofReal_zero,
        zero_mul, zero_add]
      linear_combination hc t
    · refine ((hF t).sub (hF'' t)).congr_deriv ?_
      simp only [phaseExponent, Fin.mk_one, e1, hg, jumpRate, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, ite_false, ofReal_zero,
        zero_mul, add_zero, ofReal_neg]
      linear_combination hc t
  have h := fun i => (hasSum_meanPhase hr g0 gd i ht).trans rfl
  simp only [twoSiteSignal, jumpSignal, Fin.sum_univ_two, h, hg, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

/-! ### The explicit signal -/

private theorem hasDerivAt_exp_neg (k t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (-(k * t))) (cexp (-(k * t)) * -k) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul (k : ℂ)).neg.cexp).comp_ofReal
  simpa using h

private theorem hasDerivAt_hyperbolic (s : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.cosh (s * t)) (Complex.sinh (s * t) * s) t
      ∧ HasDerivAt (fun t : ℝ => Complex.sinh (s * t)) (Complex.cosh (s * t) * s) t := by
  have h := (hasDerivAt_id (t : ℂ)).const_mul s
  constructor
  · simpa using ((Complex.hasDerivAt_cosh _).comp (t : ℂ) h).comp_ofReal
  · simpa using ((Complex.hasDerivAt_sinh _).comp (t : ℂ) h).comp_ofReal

/-- The explicit signal for `k² ≠ δ²`, with its derivative. -/
private theorem solves_hyperbolic {s : ℂ} (hs : s ^ 2 = (k : ℂ) ^ 2 - (δ : ℂ) ^ 2)
    (hs0 : s ≠ 0) :
    (∀ t : ℝ, HasDerivAt
        (fun t : ℝ => cexp (-(k * t)) * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)))
        (-((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t))) t) ∧
      ∀ t : ℝ, HasDerivAt
        (fun t : ℝ => -((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t)))
        (-(2 * k) * (-((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t)))
          - (δ : ℂ) ^ 2 * (cexp (-(k * t))
            * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)))) t := by
  constructor <;> intro t
  · refine ((hasDerivAt_exp_neg k t).mul ((hasDerivAt_hyperbolic s t).1.add
      ((hasDerivAt_hyperbolic s t).2.const_mul (k / s)))).congr_deriv ?_
    simp only [Pi.add_apply]
    generalize Complex.sinh (s * t) = S
    generalize Complex.cosh (s * t) = C
    generalize cexp (-(k * t)) = E
    field_simp
    linear_combination (E * S) * hs
  · refine (((hasDerivAt_exp_neg k t).mul (hasDerivAt_hyperbolic s t).2).const_mul
      (-((δ : ℂ) ^ 2 / s))).congr_deriv ?_
    field_simp
    ring

/-- The explicit signal for `k² = δ²`, with its derivative. -/
private theorem solves_critical (h : k ^ 2 = δ ^ 2) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(k * t)) * (1 + k * t))
        (-((k : ℂ) ^ 2 * t) * cexp (-(k * t))) t) ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => -((k : ℂ) ^ 2 * t) * cexp (-(k * t)))
        (-(2 * k) * (-((k : ℂ) ^ 2 * t) * cexp (-(k * t)))
          - (δ : ℂ) ^ 2 * (cexp (-(k * t)) * (1 + k * t))) t := by
  have h' : (δ : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast h.symm
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
    (hasDerivAt_id (t : ℂ)).comp_ofReal
  constructor <;> intro t
  · refine ((hasDerivAt_exp_neg k t).mul (((hid t).const_mul (k : ℂ)).const_add 1)).congr_deriv ?_
    ring
  · refine (((hid t).const_mul ((k : ℂ) ^ 2)).neg.mul (hasDerivAt_exp_neg k t)).congr_deriv ?_
    rw [h']
    simp only [Pi.neg_apply]
    ring

/-- **The signal**, `e^{-kt} (cosh st + (k/s) sinh st)` with `s² = k² - δ²`. -/
theorem twoSiteSignal_eq (hk : 0 ≤ k) (hδ : δ ≠ 0) {s : ℂ}
    (hs : s ^ 2 = (k : ℂ) ^ 2 - (δ : ℂ) ^ 2) (hs0 : s ≠ 0) (ht : 0 ≤ t) :
    twoSiteSignal k δ t
      = cexp (-(k * t)) * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)) :=
  twoSiteSignal_eq_of_solves hk hδ (solves_hyperbolic hs hs0).1 (solves_hyperbolic hs hs0).2
    (by simp) (by simp) ht

/-- At the critical rate `k² = δ²` the signal is `e^{-kt} (1 + kt)`. -/
theorem twoSiteSignal_eq_critical (hk : 0 ≤ k) (hδ : δ ≠ 0) (h : k ^ 2 = δ ^ 2) (ht : 0 ≤ t) :
    twoSiteSignal k δ t = cexp (-(k * t)) * (1 + k * t) :=
  twoSiteSignal_eq_of_solves hk hδ (solves_critical h).1 (solves_critical h).2
    (by simp) (by simp) ht

/-! ### Decay -/

/-- The equation has a solution that decays exponentially together with its derivative. -/
private theorem exists_decaying_solution (hk : 0 < k) (hδ : δ ≠ 0) :
    ∃ F F' : ℝ → ℂ, (∀ t, HasDerivAt F (F' t) t)
      ∧ (∀ t, HasDerivAt F' (-(2 * k) * F' t - (δ : ℂ) ^ 2 * F t) t)
      ∧ F 0 = 1 ∧ F' 0 = 0
      ∧ ∃ C α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t → ‖F t‖ ≤ C * Real.exp (-α * t)
          ∧ ‖F' t‖ ≤ C * Real.exp (-α * t) := by
  have hexp : ∀ t : ℝ, ‖cexp (-(k * t))‖ = Real.exp (-(k * t)) := fun t => by
    rw [Complex.norm_exp, neg_re, re_ofReal_mul, ofReal_re]
  by_cases h : k ^ 2 = δ ^ 2
  · refine ⟨_, _, (solves_critical h).1, (solves_critical h).2, by simp, by simp,
      2 + 2 * k, k / 2, half_pos hk, fun t ht => ?_⟩
    have hkt : 0 ≤ k * t := mul_nonneg hk.le ht
    have h1 : (1 + k * t) * Real.exp (-(k * t)) ≤ 2 * Real.exp (-(k / 2) * t) := by
      have h2 := Real.add_one_le_exp (k * t / 2)
      have h3 : Real.exp (-(k / 2) * t) = Real.exp (k * t / 2) * Real.exp (-(k * t)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [h3, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h4 := mul_nonneg hk.le (Real.exp_pos (-(k / 2) * t)).le
    constructor
    · have e : (1 : ℂ) + k * t = ((1 + k * t : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, hexp, e, norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      linarith
    · have e : -((k : ℂ) ^ 2 * t) = ((-(k ^ 2 * t) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, hexp, e, norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h1 hk.le
      have h6 := mul_nonneg hk.le (Real.exp_pos (-(k * t))).le
      have e2 : k ^ 2 * t * Real.exp (-(k * t))
          = k * ((1 + k * t) * Real.exp (-(k * t))) - k * Real.exp (-(k * t)) := by ring
      linarith [Real.exp_pos (-(k / 2) * t)]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((k : ℂ) ^ 2 - (δ : ℂ) ^ 2) two_pos
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, eq_comm, sub_eq_zero] at hs
      exact h (by exact_mod_cast hs)
    have hre : |s.re| < k := by
      have h1 := congrArg re hs
      have h2 := congrArg im hs
      simp only [pow_two, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_zero,
        sub_zero] at h1 h2
      have h3 : s.re * s.im = 0 := by linarith
      refine abs_lt_of_sq_lt_sq ?_ hk.le
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h4, zero_pow two_ne_zero]
        positivity
      · have := pow_two_pos_of_ne_zero hδ
        nlinarith
    have hhyp : ∀ t : ℝ, 0 ≤ t → ‖Complex.cosh (s * t)‖ ≤ Real.exp (|s.re| * t)
        ∧ ‖Complex.sinh (s * t)‖ ≤ Real.exp (|s.re| * t) := by
      intro t ht
      have h1 : ‖cexp (s * t)‖ ≤ Real.exp (|s.re| * t) := by
        rw [Complex.norm_exp, re_mul_ofReal]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) ht)
      have h2 : ‖cexp (-(s * t))‖ ≤ Real.exp (|s.re| * t) := by
        rw [Complex.norm_exp, neg_re, re_mul_ofReal, ← neg_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_abs _) ht)
      constructor
      · rw [Complex.cosh, norm_div, Complex.norm_two, div_le_iff₀ two_pos, mul_two]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      · rw [Complex.sinh, norm_div, Complex.norm_two, div_le_iff₀ two_pos, mul_two]
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    refine ⟨_, _, (solves_hyperbolic hs hs0).1, (solves_hyperbolic hs hs0).2, by simp, by simp,
      1 + ‖(k : ℂ) / s‖ + ‖-((δ : ℂ) ^ 2 / s)‖, k - |s.re|, sub_pos.2 hre, fun t ht => ?_⟩
    have he : Real.exp (-(k - |s.re|) * t) = Real.exp (-(k * t)) * Real.exp (|s.re| * t) := by
      rw [← Real.exp_add]
      ring_nf
    obtain ⟨hc, hsn⟩ := hhyp t ht
    have hE := Real.exp_pos (-(k - |s.re|) * t)
    have ha := norm_nonneg ((k : ℂ) / s)
    have hb := norm_nonneg (-((δ : ℂ) ^ 2 / s))
    constructor
    · have h1 : ‖Complex.cosh (s * t) + k / s * Complex.sinh (s * t)‖
          ≤ (1 + ‖(k : ℂ) / s‖) * Real.exp (|s.re| * t) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, add_mul, one_mul]
        exact add_le_add hc (mul_le_mul_of_nonneg_left hsn ha)
      rw [norm_mul, hexp]
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hE.le
    · rw [norm_mul, norm_mul, hexp]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsn
        (Real.exp_pos _).le) hb).trans ?_
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg zero_le_one ha)) hE.le

/-! ### The line shape -/

/-- **The line shape** `I ω = (1/π) ∫₀^∞ G t cos ωt dt`. -/
noncomputable def twoSiteLine (k δ ω : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t in Ioi 0, (twoSiteSignal k δ t).re * Real.cos (ω * t)

/-- **Anderson's line shape** `2kδ²/(π((ω² - δ²)² + 4k²ω²))`. -/
noncomputable def exchangeLine (k δ ω : ℝ) : ℝ :=
  2 * k * δ ^ 2 / (Real.pi * ((ω ^ 2 - δ ^ 2) ^ 2 + 4 * k ^ 2 * ω ^ 2))

private theorem exchangeDenominator_pos (hk : k ≠ 0) (hδ : δ ≠ 0) (ω : ℝ) :
    0 < (ω ^ 2 - δ ^ 2) ^ 2 + 4 * k ^ 2 * ω ^ 2 := by
  rcases eq_or_ne ω 0 with rfl | hω
  · have := pow_two_pos_of_ne_zero (pow_ne_zero 2 hδ)
    nlinarith
  · have := mul_pos (pow_two_pos_of_ne_zero hk) (pow_two_pos_of_ne_zero hω)
    nlinarith [sq_nonneg (ω ^ 2 - δ ^ 2)]

private theorem integrableOn_of_decay {F : ℝ → ℂ} (hF : Continuous F) {C α : ℝ} (hα : 0 < α)
    (h : ∀ t, 0 ≤ t → ‖F t‖ ≤ C * Real.exp (-α * t)) (ω : ℝ) :
    IntegrableOn (fun t => F t * cexp (ω * t * I)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul C)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have e : ‖cexp (ω * t * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [norm_mul, e, mul_one]
  exact h t (le_of_lt ht)

/-- **The line shape of two exchanging frequencies.** -/
theorem twoSiteLine_eq (hk : 0 < k) (hδ : δ ≠ 0) (ω : ℝ) :
    twoSiteLine k δ ω = exchangeLine k δ ω := by
  obtain ⟨F, F', hF, hF', h0, h1, C, α, hα, hb⟩ := exists_decaying_solution hk hδ
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hF'c : Continuous F' := continuous_iff_continuousAt.2 fun t => (hF' t).continuousAt
  have hiF := integrableOn_of_decay hFc hα fun t ht => (hb t ht).1
  have hiF' := integrableOn_of_decay hF'c hα fun t ht => (hb t ht).2
  -- the transform `∫₀^∞ F e^{iwt}` follows from the equation
  have hL : ∀ w : ℝ, ((w : ℂ) ^ 2 - (δ : ℂ) ^ 2 + 2 * k * w * I)
      * ∫ t in Ioi 0, F t * cexp (w * t * I) = -(2 * k - w * I) := by
    intro w
    set Φ : ℝ → ℂ := fun t => cexp (w * t * I) * (F' t + (2 * k - w * I) * F t) with hΦ
    have hΦd : ∀ t : ℝ, HasDerivAt Φ
        (((w : ℂ) ^ 2 - (δ : ℂ) ^ 2 + 2 * k * w * I) * (F t * cexp (w * t * I))) t := by
      intro t
      have he : HasDerivAt (fun t : ℝ => cexp (w * t * I)) (cexp (w * t * I) * (w * I)) t := by
        have h := ((((hasDerivAt_id (t : ℂ)).const_mul (w : ℂ)).mul_const I).cexp).comp_ofReal
        simpa using h
      refine (he.mul ((hF' t).add ((hF t).const_mul (2 * k - w * I)))).congr_deriv ?_
      simp only [Pi.add_apply]
      linear_combination (-(cexp (w * t * I) * F t * (w : ℂ) ^ 2)) * I_sq
    have hlim : Tendsto Φ atTop (𝓝 0) := by
      have hbound : Tendsto (fun t => C * Real.exp (-α * t)
          + ‖(2 : ℂ) * k - w * I‖ * (C * Real.exp (-α * t))) atTop (𝓝 0) := by
        have h : Tendsto (fun t => Real.exp (-α * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))
        simpa using (h.const_mul C).add ((h.const_mul C).const_mul ‖(2 : ℂ) * k - w * I‖)
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_ge_atTop 0] with t ht
      have e : ‖cexp (w * t * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
      rw [hΦ, norm_mul, e, one_mul]
      refine (norm_add_le _ _).trans (add_le_add (hb t ht).2 ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb t ht).1 (norm_nonneg _)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hΦd t)
      ((hiF w).const_mul _) hlim
    rw [integral_const_mul] at h
    rw [h]
    simp [hΦ, h0, h1]
  have hD := exchangeDenominator_pos hk.ne' hδ ω
  have hcos : ∫ t in Ioi 0, F t * Real.cos (ω * t)
      = ((2 * k * δ ^ 2 / ((ω ^ 2 - δ ^ 2) ^ 2 + 4 * k ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
    have hsum : ∫ t in Ioi 0, F t * Real.cos (ω * t)
        = ((∫ t in Ioi 0, F t * cexp (ω * t * I))
          + ∫ t in Ioi 0, F t * cexp ((-ω : ℝ) * t * I)) / 2 := by
      rw [← integral_add (hiF ω) (hiF (-ω)), ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [ofReal_cos, ofReal_mul, Complex.cos, ofReal_neg, neg_mul]
      ring
    have hp := hL ω
    have hm := hL (-ω)
    rw [ofReal_neg] at hm
    rw [hsum, ofReal_neg]
    set P := ∫ t in Ioi 0, F t * cexp (ω * t * I)
    set M := ∫ t in Ioi 0, F t * cexp (-(ω : ℂ) * t * I)
    have hDc : ((ω : ℂ) ^ 2 - (δ : ℂ) ^ 2) ^ 2 + 4 * (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast hD.ne'
    push_cast
    rw [eq_div_iff hDc]
    linear_combination (((ω : ℂ) ^ 2 - (δ : ℂ) ^ 2 - 2 * k * ω * I) / 2) * hp
      + (((ω : ℂ) ^ 2 - (δ : ℂ) ^ 2 + 2 * k * ω * I) / 2) * hm
      + (2 * (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (P + M) - 2 * k * (ω : ℂ) ^ 2) * I_sq
  have hint : IntegrableOn (fun t => F t * (Real.cos (ω * t) : ℂ)) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul C)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (hb t (le_of_lt ht)).1
  have hre : ∫ t in Ioi 0, (twoSiteSignal k δ t).re * Real.cos (ω * t)
      = (∫ t in Ioi 0, F t * Real.cos (ω * t)).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [twoSiteSignal_eq_of_solves hk.le hδ hF hF' h0 h1 (le_of_lt ht), RCLike.re_eq_complex_re,
      re_mul_ofReal]
  rw [twoSiteLine, hre, hcos, ofReal_re, exchangeLine]
  field_simp

/-- **The area of the line is `1`.** -/
theorem integral_exchangeLine (hk : 0 < k) (hδ : δ ≠ 0) : ∫ ω, exchangeLine k δ ω = 1 := by
  obtain ⟨F, F', hF, hF', h0, h1, C, α, hα, hb⟩ := exists_decaying_solution hk hδ
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  set f : ℝ → ℝ := fun t => (F t).re with hf
  have hfc : Continuous f := continuous_re.comp hFc
  have hfi : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).const_mul C)
      hfc.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    exact (abs_re_le_norm _).trans (hb t (le_of_lt ht)).1
  have hC : ∀ ω, ∫ t in Ioi 0, f t * Real.cos (ω * t) = Real.pi * exchangeLine k δ ω := by
    intro ω
    rw [← twoSiteLine_eq hk hδ, twoSiteLine, mul_inv_cancel_left₀ Real.pi_ne_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [twoSiteSignal_eq_of_solves hk.le hδ hF hF' h0 h1 (le_of_lt ht)]
  have hint : Integrable (exchangeLine k δ) := by
    set c : ℝ := min (min (δ ^ 4 / 4) (2 * k ^ 2 * δ ^ 2)) (δ ^ 4) / (1 + 2 * δ ^ 2) with hc
    have hδ2 := pow_two_pos_of_ne_zero hδ
    have hδ4 : 0 < δ ^ 4 := by positivity
    have hc0 : 0 < c :=
      div_pos (lt_min (lt_min (by positivity) (by positivity)) hδ4) (by positivity)
    have hD : ∀ ω : ℝ, c * (1 + ω ^ 2) ≤ (ω ^ 2 - δ ^ 2) ^ 2 + 4 * k ^ 2 * ω ^ 2 := by
      intro ω
      have hcm : c * (1 + 2 * δ ^ 2) = min (min (δ ^ 4 / 4) (2 * k ^ 2 * δ ^ 2)) (δ ^ 4) := by
        rw [hc, div_mul_cancel₀ _ (by positivity)]
      have hm1 := (min_le_left (min (δ ^ 4 / 4) (2 * k ^ 2 * δ ^ 2)) (δ ^ 4)).trans
        (min_le_left _ _)
      have hm2 := (min_le_left (min (δ ^ 4 / 4) (2 * k ^ 2 * δ ^ 2)) (δ ^ 4)).trans
        (min_le_right _ _)
      have hm3 := min_le_right (min (δ ^ 4 / 4) (2 * k ^ 2 * δ ^ 2)) (δ ^ 4)
      rw [← hcm] at hm1 hm2 hm3
      have hx := sq_nonneg ω
      set x := ω ^ 2 with hxd
      have hkx : 0 ≤ 4 * k ^ 2 * x := by positivity
      rcases le_total x (2 * δ ^ 2) with h | h
      · have h2 : c * (1 + x) ≤ c * (1 + 2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0.le
        rcases le_total x (δ ^ 2 / 2) with h3 | h3
        · have h4 : (δ ^ 2 / 2) ^ 2 ≤ (x - δ ^ 2) ^ 2 := by
            rw [← neg_sq (x - δ ^ 2)]
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith
        · have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * k ^ 2)
          nlinarith [sq_nonneg (x - δ ^ 2)]
      · have h2 : c * (1 + x) * (1 + 2 * δ ^ 2) ≤ δ ^ 4 * (1 + x) := by
          have h3 := mul_le_mul_of_nonneg_right hm3 (by positivity : (0 : ℝ) ≤ 1 + x)
          linarith
        have h4 : δ ^ 4 * (1 + x) ≤ (x - δ ^ 2) ^ 2 * (1 + 2 * δ ^ 2) := by
          nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg hx hδ2.le),
            mul_nonneg (mul_nonneg hδ2.le hx) (sub_nonneg.2 h),
            mul_nonneg (pow_nonneg hδ2.le 2) (sub_nonneg.2 h)]
        have h5 := le_of_mul_le_mul_right (h2.trans h4) (by positivity)
        linarith
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * k * δ ^ 2 / (Real.pi * c)))
      (Measurable.aestronglyMeasurable (by unfold exchangeLine; fun_prop))
      (ae_of_all _ fun ω => ?_)
    have hD' := exchangeDenominator_pos hk.ne' hδ ω
    have hnn : 0 ≤ exchangeLine k δ ω := by
      unfold exchangeLine
      positivity
    have e : 2 * k * δ ^ 2 / (Real.pi * c) * (1 + ω ^ 2)⁻¹
        = 2 * k * δ ^ 2 / (Real.pi * (c * (1 + ω ^ 2))) := by
      have := hc0.ne'
      have : (1 : ℝ) + ω ^ 2 ≠ 0 := by positivity
      field_simp
    rw [Real.norm_of_nonneg hnn, e, exchangeLine]
    gcongr
    exact hD ω
  have h := integral_cosineTransform hfc hfi (by
    simp only [hC]
    exact hint.const_mul _)
  simp only [hC, integral_const_mul] at h
  have hf0 : f 0 = 1 := by simp [hf, h0]
  rw [hf0] at h
  exact mul_left_cancel₀ Real.pi_ne_zero h

/-! ### Coalescence and narrowing -/

private theorem exchangeLine_le_iff (hk : 0 < k) (hδ : δ ≠ 0) (ω ω' : ℝ) :
    exchangeLine k δ ω' ≤ exchangeLine k δ ω
      ↔ (ω ^ 2 - (δ ^ 2 - 2 * k ^ 2)) ^ 2 ≤ (ω' ^ 2 - (δ ^ 2 - 2 * k ^ 2)) ^ 2 := by
  have e : ∀ x : ℝ, (x ^ 2 - δ ^ 2) ^ 2 + 4 * k ^ 2 * x ^ 2
      = (x ^ 2 - (δ ^ 2 - 2 * k ^ 2)) ^ 2 + (δ ^ 4 - (δ ^ 2 - 2 * k ^ 2) ^ 2) := fun x => by ring
  have hn : 0 < 2 * k * δ ^ 2 := by
    have := pow_two_pos_of_ne_zero hδ
    positivity
  unfold exchangeLine
  rw [div_le_div_iff_of_pos_left hn (mul_pos Real.pi_pos (exchangeDenominator_pos hk.ne' hδ _))
    (mul_pos Real.pi_pos (exchangeDenominator_pos hk.ne' hδ _)),
    mul_le_mul_iff_right₀ Real.pi_pos, e, e, add_le_add_iff_right]

/-- A local maximum of the line is at `0` or at `ω² = δ² - 2k²`. -/
private theorem of_isLocalMax (hk : 0 < k) (hδ : δ ≠ 0) (h : IsLocalMax (exchangeLine k δ) ω) :
    ω = 0 ∨ ω ^ 2 = δ ^ 2 - 2 * k ^ 2 := by
  set q : ℝ → ℝ := fun x => (x ^ 2 - (δ ^ 2 - 2 * k ^ 2)) ^ 2 with hq
  have hmin : IsLocalMin q ω := h.mono fun x hx => (exchangeLine_le_iff hk hδ ω x).1 hx
  have hd : HasDerivAt q (2 * (ω ^ 2 - (δ ^ 2 - 2 * k ^ 2)) * (2 * ω)) ω := by
    refine (((hasDerivAt_pow 2 ω).sub_const _).fun_pow 2).congr_deriv ?_
    push_cast
    ring
  have h0 := hmin.hasDerivAt_eq_zero hd
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inr (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero))
  · exact Or.inl ((mul_eq_zero.1 h1).resolve_left two_ne_zero)

/-- **Slow exchange**, `2k² < δ²`: the line has exactly two maxima, at `ω² = δ² - 2k²`. -/
theorem isLocalMax_exchangeLine_two (hk : 0 < k) (h : 2 * k ^ 2 < δ ^ 2) :
    IsLocalMax (exchangeLine k δ) ω ↔ ω ^ 2 = δ ^ 2 - 2 * k ^ 2 := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := sq_nonneg k
    nlinarith
  constructor
  · intro hmax
    rcases of_isLocalMax hk hδ hmax with rfl | h1
    · -- `0` is not a maximum: nearby frequencies absorb more
      exfalso
      set x₀ := δ ^ 2 - 2 * k ^ 2 with hx0
      have hx : 0 < x₀ := sub_pos.2 h
      have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), (0 - x₀) ^ 2 ≤ (y ^ 2 - x₀) ^ 2 :=
        hmax.mono fun y hy => by
          simpa only [zero_pow two_ne_zero] using (exchangeLine_le_iff hk hδ 0 y).1 hy
      have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), y ^ 2 < x₀ :=
        (continuous_pow 2).continuousAt.eventually_lt_const (by simpa using hx)
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (((h1.and h2).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hy : 0 < y ^ 2 := pow_pos hy3 2
      nlinarith
    · exact h1
  · intro h1
    refine Eventually.of_forall fun x => (exchangeLine_le_iff hk hδ ω x).2 ?_
    rw [h1, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- **Fast exchange**, `2k² ≥ δ²`: the two lines have merged into one with its maximum at `0`. -/
theorem isLocalMax_exchangeLine_one (hk : 0 < k) (hδ : δ ≠ 0) (h : δ ^ 2 ≤ 2 * k ^ 2) :
    IsLocalMax (exchangeLine k δ) ω ↔ ω = 0 := by
  constructor
  · intro hmax
    rcases of_isLocalMax hk hδ hmax with h1 | h1
    · exact h1
    · exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg ω))
  · rintro rfl
    refine Eventually.of_forall fun x => (exchangeLine_le_iff hk hδ 0 x).2 ?_
    rw [zero_pow two_ne_zero]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h), sq_nonneg (x ^ 2)]

/-- **Motional narrowing**: for fast exchange the line is a Lorentzian of the half width
`δ²/(2k)`. -/
theorem tendsto_exchangeLine_narrow (hδ : δ ≠ 0) (x : ℝ) :
    Tendsto (fun k => δ ^ 2 / (2 * k) * exchangeLine k δ (δ ^ 2 / (2 * k) * x)) atTop
      (𝓝 (1 / (Real.pi * (1 + x ^ 2)))) := by
  have ha : Tendsto (fun k : ℝ => δ ^ 2 / (2 * k) * x) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := δ ^ 2)).div_atTop
      ((tendsto_id (α := ℝ)).const_mul_atTop two_pos)
    simpa using h.mul_const x
  have hden : Tendsto (fun k : ℝ => Real.pi * (((δ ^ 2 / (2 * k) * x) ^ 2 - δ ^ 2) ^ 2
      + δ ^ 4 * x ^ 2)) atTop (𝓝 (Real.pi * (δ ^ 4 * (1 + x ^ 2)))) := by
    have h := ((((ha.pow 2).sub_const (δ ^ 2)).pow 2).add_const (δ ^ 4 * x ^ 2)).const_mul Real.pi
    have e : Real.pi * (((0 : ℝ) ^ 2 - δ ^ 2) ^ 2 + δ ^ 4 * x ^ 2)
        = Real.pi * (δ ^ 4 * (1 + x ^ 2)) := by ring
    rwa [e] at h
  have h4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ
  have hx : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have h := (tendsto_const_nhds (x := δ ^ 4)).div hden
    (mul_ne_zero Real.pi_ne_zero (mul_ne_zero h4 hx))
  have e : δ ^ 4 / (Real.pi * (δ ^ 4 * (1 + x ^ 2))) = 1 / (Real.pi * (1 + x ^ 2)) := by
    have := Real.pi_ne_zero
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' := hk.ne'
  have e2 : 4 * k ^ 2 * (δ ^ 2 / (2 * k) * x) ^ 2 = δ ^ 4 * x ^ 2 := by
    field_simp
    ring
  have e3 : δ ^ 2 / (2 * k) * (2 * k * δ ^ 2) = δ ^ 4 := by
    field_simp
  simp only [exchangeLine, Pi.div_apply, e2]
  rw [← mul_div_assoc, e3]

end PhysicsMath.QuantumMechanics.MagneticResonance
