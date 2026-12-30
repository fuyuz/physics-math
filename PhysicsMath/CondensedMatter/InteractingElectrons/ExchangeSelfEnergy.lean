module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.CondensedMatter.ElectronResponse.LindhardFunction
public import PhysicsMath.Mathematics.AngularBallIntegrals

/-!
# The exchange energy of an electron in the electron gas

Plane waves in three dimensions, spin ½, filled up to the Fermi momentum `k_F`, with the Coulomb
repulsion `g/r`, `g = e²/4π`, whose Fourier transform is `4πg/q²`. In the approximation of Hartree
and Fock the direct term cancels against the neutralizing background, and the energy of an
electron of momentum `ħk` is

`ε(k) = ħ²k²/2m - ∫_{|k'|<k_F} d³k'/(2π)³ · 4πg/|k - k'|² = ħ²k²/2m - (2 g k_F/π) F(k/k_F)`

with Lindhard's function `F`. The exchange term is lowest at `k = 0`, and its slope is infinite at
`k_F`: a known defect of the approximation, which screening removes.

## Physical assumptions
- **The approximation of Hartree and Fock** for plane waves, and the form of the momentum sum in
  the limit of large volume, `∑_{k'} → V ∫ d³k'/(2π)³`. Both are inputs, they are not derived
  here from `QuantumMechanics/ManyElectrons/`, which treats a finite basis.
- A neutralizing uniform background, which cancels the direct term.

## Main definitions
- `exchangeSelfEnergy g k_F k`, `hartreeFockLevel ħ m g k_F k`

## Main results
- `integrableOn_inv_norm_sub_sq`, `integral_ball_inv_norm_sub_sq`
- `exchangeSelfEnergy_eq`, `exchangeSelfEnergy_zero`
- `exchangeSelfEnergy_zero_le`
- `tendsto_deriv_exchange`: **the slope is infinite at the Fermi surface**

## References
- V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*,
  Z. Phys. 61, 126 (1930)
- F. Bloch, *Bemerkung zur Elektronentheorie des Ferromagnetismus und der elektrischen
  Leitfähigkeit*, Z. Phys. 57, 545 (1929)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.InteractingElectrons

open MeasureTheory Set Filter intervalIntegral Metric
open PhysicsMath.CondensedMatter.ElectronResponse PhysicsMath.Mathematics
open scoped Real Topology ENNReal InnerProductSpace

/-- Momentum space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The antiderivative of `(r/K) log |(K + r)/(K - r)|`. -/
private noncomputable def primitive (K r : ℝ) : ℝ :=
  ((r ^ 2 - K ^ 2) * (Real.log (K + r) - Real.log (K - r)) / 2 + K * r) / K

private theorem continuous_primitive' (K : ℝ) : Continuous (primitive K) := by
  have e : primitive K = fun r => (((r - K) * ((r + K) * Real.log (r + K))
      - (r + K) * ((r - K) * Real.log (r - K))) / 2 + K * r) / K := by
    funext r
    rw [primitive, add_comm K r, show K - r = -(r - K) by ring, Real.log_neg_eq_log]
    ring
  rw [e]
  have h : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h1 : Continuous fun r : ℝ => (r + K) * Real.log (r + K) :=
    h.comp (continuous_id.add continuous_const)
  have h2 : Continuous fun r : ℝ => (r - K) * Real.log (r - K) :=
    h.comp (continuous_id.sub continuous_const)
  fun_prop

private theorem intervalIntegrable_radial (K a b : ℝ) :
    IntervalIntegrable (fun r => r / K * (Real.log (K + r) - Real.log (K - r))) volume a b := by
  have h1 : IntervalIntegrable (fun r => Real.log (K + r)) volume a b := by
    simpa using (intervalIntegrable_log' (a := K + a) (b := K + b)).comp_add_left K
  have h2 : IntervalIntegrable (fun r => Real.log (K - r)) volume a b := by
    simpa using (intervalIntegrable_log' (a := K - a) (b := K - b)).comp_sub_left K
  exact (h1.sub h2).continuousOn_mul (by fun_prop)

private theorem integral_radial {K kF : ℝ} (hK : K ≠ 0) (hkF : 0 ≤ kF) :
    ∫ r in (0 : ℝ)..kF, r / K * (Real.log (K + r) - Real.log (K - r))
      = primitive K kF - primitive K 0 := by
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ hkF
    (s := {K, -K}) ((countable_singleton _).insert _) (continuous_primitive' K).continuousOn
    (fun r hr => ?_) (intervalIntegrable_radial K _ _)
  have h1 : K + r ≠ 0 := fun h => hr.2 (Or.inr (mem_singleton_iff.2 (by linarith)))
  have h2 : K - r ≠ 0 := fun h => hr.2 (Or.inl (by linarith))
  have l1 := ((hasDerivAt_id r).const_add K).log h1
  have l2 := ((hasDerivAt_id r).const_sub K).log h2
  have d := ((((hasDerivAt_pow 2 r).sub_const (K ^ 2)).mul (l1.sub l2)).div_const 2).add
    ((hasDerivAt_id r).const_mul K) |>.div_const K
  refine d.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  push_cast
  ring

/-- `∫_{-1}^{1} dz/(K² + r² - 2Krz)`, away from `r = K`. -/
private theorem integral_angle {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (h : K ≠ r) :
    ∫ z in (-1 : ℝ)..1, (K ^ 2 + r ^ 2 - 2 * K * r * z)⁻¹
      = (Real.log (K + r) - Real.log (K - r)) / (K * r) := by
  have pos : ∀ z ∈ uIcc (-1 : ℝ) 1, 0 < K ^ 2 + r ^ 2 - 2 * K * r * z := by
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    have h1 : 0 < (K - r) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 h)
    nlinarith [mul_nonneg (mul_nonneg hK.le hr.le) (sub_nonneg.2 hz.2)]
  have hd : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun z => -Real.log (K ^ 2 + r ^ 2 - 2 * K * r * z) / (2 * K * r))
      (K ^ 2 + r ^ 2 - 2 * K * r * z)⁻¹ z := by
    intro z hz
    have d := (((hasDerivAt_id z).const_mul (2 * K * r)).const_sub (K ^ 2 + r ^ 2)).log
      (pos z hz).ne'
    refine (d.neg.div_const (2 * K * r)).congr_deriv ?_
    have := (pos z hz).ne'
    simp only [id]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
    (ContinuousOn.inv₀ (by fun_prop) fun z hz => (pos z hz).ne'))]
  have e1 : K ^ 2 + r ^ 2 - 2 * K * r * 1 = (K - r) ^ 2 := by ring
  have e2 : K ^ 2 + r ^ 2 - 2 * K * r * -1 = (K + r) ^ 2 := by ring
  rw [e1, e2, Real.log_pow, Real.log_pow]
  push_cast
  field_simp
  ring

/-- The radial integral that remains after the integration over the angle. -/
private theorem lintegral_radial {K kF : ℝ} (hK : 0 ≤ K) (hkF : 0 < kF) {L : ℝ}
    (hL : L = if K = 0 then 2 * kF
      else primitive K kF - primitive K 0) :
    0 ≤ L ∧ ∫⁻ r in Ioo (0 : ℝ) kF, ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal (K ^ 2 + r ^ 2 - 2 * K * r * z)⁻¹
      = ENNReal.ofReal L := by
  rcases hK.eq_or_lt with rfl | hK0
  · rw [ite_eq_left rfl] at hL
    subst hL
    refine ⟨by positivity, ?_⟩
    have : ∀ r ∈ Ioo (0 : ℝ) kF, ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((0 : ℝ) ^ 2 + r ^ 2 - 2 * 0 * r * z)⁻¹ = 2 := by
      intro r hr
      have r0 : 0 < r ^ 2 := pow_pos hr.1 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
        zero_mul, sub_zero, setLIntegral_const, Real.volume_Ioo]
      rw [mul_comm, mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 r0.le),
        inv_mul_cancel₀ r0.ne', ENNReal.ofReal_one, one_mul]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioo this, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · rw [ite_eq_right hK0.ne'] at hL
    set f := fun r : ℝ => r / K * (Real.log (K + r) - Real.log (K - r)) with hf
    have nonneg : ∀ r, 0 ≤ r → K ≠ r → 0 ≤ f r := by
      intro r hr h
      have le : Real.log (K - r) ≤ Real.log (K + r) := by
        rw [← Real.log_abs (K - r), ← Real.log_abs (K + r)]
        refine Real.log_le_log (abs_pos.2 (sub_ne_zero.2 h)) ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ K + r)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact mul_nonneg (div_nonneg hr hK0.le) (sub_nonneg.2 le)
    have int : IntegrableOn f (Ioo 0 kF) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hkF.le).1 (intervalIntegrable_radial K _ _)
    have val : ∫ r in Ioo (0 : ℝ) kF, f r = L := by
      rw [hL, ← integral_radial hK0.ne' hkF.le, intervalIntegral.integral_of_le hkF.le,
        integral_Ioc_eq_integral_Ioo]
    have ae : ∀ᵐ r : ℝ, r ≠ K := Measure.ae_ne volume K
    have nn : 0 ≤ᵐ[volume.restrict (Ioo 0 kF)] f :=
      (ae_restrict_iff' measurableSet_Ioo).2 (by
        filter_upwards [ae] with r hrK hr using nonneg r hr.1.le hrK.symm)
    refine ⟨val ▸ integral_nonneg_of_ae nn, ?_⟩
    rw [← val, ofReal_integral_eq_lintegral_ofReal int nn]
    refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
    filter_upwards [ae] with r hrK hr
    have pos : ∀ z ∈ Icc (-1 : ℝ) 1, 0 < K ^ 2 + r ^ 2 - 2 * K * r * z := by
      intro z hz
      have h1 : 0 < (r - K) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 hrK)
      nlinarith [mul_nonneg (mul_nonneg hK0.le hr.1.le) (sub_nonneg.2 hz.2)]
    have cont : ContinuousOn (fun z => (K ^ 2 + r ^ 2 - 2 * K * r * z)⁻¹) (Icc (-1) 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun z hz => (pos z hz).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun z hz =>
          (inv_pos.2 (pos z (Ioo_subset_Icc_self hz))).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_angle hK0 hr.1 hrK.symm, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have := hr.1.ne'
    simp only [hf]
    field_simp

/-- The integral of `1/|k - q|²` over the Fermi ball, as a lower integral. -/
private theorem lintegral_ball_inv {kF : ℝ} (hkF : 0 < kF) (k : E₃) {L : ℝ}
    (hL : L = if ‖k‖ = 0 then 2 * kF
      else primitive ‖k‖ kF - primitive ‖k‖ 0) :
    0 ≤ L ∧ ∫⁻ q in ball (0 : E₃) kF, ENNReal.ofReal (‖k - q‖ ^ 2)⁻¹
      = ENNReal.ofReal (2 * π * L) := by
  obtain ⟨u, hu, hk⟩ : ∃ u : E₃, ‖u‖ = 1 ∧ k = ‖k‖ • u := by
    by_cases h : k = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · refine ⟨‖k‖⁻¹ • k, norm_smul_inv_norm h, ?_⟩
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  set K := ‖k‖ with hK
  set F : ℝ → ℝ → ℝ≥0∞ := fun r z =>
    if r < kF then ENNReal.ofReal (K ^ 2 + r ^ 2 - 2 * K * r * z)⁻¹ else 0 with hF
  have mF : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    fun_prop
  have point : ∀ q : E₃, (ball (0 : E₃) kF).indicator
      (fun q => ENNReal.ofReal (‖k - q‖ ^ 2)⁻¹) q = F ‖q‖ (⟪u, q⟫_ℝ / ‖q‖) := by
    intro q
    have dist : ‖k - q‖ ^ 2 = K ^ 2 + ‖q‖ ^ 2 - 2 * K * ‖q‖ * (⟪u, q⟫_ℝ / ‖q‖) := by
      have e : ‖q‖ * (⟪u, q⟫_ℝ / ‖q‖) = ⟪u, q⟫_ℝ := by
        rcases eq_or_ne q 0 with rfl | hq
        · simp
        · rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hq)]
      rw [mul_assoc (2 * K), e, norm_sub_sq_real, ← hK]
      conv_lhs => rw [hk, real_inner_smul_left]
      ring
    simp only [indicator, mem_ball_zero_iff, hF, dist]
  have main := lintegral_norm_angle mF hu
  have lhs : ∫⁻ q in ball (0 : E₃) kF, ENNReal.ofReal (‖k - q‖ ^ 2)⁻¹
      = ∫⁻ q : E₃, F ‖q‖ (⟪u, q⟫_ℝ / ‖q‖) := by
    rw [← lintegral_indicator measurableSet_ball]
    exact lintegral_congr point
  obtain ⟨L0, rad⟩ := lintegral_radial (hK ▸ norm_nonneg k) hkF hL
  refine ⟨L0, ?_⟩
  rw [lhs, main, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π), ← rad]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo 0 kF
  · rw [indicator_of_mem hr, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr.1)]
    simp only [hF, ite_eq_left hr.2]
  · rw [indicator_of_notMem hr]
    refine indicator_apply_eq_zero.2 fun h0 => ?_
    have : ¬r < kF := fun h => hr ⟨h0, h⟩
    simp only [hF, ite_eq_right this, lintegral_zero, mul_zero]

/-- `1/|k - q|²` is integrable over the Fermi ball. -/
theorem integrableOn_inv_norm_sub_sq {kF : ℝ} (hkF : 0 < kF) (k : E₃) :
    IntegrableOn (fun q : E₃ => (‖k - q‖ ^ 2)⁻¹) (ball 0 kF) := by
  have m : Measurable fun q : E₃ => (‖k - q‖ ^ 2)⁻¹ := by fun_prop
  refine (lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable
    (ae_of_all _ fun q => inv_nonneg.2 (sq_nonneg _))).1 ?_
  rw [(lintegral_ball_inv hkF k rfl).2]
  exact ENNReal.ofReal_ne_top

private theorem integral_ball_eq {kF : ℝ} (hkF : 0 < kF) (k : E₃) {L : ℝ}
    (hL : L = if ‖k‖ = 0 then 2 * kF else primitive ‖k‖ kF - primitive ‖k‖ 0) :
    ∫ q in ball (0 : E₃) kF, (‖k - q‖ ^ 2)⁻¹ = 2 * π * L := by
  obtain ⟨L0, h⟩ := lintegral_ball_inv hkF k hL
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => inv_nonneg.2 (sq_nonneg _))
    (integrableOn_inv_norm_sub_sq hkF k).1, h, ENNReal.toReal_ofReal (by positivity)]

/-- **The integral over the Fermi ball**: `∫_{|q|<k_F} d³q/|k - q|² = 4π k_F F(|k|/k_F)` with
Lindhard's function `F`. -/
theorem integral_ball_inv_norm_sub_sq {kF : ℝ} (hkF : 0 < kF) {k : E₃} (hk : k ≠ 0) :
    ∫ q in ball (0 : E₃) kF, (‖k - q‖ ^ 2)⁻¹ = 4 * π * kF * lindhardF (‖k‖ / kF) := by
  have K0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  rw [integral_ball_eq hkF k rfl, ite_eq_right K0.ne']
  set K := ‖k‖ with hK
  have e : primitive K kF - primitive K 0
      = ((kF ^ 2 - K ^ 2) * (Real.log (K + kF) - Real.log (K - kF)) / 2 + K * kF) / K := by
    simp [primitive]
  rcases eq_or_ne K kF with h | h
  · have h1 : lindhardF (K / kF) = 1 / 2 := by rw [h, div_self hkF.ne', lindhardF_one]
    rw [e, h1, h, sub_self, zero_mul, zero_div, zero_add, mul_div_cancel_left₀ _ hkF.ne']
    ring
  have hlog : Real.log |(1 + K / kF) / (1 - K / kF)|
      = Real.log (K + kF) - Real.log (K - kF) := by
    have h2 : kF - K ≠ 0 := sub_ne_zero.2 h.symm
    have r : (1 + K / kF) / (1 - K / kF) = (K + kF) / (kF - K) := by
      have e1 : 1 + K / kF = (K + kF) / kF := by
        field_simp
        ring
      have e2 : 1 - K / kF = (kF - K) / kF := by field_simp
      rw [e1, e2, div_div_div_cancel_right₀ hkF.ne']
    rw [r, Real.log_abs, Real.log_div (by positivity) h2, ← Real.log_neg_eq_log (kF - K), neg_sub]
  rw [e, lindhardF, hlog]
  have := hkF.ne'
  have := K0.ne'
  field_simp
  ring

/-- At `k = 0` the integral is `4π k_F`. -/
theorem integral_ball_inv_norm_sq {kF : ℝ} (hkF : 0 < kF) :
    ∫ q in ball (0 : E₃) kF, (‖q‖ ^ 2)⁻¹ = 4 * π * kF := by
  have := integral_ball_eq hkF (0 : E₃) rfl
  rw [ite_eq_left (norm_zero)] at this
  simp only [zero_sub, norm_neg] at this
  rw [this]
  ring

/-! ### The energy of an electron -/

/-- The **exchange energy of an electron** of wave vector `k`:
`-∫_{|q|<k_F} d³q/(2π)³ · 4πg/|k - q|²`. -/
noncomputable def exchangeSelfEnergy (g kF : ℝ) (k : E₃) : ℝ :=
  -(∫ q in ball (0 : E₃) kF, 4 * π * g * (‖k - q‖ ^ 2)⁻¹) / (2 * π) ^ 3

/-- The energy of an electron in the approximation of Hartree and Fock. -/
noncomputable def hartreeFockLevel (ħ m g kF : ℝ) (k : E₃) : ℝ :=
  ħ ^ 2 * ‖k‖ ^ 2 / (2 * m) + exchangeSelfEnergy g kF k

private theorem exchangeSelfEnergy_eq_integral (g kF : ℝ) (k : E₃) :
    exchangeSelfEnergy g kF k
      = -(g / (2 * π ^ 2)) * ∫ q in ball (0 : E₃) kF, (‖k - q‖ ^ 2)⁻¹ := by
  rw [exchangeSelfEnergy, MeasureTheory.integral_const_mul]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The exchange energy**: `-(2 g k_F/π) F(|k|/k_F)`. -/
theorem exchangeSelfEnergy_eq (g : ℝ) {kF : ℝ} (hkF : 0 < kF) {k : E₃} (hk : k ≠ 0) :
    exchangeSelfEnergy g kF k = -(2 * g * kF / π) * lindhardF (‖k‖ / kF) := by
  rw [exchangeSelfEnergy_eq_integral, integral_ball_inv_norm_sub_sq hkF hk]
  have := Real.pi_ne_zero
  field_simp
  ring

theorem exchangeSelfEnergy_zero (g : ℝ) {kF : ℝ} (hkF : 0 < kF) :
    exchangeSelfEnergy g kF 0 = -(2 * g * kF / π) := by
  rw [exchangeSelfEnergy_eq_integral]
  simp only [zero_sub, norm_neg]
  rw [integral_ball_inv_norm_sq hkF]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Lindhard's function is below its value at zero. -/
theorem lindhardF_le_one {x : ℝ} (hx : 0 < x) : lindhardF x ≤ 1 := by
  refine ge_of_tendsto (tendsto_lindhardF_zero.mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact (strictAntiOn_lindhardF hy.1 hx hy.2).le

/-- **The exchange energy is lowest at `k = 0`.** -/
theorem exchangeSelfEnergy_zero_le {g kF : ℝ} (hg : 0 ≤ g) (hkF : 0 < kF) (k : E₃) :
    exchangeSelfEnergy g kF 0 ≤ exchangeSelfEnergy g kF k := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact le_rfl
  rw [exchangeSelfEnergy_zero g hkF, exchangeSelfEnergy_eq g hkF hk, neg_mul, neg_le_neg_iff]
  exact mul_le_of_le_one_right (by positivity)
    (lindhardF_le_one (div_pos (norm_pos_iff.2 hk) hkF))

/-- **The slope of the exchange energy `-(2 g k_F/π) F(p/k_F)` is infinite at `p = k_F`.** -/
theorem tendsto_deriv_exchange {g kF : ℝ} (hg : 0 < g) (hkF : 0 < kF) :
    Tendsto (deriv fun p => -(2 * g * kF / π) * lindhardF (p / kF)) (𝓝[≠] kF) atTop := by
  have c : 0 < 2 * g / π := by positivity
  have e : (deriv fun p => -(2 * g * kF / π) * lindhardF (p / kF))
      = fun p => -(2 * g / π) * deriv lindhardF (p / kF) := by
    funext p
    have h := deriv_comp_mul_left (kF⁻¹) lindhardF p
    simp only [inv_mul_eq_div, smul_eq_mul] at h
    rw [deriv_const_mul_field, h]
    have := hkF.ne'
    field_simp
  rw [e]
  refine Tendsto.const_mul_atBot_of_neg (neg_neg_of_pos c)
    (tendsto_deriv_lindhardF_one.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · have h : Tendsto (fun p => p / kF) (𝓝 kF) (𝓝 (kF / kF)) :=
      (continuous_id.div_const kF).tendsto kF
    rw [div_self hkF.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact fun h => hp ((div_eq_one_iff_eq hkF.ne').1 h)

end PhysicsMath.CondensedMatter.InteractingElectrons
