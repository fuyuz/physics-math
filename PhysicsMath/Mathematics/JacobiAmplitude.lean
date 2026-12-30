module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The amplitude of Jacobi

For `|k| < 1` the elliptic integral of the first kind `F(u) = ∫_0^u dψ/√(1 - k² sin² ψ)` increases
strictly from `-∞` to `∞`. Its inverse is Jacobi's amplitude `am`. Pure analysis; no physical
assumption is used.

## Main results
- `hasDerivAt_jacobiAm`: `am' = √(1 - k² sin² am)`
- `ellipticF_pi`: `F(π) = 2 F(π/2)`
- `log_le_ellipticF`: `F(π/2)` grows without bound as `k² → 1`
- `continuousOn_ellipticF_modulus`, `pi_div_two_lt_ellipticF`: the quarter period `F(π/2)` as a
  function of the modulus
-/

@[expose] public section

open Real Set intervalIntegral MeasureTheory

namespace PhysicsMath.Mathematics

variable {k u x : ℝ}

/-- The elliptic integral of the first kind `F(u) = ∫_0^u dψ/√(1 - k² sin² ψ)`. -/
noncomputable def ellipticF (k u : ℝ) : ℝ := ∫ ψ in (0 : ℝ)..u, (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹

private theorem radicand_pos (hk : k ^ 2 < 1) (ψ : ℝ) : 0 < 1 - k ^ 2 * sin ψ ^ 2 :=
  sub_pos.2 ((mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one ψ)).trans_lt hk)

private theorem continuous_integrand (hk : k ^ 2 < 1) :
    Continuous fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ :=
  (by fun_prop : Continuous fun ψ => √(1 - k ^ 2 * sin ψ ^ 2)).inv₀
    fun ψ => (sqrt_pos.2 (radicand_pos hk ψ)).ne'

private theorem one_le_integrand (hk : k ^ 2 < 1) (ψ : ℝ) :
    1 ≤ (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ :=
  (one_le_inv₀ (sqrt_pos.2 (radicand_pos hk ψ))).2
    (sqrt_le_one.2 (sub_le_self _ (mul_nonneg (sq_nonneg k) (sq_nonneg _))))

theorem ellipticF_zero (k : ℝ) : ellipticF k 0 = 0 := integral_same

theorem hasDerivAt_ellipticF (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (ellipticF k) (√(1 - k ^ 2 * sin u ^ 2))⁻¹ u :=
  (continuous_integrand hk).integral_hasStrictDerivAt 0 u |>.hasDerivAt

private theorem sub_le_ellipticF_sub (hk : k ^ 2 < 1) {a b : ℝ} (h : a ≤ b) :
    b - a ≤ ellipticF k b - ellipticF k a := by
  have hi := (continuous_integrand hk).intervalIntegrable (μ := volume)
  rw [ellipticF, ellipticF, integral_interval_sub_left (hi 0 b) (hi 0 a)]
  have h1 := integral_mono_on h (continuous_const.intervalIntegrable _ _) (hi a b)
    fun ψ _ => one_le_integrand hk ψ
  simpa using h1

theorem strictMono_ellipticF (hk : k ^ 2 < 1) : StrictMono (ellipticF k) := fun _ _ h =>
  sub_pos.1 ((sub_pos.2 h).trans_le (sub_le_ellipticF_sub hk h.le))

private theorem surjective_ellipticF (hk : k ^ 2 < 1) : Function.Surjective (ellipticF k) := by
  have hc : Continuous (ellipticF k) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_ellipticF hk u).continuousAt
  intro y
  have h1 := sub_le_ellipticF_sub hk (abs_nonneg y)
  have h2 := sub_le_ellipticF_sub hk (neg_nonpos.2 (abs_nonneg y))
  rw [ellipticF_zero] at h1 h2
  have h3 : y ∈ Icc (ellipticF k (-|y|)) (ellipticF k |y|) :=
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg y)) hc.continuousOn h3
  exact ⟨u, hu⟩

/-- **Jacobi's amplitude**, the inverse of `F`. -/
noncomputable def jacobiAm (k : ℝ) : ℝ → ℝ := Function.invFun (ellipticF k)

theorem ellipticF_jacobiAm (hk : k ^ 2 < 1) (x : ℝ) : ellipticF k (jacobiAm k x) = x :=
  Function.invFun_eq (surjective_ellipticF hk x)

theorem jacobiAm_ellipticF (hk : k ^ 2 < 1) (u : ℝ) : jacobiAm k (ellipticF k u) = u :=
  Function.leftInverse_invFun (strictMono_ellipticF hk).injective u

theorem strictMono_jacobiAm (hk : k ^ 2 < 1) : StrictMono (jacobiAm k) := fun _ _ h =>
  (strictMono_ellipticF hk).lt_iff_lt.1 (by rwa [ellipticF_jacobiAm hk, ellipticF_jacobiAm hk])

private theorem continuous_jacobiAm (hk : k ^ 2 < 1) : Continuous (jacobiAm k) :=
  (strictMono_jacobiAm hk).monotone.continuous_of_surjective fun u =>
    ⟨ellipticF k u, jacobiAm_ellipticF hk u⟩

/-- `am' = √(1 - k² sin² am)`. -/
theorem hasDerivAt_jacobiAm (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (jacobiAm k) (√(1 - k ^ 2 * sin (jacobiAm k x) ^ 2)) x := by
  have h := HasDerivAt.of_local_left_inverse (continuous_jacobiAm hk).continuousAt
    (hasDerivAt_ellipticF hk (jacobiAm k x))
    (inv_ne_zero (sqrt_pos.2 (radicand_pos hk _)).ne')
    (Filter.Eventually.of_forall (ellipticF_jacobiAm hk))
  rwa [inv_inv] at h

/-- `F(π) = 2 F(π/2)`. -/
theorem ellipticF_pi (hk : k ^ 2 < 1) : ellipticF k π = 2 * ellipticF k (π / 2) := by
  have hi := (continuous_integrand hk).intervalIntegrable (μ := volume)
  have h := integral_comp_sub_left (a := 0) (b := π / 2)
    (fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹) π
  simp only [sin_pi_sub, sub_zero, sub_half] at h
  rw [ellipticF, ellipticF, ← integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π), ← h]
  ring

/-- `F(π/2) ≥ log (1 + π/(2√(1-k²)))`. -/
theorem log_le_ellipticF (hk : k ^ 2 < 1) :
    log (1 + π / 2 / √(1 - k ^ 2)) ≤ ellipticF k (π / 2) := by
  set ε := √(1 - k ^ 2) with hε
  have hε0 : 0 < ε := sqrt_pos.2 (sub_pos.2 hk)
  have hpos : ∀ ψ ∈ Icc 0 (π / 2), 0 < ε + (π / 2 - ψ) := fun ψ hψ => by
    linarith [hψ.2]
  have hd : ∀ ψ ∈ uIcc 0 (π / 2), HasDerivAt (fun ψ => -log (ε + (π / 2 - ψ)))
      (ε + (π / 2 - ψ))⁻¹ ψ := by
    intro ψ hψ
    rw [uIcc_of_le (by positivity)] at hψ
    have h := ((((hasDerivAt_id' ψ).const_sub (π / 2)).const_add ε).log (hpos ψ hψ).ne').neg
    exact h.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun ψ => (ε + (π / 2 - ψ))⁻¹) volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact (by fun_prop : Continuous fun ψ => ε + (π / 2 - ψ)).continuousOn.inv₀
      fun ψ hψ => (hpos ψ hψ).ne'
  have h1 := integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2) hi
    ((continuous_integrand hk).intervalIntegrable _ _) fun ψ hψ => by
      refine inv_anti₀ (sqrt_pos.2 (radicand_pos hk ψ)) ?_
      have h2 : 0 ≤ π / 2 - ψ := sub_nonneg.2 hψ.2
      rw [sqrt_le_left (by positivity)]
      have h3 : |cos ψ| ≤ π / 2 - ψ := by
        rw [← sin_pi_div_two_sub]
        exact abs_sin_le_abs.trans_eq (abs_of_nonneg h2)
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs, cos_sq'] at h4
      have h5 : ε ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_pos.2 hk).le
      have h6 := mul_nonneg hε0.le h2
      have h7 := mul_le_mul_of_nonneg_right hk.le (sub_nonneg.2 (sin_sq_le_one ψ))
      linarith
  rw [integral_eq_sub_of_hasDerivAt hd hi, sub_self, add_zero, sub_zero] at h1
  refine le_of_eq_of_le ?_ h1
  have h2 : (ε + π / 2) / ε = 1 + π / 2 / ε := by
    rw [add_div, div_self hε0.ne']
  rw [← h2, log_div (by positivity) hε0.ne']
  ring

/-- The integral with the modulus zero. -/
theorem ellipticF_zero_modulus (u : ℝ) : ellipticF 0 u = u := by
  simp [ellipticF]

/-- `k ↦ F(u, k)` is continuous below one. -/
theorem continuousOn_ellipticF_modulus {b : ℝ} (hb : b < 1) (u : ℝ) :
    ContinuousOn (fun k => ellipticF k u) (Icc 0 b) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h : Continuous ↿(fun (k : Icc (0 : ℝ) b) (ψ : ℝ) => (√(1 - (k : ℝ) ^ 2 * sin ψ ^ 2))⁻¹) := by
    refine (by fun_prop : Continuous fun p : Icc (0 : ℝ) b × ℝ =>
      √(1 - (p.1 : ℝ) ^ 2 * sin p.2 ^ 2)).inv₀ fun p => (sqrt_pos.2 (radicand_pos ?_ _)).ne'
    exact pow_lt_one₀ p.1.2.1 (p.1.2.2.trans_lt hb) two_ne_zero
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 u

/-- The quarter period of a modulus `k ≠ 0` exceeds `π/2`. -/
theorem pi_div_two_lt_ellipticF (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    π / 2 < ellipticF k (π / 2) := by
  have hπ := pi_div_two_pos
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    (continuousOn_const (c := (1 : ℝ))) (continuous_integrand hk).continuousOn
    (fun ψ _ => one_le_integrand hk ψ)
    ⟨π / 2, ⟨hπ.le, le_rfl⟩, (one_lt_inv₀ (sqrt_pos.2 (radicand_pos hk _))).2 (by
      rw [sqrt_lt' one_pos, sin_pi_div_two]
      linarith [sq_pos_of_ne_zero hk0])⟩
  simpa [ellipticF] using h

end PhysicsMath.Mathematics
