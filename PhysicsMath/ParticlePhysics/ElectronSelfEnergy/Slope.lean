module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.Mathematics.RegulatedLimits
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Loop
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.MassShift

/-!
# The slope of the self-energy

The derivative of the self-energy on the mass shell, `Σ'(m)`, which determines the residue of the
propagator (`Propagator.lean`) and the value of the form factor at zero momentum transfer
(`Ward.lean`). It diverges like `log Λ`.

## Physical assumptions
Those of `Loop.lean`.

## Main definitions
- `selfEnergySlope α m M Λ W`

## Main results
- `hasDerivAt_selfEnergyOnShell`: it is the derivative of the self-energy on the mass shell
- `tendsto_selfEnergySlope_add_log`: the logarithmic divergence

## References
- F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*,
  Phys. Rev. 75, 486 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.Mathematics
open scoped Real Topology

section

variable {m M Λ : ℝ}

/-! ### The slope of the self-energy -/

/-- `σ'(W) = (α/2π) ∫ [-x log(Δ_Λ/Δ_M) + 2 (2m - x W) W x (1-x) (1/Δ_M - 1/Δ_Λ)]`. -/
noncomputable def selfEnergySlope (α m M Λ W : ℝ) : ℝ :=
  α / (2 * π) * ∫ x in (0 : ℝ)..1, (-x * selfEnergyLog m M Λ (W ^ 2) x
    + (2 * m - x * W) * (2 * W * (x * (1 - x)))
      * ((selfEnergyDelta m M (W ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (W ^ 2) x)⁻¹))

/-- At the mass shell:
`σ'(m) = (α/2π) ∫ [-x log(Δ_Λ/Δ_M) + 2m² (2-x) x (1-x) (1/Δ_M - 1/Δ_Λ)]`. -/
theorem selfEnergySlope_mass (α m M Λ : ℝ) :
    selfEnergySlope α m M Λ m = α / (2 * π) * ∫ x in (0 : ℝ)..1,
      (-x * selfEnergyLog m M Λ (m ^ 2) x + 2 * m ^ 2 * ((2 - x) * x * (1 - x))
        * ((selfEnergyDelta m M (m ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) x)⁻¹)) := by
  rw [selfEnergySlope]
  congr 2
  funext x
  ring

/-- Below the threshold, `Δ(p²) ≥ x (1-x) (P - p²)` for every `P` below the threshold. -/
private theorem mul_le_selfEnergyDelta (hm : 0 < m) (hM : 0 ≤ M) {p2 P : ℝ}
    (hP : P < (m + M) ^ 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x * (1 - x) * (P - p2) ≤ selfEnergyDelta m M p2 x := by
  obtain ⟨c, hc, h⟩ := exists_mul_sq_le_selfEnergyDelta hm hM (Or.inl hP)
  have h0 := (mul_nonneg hc.le (sq_nonneg (1 - x))).trans (h x hx)
  have e : selfEnergyDelta m M p2 x = selfEnergyDelta m M P x + x * (1 - x) * (P - p2) := by
    unfold selfEnergyDelta
    ring
  linarith

/-- Below the threshold, `x (1-x)/Δ(p²) ≤ 1/(P - p²)` for every `P` between `p²` and the
threshold. -/
private theorem mul_inv_selfEnergyDelta_le (hm : 0 < m) (hM : 0 ≤ M) {p2 P : ℝ}
    (hP : P < (m + M) ^ 2) (hp : p2 < P) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hΔ : 0 < selfEnergyDelta m M p2 x) :
    x * (1 - x) * (selfEnergyDelta m M p2 x)⁻¹ ≤ (P - p2)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_iff₀ hΔ, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hp)]
  exact mul_le_selfEnergyDelta hm hM hP hx

private theorem hasDerivAt_log_selfEnergyDelta_sq (m M x V : ℝ)
    (h : selfEnergyDelta m M (V ^ 2) x ≠ 0) :
    HasDerivAt (fun V => Real.log (selfEnergyDelta m M (V ^ 2) x))
      (-(2 * V * (x * (1 - x))) * (selfEnergyDelta m M (V ^ 2) x)⁻¹) V := by
  have h1 : HasDerivAt (fun V => selfEnergyDelta m M (V ^ 2) x) (-(2 * V * (x * (1 - x)))) V := by
    unfold selfEnergyDelta
    refine (((hasDerivAt_pow 2 V).const_mul (x * (1 - x))).const_sub
      ((1 - x) * m ^ 2 + x * M ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  exact (h1.log h).congr_deriv (div_eq_mul_inv _ _)

private theorem selfEnergyDelta_pos_of_lt_threshold (hm : 0 < m) (hM : 0 ≤ M) {P : ℝ}
    (hP : P < (m + M) ^ 2) {M' : ℝ} (hM' : M ≤ M') {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < selfEnergyDelta m M' P x := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_sq_le_selfEnergyDelta hm hM (Or.inl hP)
  exact (mul_pos hc (pow_pos (sub_pos.2 hx.2) 2)).trans_le
    ((hlow x (Ioo_subset_Icc_self hx)).trans (selfEnergyDelta_mono_mass _ _ hM hM' hx.1.le))

/-- A bound on the derivative of the integrand of `σ(W)` that holds for all `V² < P₁`. -/
private theorem norm_deriv_selfEnergyIntegrand_le (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    {P₁ P₂ V x : ℝ} (h12 : P₁ < P₂) (h2T : P₂ < (m + M) ^ 2) (hV : V ^ 2 < P₁)
    (hx0 : x ∈ Ioo (0 : ℝ) 1) :
    ‖-x * selfEnergyLog m M Λ (V ^ 2) x + (2 * m - x * V) * (2 * V * (x * (1 - x)))
        * ((selfEnergyDelta m M (V ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (V ^ 2) x)⁻¹)‖
      ≤ (|Real.log (selfEnergyDelta m Λ P₁ x)| + |Real.log (selfEnergyDelta m Λ 0 x)|)
        + (|Real.log (selfEnergyDelta m M P₁ x)| + |Real.log (selfEnergyDelta m M 0 x)|)
        + (2 * m + √P₁) * (2 * √P₁) * (2 * (P₂ - P₁)⁻¹) := by
  set L : ℝ → ℝ → ℝ := fun M' x => |Real.log (selfEnergyDelta m M' P₁ x)|
      + |Real.log (selfEnergyDelta m M' 0 x)| with hL
  change _ ≤ L Λ x + L M x + (2 * m + √P₁) * (2 * √P₁) * (2 * (P₂ - P₁)⁻¹)
  set R : ℝ := Real.sqrt P₁ with hR
  have hpos : ∀ M' : ℝ, M ≤ M' → 0 < selfEnergyDelta m M' P₁ x := fun M' hM' =>
    selfEnergyDelta_pos_of_lt_threshold hm hM (h12.trans h2T) hM' hx0
  have hx' := Ioo_subset_Icc_self hx0
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx'.1 (sub_nonneg.2 hx'.2)
  have hVR : |V| ≤ R := by
    rw [hR, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hV.le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hΔ : ∀ M' : ℝ, M ≤ M' → 0 < selfEnergyDelta m M' (V ^ 2) x := fun M' hM' =>
    (hpos M' hM').trans_le (selfEnergyDelta_anti _ _ hx' hV.le)
  have hlogb : ∀ M' : ℝ, M ≤ M' → |Real.log (selfEnergyDelta m M' (V ^ 2) x)| ≤ L M' x :=
    fun M' hM' => abs_log_le_add_abs_log (hpos M' hM')
      (selfEnergyDelta_anti _ _ hx' hV.le) (selfEnergyDelta_anti _ _ hx' (sq_nonneg V))
  have hinv : ∀ M' : ℝ, M ≤ M' →
      x * (1 - x) * |(selfEnergyDelta m M' (V ^ 2) x)⁻¹| ≤ (P₂ - P₁)⁻¹ := by
    intro M' hM'
    have hP2 : P₂ < (m + M') ^ 2 :=
      h2T.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    rw [abs_of_pos (inv_pos.2 (hΔ M' hM'))]
    exact (mul_inv_selfEnergyDelta_le hm (hM.trans hM') hP2 (hV.trans h12) hx'
      (hΔ M' hM')).trans (inv_anti₀ (sub_pos.2 h12) (by linarith))
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg hx'.1, selfEnergyLog]
    refine (mul_le_of_le_one_left (abs_nonneg _) hx'.2).trans ((abs_sub _ _).trans ?_)
    exact add_le_add (hlogb Λ hΛ) (hlogb M le_rfl)
  · have h2m : |2 * m - x * V| ≤ 2 * m + R := by
      refine (abs_sub _ _).trans (add_le_add (abs_of_pos (by positivity)).le ?_)
      rw [abs_mul, abs_of_nonneg hx'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx'.2).trans hVR
    have hdiff : x * (1 - x) * |(selfEnergyDelta m M (V ^ 2) x)⁻¹
        - (selfEnergyDelta m Λ (V ^ 2) x)⁻¹| ≤ 2 * (P₂ - P₁)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hxx).trans ?_
      rw [mul_add, two_mul]
      exact add_le_add (hinv M le_rfl) (hinv Λ hΛ)
    have e : |(2 * m - x * V) * (2 * V * (x * (1 - x)))
        * ((selfEnergyDelta m M (V ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (V ^ 2) x)⁻¹)|
        = |2 * m - x * V| * (2 * |V|) * (x * (1 - x) * |(selfEnergyDelta m M (V ^ 2) x)⁻¹
          - (selfEnergyDelta m Λ (V ^ 2) x)⁻¹|) := by
      rw [abs_mul, abs_mul, abs_mul (2 * V), abs_mul 2 V, abs_of_nonneg hxx,
        abs_two]
      ring
    rw [e]
    exact mul_le_mul (mul_le_mul h2m (mul_le_mul_of_nonneg_left hVR two_pos.le)
      (by positivity) (by positivity)) hdiff (mul_nonneg hxx (abs_nonneg _)) (by positivity)

/-- **`σ` is differentiable below the threshold**, with the derivative `selfEnergySlope`. -/
theorem hasDerivAt_selfEnergyOnShell (α : ℝ) (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2) :
    HasDerivAt (selfEnergyOnShell α m M Λ) (selfEnergySlope α m M Λ W) W := by
  set T : ℝ := (m + M) ^ 2 with hT
  -- two numbers between `W²` and the threshold
  set P₁ : ℝ := (2 * W ^ 2 + T) / 3 with hP₁
  set P₂ : ℝ := (W ^ 2 + 2 * T) / 3 with hP₂
  have h1 : W ^ 2 < P₁ := by rw [hP₁]; linarith
  have h12 : P₁ < P₂ := by rw [hP₁, hP₂]; linarith
  have h2T : P₂ < T := by rw [hP₂]; linarith
  have hP₁T : P₁ < T := h12.trans h2T
  set s : Set ℝ := {V | V ^ 2 < P₁} with hs
  have hsn : s ∈ 𝓝 W := (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h1
  have hF : ∀ V ∈ s, selfEnergyOnShell α m M Λ V
      = α / (2 * π) * ∫ x in (0 : ℝ)..1, (2 * m - x * V) * selfEnergyLog m M Λ (V ^ 2) x :=
    fun V (hV : V ^ 2 < P₁) =>
      selfEnergyOnShell_eq_integral α hm hM hΛ (Or.inl (hV.trans hP₁T))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem hsn hF)
  refine HasDerivAt.const_mul (α / (2 * π)) ?_
  have hpos : ∀ M' : ℝ, M ≤ M' → ∀ x ∈ Ioo (0 : ℝ) 1, 0 < selfEnergyDelta m M' P₁ x :=
    fun M' hM' x hx => selfEnergyDelta_pos_of_lt_threshold hm hM hP₁T hM' hx
  set G : ℝ → ℝ → ℝ := fun V x => -x * selfEnergyLog m M Λ (V ^ 2) x
    + (2 * m - x * V) * (2 * V * (x * (1 - x)))
      * ((selfEnergyDelta m M (V ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (V ^ 2) x)⁻¹) with hG
  set L : ℝ → ℝ → ℝ := fun M' x => |Real.log (selfEnergyDelta m M' P₁ x)|
      + |Real.log (selfEnergyDelta m M' 0 x)| with hL
  set R : ℝ := Real.sqrt P₁ with hR
  set bound : ℝ → ℝ := fun x => L Λ x + L M x + (2 * m + R) * (2 * R) * (2 * (P₂ - P₁)⁻¹)
    with hbound
  have hbi : IntervalIntegrable bound volume 0 1 := by
    have h : ∀ M' : ℝ, M ≤ M' → ∀ p2 < T,
        IntervalIntegrable (fun x => |Real.log (selfEnergyDelta m M' p2 x)|) volume 0 1 := by
      intro M' hM' p2 hp2
      simpa using (intervalIntegrable_mul_log_selfEnergyDelta hm (hM.trans hM')
        (belowThreshold_mono hm hM hM' (Or.inl hp2)) (f := fun _ => 1) continuous_const).abs
    have h0T : (0 : ℝ) < T := (sq_nonneg W).trans_lt hW
    exact (((h Λ hΛ _ hP₁T).add (h Λ hΛ _ h0T)).add ((h M le_rfl _ hP₁T).add
      (h M le_rfl _ h0T))).add intervalIntegrable_const
  have hmeas : ∀ V : ℝ, Measurable fun x => (2 * m - x * V) * selfEnergyLog m M Λ (V ^ 2) x := by
    intro V
    have h : ∀ M', Measurable fun x => Real.log (selfEnergyDelta m M' (V ^ 2) x) := fun M' =>
      (continuous_selfEnergyDelta _ _ _).measurable.log
    exact (by fun_prop : Measurable fun x : ℝ => 2 * m - x * V).mul ((h Λ).sub (h M))
  have hGm : Measurable (G W) := by
    have h : ∀ M', Measurable fun x => selfEnergyDelta m M' (W ^ 2) x := fun M' =>
      (continuous_selfEnergyDelta _ _ _).measurable
    exact (measurable_id.neg.mul ((h Λ).log.sub (h M).log)).add
      (((by fun_prop : Measurable fun x : ℝ => (2 * m - x * W) * (2 * W * (x * (1 - x))))).mul
        ((h M).inv.sub (h Λ).inv))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (F' := G) (s := s) hsn (Eventually.of_forall fun V => (hmeas V).aestronglyMeasurable)
    (intervalIntegrable_selfEnergyLog hm hM hΛ (Or.inl hW) (by fun_prop))
    hGm.aestronglyMeasurable ?_ hbi ?_).2
  · filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h V (hV : V ^ 2 < P₁)
    exact norm_deriv_selfEnergyIntegrand_le hm hM hΛ h12 h2T hV (hx h)
  · filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h V (hV : V ^ 2 < P₁)
    have hx0 := hx h
    have hd : ∀ M' : ℝ, M ≤ M' → HasDerivAt
        (fun V => Real.log (selfEnergyDelta m M' (V ^ 2) x))
        (-(2 * V * (x * (1 - x))) * (selfEnergyDelta m M' (V ^ 2) x)⁻¹) V := fun M' hM' =>
      hasDerivAt_log_selfEnergyDelta_sq _ _ _ _ ((hpos M' hM' x hx0).trans_le
        (selfEnergyDelta_anti _ _ (Ioo_subset_Icc_self hx0) hV.le)).ne'
    have h1 : HasDerivAt (fun V => 2 * m - x * V) (-x) V :=
      (((hasDerivAt_id V).const_mul x).const_sub (2 * m)).congr_deriv (by ring)
    refine (h1.mul ((hd Λ hΛ).sub (hd M le_rfl))).congr_deriv ?_
    simp only [hG, selfEnergyLog, Pi.sub_apply]
    ring

/-- **The slope diverges like `-(α/4π) log Λ²`**, for a massive photon. -/
theorem tendsto_selfEnergySlope_add_log (α : ℝ) (hm : 0 < m) (hM : 0 < M) :
    Tendsto (fun Λ => selfEnergySlope α m M Λ m + α / (4 * π) * Real.log (Λ ^ 2)) atTop
      (𝓝 (α / (2 * π) * ∫ x in (0 : ℝ)..1,
        (-x * (Real.log x - Real.log (selfEnergyDelta m M (m ^ 2) x))
          + 2 * m ^ 2 * ((2 - x) * x * (1 - x)) * (selfEnergyDelta m M (m ^ 2) x)⁻¹))) := by
  have hΔ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M (m ^ 2) x := fun x hx =>
    selfEnergyDelta_pos hm hM (Or.inr rfl) hx
  set f : ℝ → ℝ := fun x => 2 * m ^ 2 * ((2 - x) * x * (1 - x)) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x := fun x hx =>
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith [hx.2]) hx.1.le)
      (sub_nonneg.2 hx.2.le))
  have hR : IntervalIntegrable (fun x => f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹) volume 0 1 := by
    refine (hfc.continuousOn.mul ((continuous_selfEnergyDelta _ _ _).continuousOn.inv₀
      fun x hx => ?_)).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hx
    exact (hΔ x hx).ne'
  have hmeas : ∀ M' : ℝ, Measurable fun x => (selfEnergyDelta m M' (m ^ 2) x)⁻¹ := fun M' =>
    (continuous_selfEnergyDelta _ _ _).measurable.inv
  have hbound : ∀ Λ, M ≤ Λ → ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹‖
        ≤ f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹ := by
    intro Λ hΛ x hx
    have h0 := hΔ x (Ioo_subset_Icc_self hx)
    have hle := selfEnergyDelta_mono_mass m (m ^ 2) hM.le hΛ hx.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x hx) (inv_nonneg.2 (h0.trans_le hle).le))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 hle) (hf0 x hx)
  have h2 : Tendsto (fun Λ => ∫ x in (0 : ℝ)..1, f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun Λ => (hfc.measurable.mul (hmeas Λ)).aestronglyMeasurable)
      ?_ hR ?_
    · filter_upwards [eventually_ge_atTop M] with Λ hΛ
      filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h
      exact hbound Λ hΛ x (hx h)
    · filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h
      have hx0 := hx h
      have hlim := tendsto_selfEnergyDelta_mass_atTop m (m ^ 2) hx0.1
      simpa using hlim.inv_tendsto_atTop.const_mul (f x)
  have h1 := tendsto_integral_selfEnergyLog_sub hm hM.le (f := fun x => -x) (by fun_prop)
  have h := ((h1.add_const (∫ x in (0 : ℝ)..1, f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹)).sub
    h2).const_mul (α / (2 * π))
  rw [intervalIntegral.integral_zero, sub_zero] at h
  have hlog := intervalIntegrable_log_selfEnergyDelta hm hM.le (f := fun x => -x) (by fun_prop)
  have hx := intervalIntegrable_mul_log (f := fun x => -x) (by fun_prop)
  have hmain : IntervalIntegrable
      (fun x => -x * (Real.log x - Real.log (selfEnergyDelta m M (m ^ 2) x))) volume 0 1 := by
    simp only [mul_sub]
    exact hx.sub hlog
  rw [← intervalIntegral.integral_add hmain hR] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with Λ hΛ
  have hL := intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => -x) (by fun_prop)
  have hRΛ : IntervalIntegrable (fun x => f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹)
      volume 0 1 := by
    refine hR.mono_fun' (hfc.measurable.mul (hmeas Λ)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h
    exact hbound Λ hΛ x (hx h)
  have hc : IntervalIntegrable (fun x : ℝ => -x * Real.log (Λ ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => -x * Real.log (Λ ^ 2)).intervalIntegrable _ _
  have hhalf : ∫ x in (0 : ℝ)..1, -x = -(1 / 2) := by
    rw [intervalIntegral.integral_neg, integral_id]
    norm_num
  have e : ∫ x in (0 : ℝ)..1, -x * (selfEnergyLog m M Λ (m ^ 2) x - Real.log (Λ ^ 2))
      = (∫ x in (0 : ℝ)..1, -x * selfEnergyLog m M Λ (m ^ 2) x) + Real.log (Λ ^ 2) / 2 := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hL hc, intervalIntegral.integral_mul_const, hhalf]
    ring
  have e2 : ∫ x in (0 : ℝ)..1, (-x * selfEnergyLog m M Λ (m ^ 2) x + 2 * m ^ 2
        * ((2 - x) * x * (1 - x))
        * ((selfEnergyDelta m M (m ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) x)⁻¹))
      = (∫ x in (0 : ℝ)..1, -x * selfEnergyLog m M Λ (m ^ 2) x)
        + ((∫ x in (0 : ℝ)..1, f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹)
          - ∫ x in (0 : ℝ)..1, f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) := by
    rw [← intervalIntegral.integral_sub hR hRΛ, ← intervalIntegral.integral_add hL (hR.sub hRΛ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hf]
    ring
  rw [selfEnergySlope_mass, e2, e]
  ring

end

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
