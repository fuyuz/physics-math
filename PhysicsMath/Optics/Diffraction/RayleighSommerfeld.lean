module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.PlaneRadialIntegrals
public import PhysicsMath.Optics.Diffraction.Helmholtz

/-!
# The solution behind a screen (Rayleigh, Sommerfeld)

For a field `U₀` in the plane `z = 0`, the integral `U(x) = ∫ K(x - y) U₀(y) dy` with
`K = -(1/2π) ∂_z (e^{ikr}/r)` solves the Helmholtz equation for `z > 0` and tends to `U₀` as
`z → 0⁺`.

## Physical assumptions
- Those of `Helmholtz.lean`: scalar monochromatic light.
- **Kirchhoff's assumption**: the field in the plane of the screen is the incident field in the
  opening and zero on the screen, `apertureField`. It describes the system; it is not derived from
  Maxwell's equations.

## Main results
- `isHelmholtzOn_screenField`: `ΔU + k² U = 0` for `z > 0`
- `tendsto_screenField`: **the boundary values** `U → U₀` at the points where `U₀` is continuous
- `isHelmholtzOn_apertureField`, `tendsto_apertureField_of_mem_interior`,
  `tendsto_apertureField_of_notMem_closure`: a bounded opening

## Not covered
Uniqueness of the solution (which needs a radiation condition), and the error of Kirchhoff's
assumption.

## References
- Lord Rayleigh, *On the passage of waves through apertures in plane screens, and allied
  problems*, Philos. Mag. 43, 259 (1897)
- A. Sommerfeld, *Mathematische Theorie der Diffraction*, Math. Ann. 47, 317 (1896)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory Filter Set
open scoped Topology Real

namespace PhysicsMath.Optics.Diffraction

/-- The point `(y₁, y₂, 0)` of the plane of the screen. -/
def screenPoint (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1, 0]

/-- The field `U(x) = ∫ K(x - y) U₀(y) dy` behind the plane with the field `U₀`. -/
noncomputable def screenField (k : ℝ) (U₀ : (Fin 2 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∫ y, diffractionKernel k (x - screenPoint y) * U₀ y

@[fun_prop]
theorem continuous_screenPoint : Continuous screenPoint := by
  unfold screenPoint
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem sub_screenPoint_apply_two (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    (x - screenPoint y) 2 = x 2 := by
  simp [screenPoint]

theorem sub_screenPoint_ne_zero {x : Fin 3 → ℝ} (hx : x 2 ≠ 0) (y : Fin 2 → ℝ) :
    x - screenPoint y ≠ 0 := by
  intro h
  have := congrFun h 2
  rw [sub_screenPoint_apply_two] at this
  exact hx this

/-! ### The equation behind the screen -/

/-- **Superposition**: integrating translates of a solution of the Helmholtz equation over the
plane against a density of compact support gives a solution. -/
theorem isHelmholtzOn_integral_translate {k : ℝ} {F : (Fin 3 → ℝ) → ℂ} {S : Set (Fin 3 → ℝ)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ 2 F S) (hH : IsHelmholtzOn k F S) {K : Set (Fin 2 → ℝ)}
    (hK : IsCompact K) {U₀ : (Fin 2 → ℝ) → ℂ} (hU : Integrable U₀) (h0 : ∀ y ∉ K, U₀ y = 0) :
    IsHelmholtzOn k (fun x => ∫ y, F (x - screenPoint y) * U₀ y)
      (translateDomain S screenPoint K) := by
  have e : (fun x => ∫ y, F (x - screenPoint y) * U₀ y)
      = fun x => ∫ y, U₀ y • F (x - screenPoint y) := by
    funext x
    simp only [smul_eq_mul, mul_comm]
  rw [e]
  have hV := isOpen_translateDomain hS continuous_screenPoint hK
  have hF1 : ContDiffOn ℝ 1 F S := hF.of_le one_le_two
  have hdF : ∀ i : Fin 3, ContDiffOn ℝ 1 (partialDeriv i F) S := fun i =>
    (hF.fderiv_of_isOpen hS (m := 1) (by norm_num)).clm_apply contDiffOn_const
  intro x hx
  refine ⟨(contDiffOn_integral_translate hS continuous_screenPoint hK hU h0 2
    hF).contDiffAt (hV.mem_nhds hx), ?_⟩
  have h2 : ∀ i : Fin 3, partialDeriv i (partialDeriv i
      fun x => ∫ y, U₀ y • F (x - screenPoint y)) x
      = ∫ y, U₀ y • partialDeriv i (partialDeriv i F) (x - screenPoint y) := by
    intro i
    have h1 : partialDeriv i (fun x => ∫ y, U₀ y • F (x - screenPoint y))
        =ᶠ[𝓝 x] fun x => ∫ y, U₀ y • partialDeriv i F (x - screenPoint y) := by
      filter_upwards [hV.mem_nhds hx] with q hq
      exact partialDeriv_integral_translate hS hF1 continuous_screenPoint hK hU h0 hq i
    rw [partialDeriv_congr_of_eventuallyEq h1]
    exact partialDeriv_integral_translate hS (hdF i) continuous_screenPoint hK hU h0 hx i
  have hint : ∀ i : Fin 3, Integrable
      (fun y => U₀ y • partialDeriv i (partialDeriv i F) (x - screenPoint y)) := by
    intro i
    refine integrable_translate ?_ continuous_screenPoint hK hU h0 hx
    exact ((hdF i).continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hsum : vecLaplacian (fun x => ∫ y, U₀ y • F (x - screenPoint y)) x
      = -(k : ℂ) ^ 2 * ∫ y, U₀ y • F (x - screenPoint y) := by
    rw [vecLaplacian, ← integral_const_mul]
    simp only [h2]
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    by_cases hy : y ∈ K
    · have h := (hH _ (hx y hy)).2
      rw [vecLaplacian] at h
      rw [← Finset.smul_sum, smul_eq_mul, smul_eq_mul]
      linear_combination U₀ y * h
    · simp [h0 y hy]
  rw [hsum]
  ring

/-- **The field behind the screen solves the Helmholtz equation** for `z > 0`. -/
theorem isHelmholtzOn_screenField (k : ℝ) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    {U₀ : (Fin 2 → ℝ) → ℂ} (hU : Integrable U₀) (h0 : ∀ y ∉ K, U₀ y = 0) :
    IsHelmholtzOn k (screenField k U₀) {x | 0 < x 2} := by
  refine (isHelmholtzOn_integral_translate (S := {v : Fin 3 → ℝ | v ≠ 0}) isOpen_ne
    (contDiffOn_diffractionKernel k) (isHelmholtzOn_diffractionKernel k) hK hU h0).mono ?_
  exact fun x (hx : 0 < x 2) y _ => sub_screenPoint_ne_zero hx.ne' y

/-! ### The boundary values -/

/-- `|(1 - iθ) e^{iθ} - 1| ≤ θ²/2`. -/
theorem norm_one_sub_mul_exp_sub_one_le (θ : ℝ) :
    ‖(1 - I * θ) * exp (I * θ) - 1‖ ≤ θ ^ 2 / 2 := by
  -- the value at `-θ` is the conjugate
  wlog hθ : 0 ≤ θ with H
  · have h := H (-θ) (by linarith)
    have e : (1 - I * ((-θ : ℝ) : ℂ)) * exp (I * ((-θ : ℝ) : ℂ)) - 1
        = (starRingEnd ℂ) ((1 - I * θ) * exp (I * θ) - 1) := by
      rw [map_sub, map_mul, map_sub, map_one, ← exp_conj, map_mul, conj_I, conj_ofReal,
        ofReal_neg]
      ring_nf
    rwa [e, RCLike.norm_conj, neg_sq] at h
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - I * t) * exp (I * t) - 1)
      (t * exp (I * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul I
    refine (((h1.const_sub 1).mul h1.cexp).sub_const 1).congr_deriv ?_
    linear_combination (-(t : ℂ) * exp (I * t)) * I_sq
  have hc : Continuous fun t : ℝ => (t : ℂ) * exp (I * t) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 θ)
  have h0 : (1 - I * ((0 : ℝ) : ℂ)) * exp (I * ((0 : ℝ) : ℂ)) - 1 = 0 := by simp
  rw [h0, sub_zero] at h
  rw [← h]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => t) hθ
    (ae_of_all _ fun t ht => ?_) (continuous_id.intervalIntegrable _ _)).trans_eq ?_
  · rw [norm_mul, norm_real, norm_exp_I_mul_ofReal, mul_one, Real.norm_of_nonneg ht.1.le]
  · rw [integral_id]
    ring

/-- `z/(2π r³)`: the Poisson kernel at height `z`. -/
private noncomputable def heightKernel (z : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  z / (2 * π * √(radiusSq y + z ^ 2) ^ 3)

private theorem heightKernel_eq {z : ℝ} (hz : 0 < z) (y : Fin 2 → ℝ) :
    heightKernel z y = (z ^ 2)⁻¹ * poissonKernel (z⁻¹ • y) := by
  have h : radiusSq (z⁻¹ • y) = radiusSq y / z ^ 2 := by
    rw [radiusSq, radiusSq, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
  have h2 : √(1 + radiusSq y / z ^ 2) = √(radiusSq y + z ^ 2) / z := by
    rw [show 1 + radiusSq y / z ^ 2 = (radiusSq y + z ^ 2) / z ^ 2 by field_simp; ring,
      Real.sqrt_div (add_nonneg (radiusSq_nonneg y) (sq_nonneg z)), Real.sqrt_sq hz.le]
  have h3 : 0 < √(radiusSq y + z ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (radiusSq_nonneg y) (pow_pos hz 2))
  rw [heightKernel, poissonKernel, h, h2]
  field_simp

private theorem integral_heightKernel_mul {z : ℝ} (hz : 0 < z) (U₀ : (Fin 2 → ℝ) → ℂ)
    (x₀ : Fin 2 → ℝ) :
    ∫ y, (heightKernel z (x₀ - y) : ℂ) * U₀ y
      = ∫ w, (poissonKernel w : ℂ) * U₀ (x₀ - z • w) := by
  -- substitute `y = x₀ - z w`
  rw [← integral_sub_left_eq_self (fun y => (heightKernel z (x₀ - y) : ℂ) * U₀ y) volume x₀]
  simp only [sub_sub_cancel]
  have h := Measure.integral_comp_smul (volume : Measure (Fin 2 → ℝ))
    (fun t => (heightKernel z t : ℂ) * U₀ (x₀ - t)) z
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hz 2))] at h
  have e : ∀ w : Fin 2 → ℝ, (heightKernel z (z • w) : ℂ) * U₀ (x₀ - z • w)
      = (z ^ 2)⁻¹ • ((poissonKernel w : ℂ) * U₀ (x₀ - z • w)) := by
    intro w
    rw [heightKernel_eq hz, inv_smul_smul₀ hz.ne', ofReal_mul, real_smul, mul_assoc]
  simp only [e, integral_smul] at h
  exact (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 2 hz.ne')) h).symm

/-- **The boundary values**: at a point where the bounded integrable `U₀` is continuous, the field
tends to `U₀` as the point approaches the screen. -/
theorem tendsto_screenField (k : ℝ) {U₀ : (Fin 2 → ℝ) → ℂ} (hU : Integrable U₀) {C : ℝ}
    (hC : ∀ y, ‖U₀ y‖ ≤ C) {x₀ : Fin 2 → ℝ} (hc : ContinuousAt U₀ x₀) :
    Tendsto (fun z : ℝ => screenField k U₀ ![x₀ 0, x₀ 1, z]) (𝓝[>] 0) (𝓝 (U₀ x₀)) := by
  -- the field is the Poisson integral plus a remainder
  set rest : ℝ → (Fin 2 → ℝ) → ℂ := fun z y =>
    let r := √(radiusSq (x₀ - y) + z ^ 2)
    (heightKernel z (x₀ - y) : ℂ) * ((1 - I * (k * r : ℝ)) * exp (I * (k * r : ℝ)) - 1) * U₀ y
    with hrest
  have hpos : ∀ z : ℝ, 0 < z → ∀ t : Fin 2 → ℝ, 0 < √(radiusSq t + z ^ 2) := fun z hz t =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (radiusSq_nonneg t) (pow_pos hz 2))
  have hrad : ∀ (z : ℝ) (y : Fin 2 → ℝ),
      radius (![x₀ 0, x₀ 1, z] - screenPoint y) = √(radiusSq (x₀ - y) + z ^ 2) := by
    intro z y
    rw [radius]
    congr 1
    simp [radiusSq, screenPoint, Fin.sum_univ_three, Fin.sum_univ_two]
  have hK : ∀ z : ℝ, 0 < z → ∀ y, diffractionKernel k (![x₀ 0, x₀ 1, z] - screenPoint y) * U₀ y
      = (heightKernel z (x₀ - y) : ℂ) * U₀ y + rest z y := by
    intro z hz y
    have hne : (![x₀ 0, x₀ 1, z] - screenPoint y : Fin 3 → ℝ) ≠ 0 :=
      sub_screenPoint_ne_zero (x := ![x₀ 0, x₀ 1, z]) (by simpa using hz.ne') y
    have h2 : (![x₀ 0, x₀ 1, z] - screenPoint y : Fin 3 → ℝ) 2 = z := by
      rw [sub_screenPoint_apply_two]
      simp
    rw [diffractionKernel_eq k hne, h2, hrad]
    have hr := (hpos z hz (x₀ - y)).ne'
    have hr' : (√(radiusSq (x₀ - y) + z ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
    simp only [hrest, heightKernel]
    push_cast
    field_simp
    ring
  have hHint : ∀ z : ℝ, 0 < z → Integrable fun y => (heightKernel z (x₀ - y) : ℂ) * U₀ y := by
    intro z hz
    have hcont : Continuous fun y => (heightKernel z (x₀ - y) : ℂ) := by
      refine continuous_ofReal.comp ?_
      unfold heightKernel
      refine continuous_const.div (by fun_prop) fun y => ?_
      have := hpos z hz (x₀ - y)
      positivity
    refine hU.bdd_mul (c := z / (2 * π * z ^ 3)) hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hle : z ≤ √(radiusSq (x₀ - y) + z ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (radiusSq_nonneg _))
    rw [norm_real, heightKernel, Real.norm_of_nonneg (div_nonneg hz.le (by positivity))]
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hle 3) Real.two_pi_pos.le)
  have hbound : ∀ z : ℝ, 0 < z → ∀ y, ‖rest z y‖ ≤ k ^ 2 / (4 * π) * ‖U₀ y‖ := by
    intro z hz y
    simp only [hrest]
    set r := √(radiusSq (x₀ - y) + z ^ 2) with hr
    have hr0 : 0 < r := hpos z hz _
    have hzr : z ≤ r := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (radiusSq_nonneg _))
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg
      (show 0 ≤ heightKernel z (x₀ - y) from div_nonneg hz.le (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (norm_one_sub_mul_exp_sub_one_le (k * r))
      (div_nonneg hz.le (by positivity))).trans ?_
    have h : z / (2 * π * r ^ 3) * ((k * r) ^ 2 / 2) = k ^ 2 / (4 * π) * (z / r) := by
      field_simp
      ring
    rw [h]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hr0).2 hzr)
  have hmeas : ∀ z : ℝ, 0 < z → AEStronglyMeasurable (rest z) volume := by
    intro z hz
    have hcont : Continuous fun y => (heightKernel z (x₀ - y) : ℂ)
        * ((1 - I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ))
          * exp (I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ)) - 1) := by
      refine (continuous_ofReal.comp ?_).mul (by fun_prop)
      unfold heightKernel
      refine continuous_const.div (by fun_prop) fun y => ?_
      have := hpos z hz (x₀ - y)
      positivity
    exact hcont.aestronglyMeasurable.mul hU.aestronglyMeasurable
  -- the two limits
  have h1 : Tendsto (fun z : ℝ => ∫ w, (poissonKernel w : ℂ) * U₀ (x₀ - z • w)) (𝓝[>] 0)
      (𝓝 (U₀ x₀)) := by
    have hlim : ∫ w, (poissonKernel w : ℂ) * U₀ x₀ = U₀ x₀ := by
      rw [integral_mul_const, integral_complex_ofReal, integral_poissonKernel, ofReal_one,
        one_mul]
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun w => poissonKernel w * C)
      (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ae_of_all _ fun w => ?_)
      (integrable_poissonKernel.mul_const C) (ae_of_all _ fun w => ?_)
    · refine (continuous_ofReal.comp continuous_poissonKernel).aestronglyMeasurable.mul ?_
      rcases eq_or_ne z 0 with rfl | hz
      · simpa using aestronglyMeasurable_const
      refine hU.aestronglyMeasurable.comp_quasiMeasurePreserving ?_
      refine (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving.comp ?_
      exact Measure.quasiMeasurePreserving_smul volume hz
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (poissonKernel_nonneg w)]
      exact mul_le_mul_of_nonneg_left (hC _) (poissonKernel_nonneg w)
    · refine tendsto_const_nhds.mul (hc.tendsto.comp ?_)
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun z : ℝ => x₀ - z • w).tendsto' 0 x₀ (by simp)
  have h2 : Tendsto (fun z : ℝ => ∫ y, rest z y) (𝓝[>] 0) (𝓝 0) := by
    rw [← integral_zero (Fin 2 → ℝ) ℂ]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => k ^ 2 / (4 * π) * ‖U₀ y‖)
      (eventually_nhdsWithin_of_forall hmeas)
      (eventually_nhdsWithin_of_forall fun z hz => ae_of_all _ (hbound z hz))
      (hU.norm.const_mul _) ?_
    have hae : ∀ᵐ y : Fin 2 → ℝ, y ≠ x₀ := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hae] with y hy
    have hρ : 0 < radiusSq (x₀ - y) := radiusSq_pos (sub_ne_zero.2 (Ne.symm hy))
    have hcont : ContinuousAt (fun z : ℝ => (heightKernel z (x₀ - y) : ℂ)
        * ((1 - I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ))
          * exp (I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ)) - 1) * U₀ y) 0 := by
      refine ((continuous_ofReal.continuousAt.comp ?_).mul
        (by fun_prop : Continuous fun z : ℝ => (1 - I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ))
          * exp (I * (k * √(radiusSq (x₀ - y) + z ^ 2) : ℝ)) - 1).continuousAt).mul_const _
      unfold heightKernel
      refine continuousAt_id.div (by fun_prop) ?_
      have : 0 < √(radiusSq (x₀ - y) + 0 ^ 2) := by
        rw [zero_pow two_ne_zero, add_zero]
        exact Real.sqrt_pos.2 hρ
      positivity
    have h0 := hcont.tendsto
    simp only [heightKernel, zero_div, ofReal_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  refine eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => ?_
  have hr : Integrable (rest z) :=
    (hU.norm.const_mul (k ^ 2 / (4 * π))).mono' (hmeas z hz) (ae_of_all _ (hbound z hz))
  dsimp only
  unfold screenField
  rw [← integral_heightKernel_mul hz, ← integral_add (hHint z hz) hr]
  exact integral_congr_ae (ae_of_all _ fun y => (hK z hz y).symm)

/-! ### A bounded opening -/

/-- **Kirchhoff's assumption**: the field in the plane of the screen is the incident field `f` in
the opening `Ω` and zero on the screen. -/
noncomputable def apertureField (Ω : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℂ) :
    (Fin 2 → ℝ) → ℂ :=
  Ω.indicator f

variable {Ω : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → ℂ}

theorem apertureField_eq_zero_of_notMem_closure {y : Fin 2 → ℝ} (hy : y ∉ closure Ω) :
    apertureField Ω f y = 0 :=
  indicator_of_notMem (fun h => hy (subset_closure h)) f

theorem integrable_apertureField (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hf : Continuous f) : Integrable (apertureField Ω f) :=
  (integrable_indicator_iff hΩ).2
    ((hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)

theorem exists_norm_apertureField_le (hb : Bornology.IsBounded Ω) (hf : Continuous f) :
    ∃ C, ∀ y, ‖apertureField Ω f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : y ∈ Ω
  · rw [apertureField, indicator_of_mem hy]
    exact (hC y (subset_closure hy)).trans (le_max_left _ _)
  · simp [apertureField, hy]

/-- The field behind a bounded opening solves the Helmholtz equation for `z > 0`. -/
theorem isHelmholtzOn_apertureField (k : ℝ) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hf : Continuous f) :
    IsHelmholtzOn k (screenField k (apertureField Ω f)) {x | 0 < x 2} :=
  isHelmholtzOn_screenField k hb.isCompact_closure (integrable_apertureField hΩ hb hf)
    fun _ hy => apertureField_eq_zero_of_notMem_closure hy

/-- In the opening the field tends to the incident field. -/
theorem tendsto_apertureField_of_mem_interior (k : ℝ) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hf : Continuous f) {x₀ : Fin 2 → ℝ} (hx : x₀ ∈ interior Ω) :
    Tendsto (fun z : ℝ => screenField k (apertureField Ω f) ![x₀ 0, x₀ 1, z]) (𝓝[>] 0)
      (𝓝 (f x₀)) := by
  obtain ⟨C, hC⟩ := exists_norm_apertureField_le hb hf
  have h : apertureField Ω f =ᶠ[𝓝 x₀] f := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    exact indicator_of_mem hy f
  have e : apertureField Ω f x₀ = f x₀ := h.eq_of_nhds
  rw [← e]
  exact tendsto_screenField k (integrable_apertureField hΩ hb hf) hC
    ((hf.continuousAt).congr h.symm)

/-- On the screen the field tends to zero. -/
theorem tendsto_apertureField_of_notMem_closure (k : ℝ) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hf : Continuous f) {x₀ : Fin 2 → ℝ} (hx : x₀ ∉ closure Ω) :
    Tendsto (fun z : ℝ => screenField k (apertureField Ω f) ![x₀ 0, x₀ 1, z]) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_apertureField_le hb hf
  have h : apertureField Ω f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact apertureField_eq_zero_of_notMem_closure hy
  have e : apertureField Ω f x₀ = 0 := apertureField_eq_zero_of_notMem_closure hx
  rw [← e]
  exact tendsto_screenField k (integrable_apertureField hΩ hb hf) hC
    (continuousAt_const.congr h.symm)

end PhysicsMath.Optics.Diffraction
