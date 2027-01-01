module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.ExpRemainder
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
- `norm_diffractionKernel_sub_le`: `K` is the Poisson kernel of the half space up to a bounded
  function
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

/-- The kernel differs from the Poisson kernel `z/(2πr³)` of the half space by a bounded
function. -/
theorem norm_diffractionKernel_sub_le (k : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ‖diffractionKernel k x - (x 2 / (2 * π * radius x ^ 3) : ℝ)‖ ≤ k ^ 2 / (4 * π) := by
  have hr0 : 0 < radius x := radius_pos hx
  have hr : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have h2 : |x 2| ≤ radius x := Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
  have e : diffractionKernel k x - (x 2 / (2 * π * radius x ^ 3) : ℝ)
      = (x 2 / (2 * π * radius x ^ 3) : ℝ)
        * ((1 - I * (k * radius x : ℝ)) * exp (I * (k * radius x : ℝ)) - 1) := by
    rw [diffractionKernel_eq k hx]
    push_cast
    field_simp
  rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (a := 2 * π * radius x ^ 3) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_one_sub_mul_exp_sub_one_le (k * radius x))
    (by positivity)).trans ?_
  have h : |x 2| / (2 * π * radius x ^ 3) * ((k * radius x) ^ 2 / 2)
      = k ^ 2 / (4 * π) * (|x 2| / radius x) := by
    field_simp
    ring
  rw [h]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hr0).2 h2)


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
      = ∫ w, poissonKernel w • U₀ (x₀ - z • w) := by
  -- substitute `y = x₀ - z w`
  rw [← integral_sub_left_eq_self (fun y => (heightKernel z (x₀ - y) : ℂ) * U₀ y) volume x₀]
  simp only [sub_sub_cancel]
  have h := Measure.integral_comp_smul (volume : Measure (Fin 2 → ℝ))
    (fun t => (heightKernel z t : ℂ) * U₀ (x₀ - t)) z
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hz 2))] at h
  have e : ∀ w : Fin 2 → ℝ, (heightKernel z (z • w) : ℂ) * U₀ (x₀ - z • w)
      = (z ^ 2)⁻¹ • (poissonKernel w • U₀ (x₀ - z • w)) := by
    intro w
    rw [heightKernel_eq hz, inv_smul_smul₀ hz.ne', ofReal_mul, real_smul, real_smul, mul_assoc]
  simp only [e, integral_smul] at h
  exact (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 2 hz.ne')) h).symm

private theorem continuous_heightKernel_sub {z : ℝ} (hz : 0 < z) (x₀ : Fin 2 → ℝ) :
    Continuous fun y => (heightKernel z (x₀ - y) : ℂ) := by
  refine continuous_ofReal.comp ?_
  unfold heightKernel
  refine continuous_const.div (by fun_prop) fun y => ?_
  have : 0 < √(radiusSq (x₀ - y) + z ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (radiusSq_nonneg _) (pow_pos hz 2))
  positivity

private theorem integrable_heightKernel_mul {z : ℝ} (hz : 0 < z) {U₀ : (Fin 2 → ℝ) → ℂ}
    (hU : Integrable U₀) (x₀ : Fin 2 → ℝ) :
    Integrable fun y => (heightKernel z (x₀ - y) : ℂ) * U₀ y := by
  refine hU.bdd_mul (c := z / (2 * π * z ^ 3))
    (continuous_heightKernel_sub hz x₀).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hle : z ≤ √(radiusSq (x₀ - y) + z ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (radiusSq_nonneg _))
  rw [norm_real, heightKernel, Real.norm_of_nonneg (div_nonneg hz.le (by positivity))]
  exact div_le_div_of_nonneg_left hz.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hle 3) Real.two_pi_pos.le)

/-- The distance from the point of the screen `y` to the point at the height `z` above `x₀`. -/
private theorem radius_sub_screenPoint (x₀ y : Fin 2 → ℝ) (z : ℝ) :
    radius (![x₀ 0, x₀ 1, z] - screenPoint y) = √(radiusSq (x₀ - y) + z ^ 2) := by
  rw [radius]
  congr 1
  simp [radiusSq, screenPoint, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The diffraction kernel differs from the kernel of the height by a bounded term that vanishes on
the screen: the integral of this difference times `U₀` is a remainder that tends to zero. -/
private theorem integrable_and_tendsto_integral_kernel_sub (k : ℝ) {U₀ : (Fin 2 → ℝ) → ℂ}
    (hU : Integrable U₀) (x₀ : Fin 2 → ℝ) :
    (∀ z : ℝ, 0 < z → Integrable fun y =>
        (diffractionKernel k (![x₀ 0, x₀ 1, z] - screenPoint y)
          - (heightKernel z (x₀ - y) : ℂ)) * U₀ y) ∧
      Tendsto (fun z : ℝ => ∫ y, (diffractionKernel k (![x₀ 0, x₀ 1, z] - screenPoint y)
        - (heightKernel z (x₀ - y) : ℂ)) * U₀ y) (𝓝[>] 0) (𝓝 0) := by
  set v : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ := fun z y => ![x₀ 0, x₀ 1, z] - screenPoint y with hv
  set rest : ℝ → (Fin 2 → ℝ) → ℂ := fun z y =>
    (diffractionKernel k (v z y) - (heightKernel z (x₀ - y) : ℂ)) * U₀ y with hrest
  have hrad : ∀ (z : ℝ) (y : Fin 2 → ℝ), radius (v z y) = √(radiusSq (x₀ - y) + z ^ 2) :=
    fun z y => radius_sub_screenPoint x₀ y z
  have hv2 : ∀ z y, v z y 2 = z := fun z y => by simp [hv, screenPoint]
  have hne : ∀ z : ℝ, 0 < z → ∀ y, v z y ≠ 0 := fun z hz y =>
    sub_screenPoint_ne_zero (x := ![x₀ 0, x₀ 1, z]) (by simpa using hz.ne') y
  have hbound : ∀ z : ℝ, 0 < z → ∀ y, ‖rest z y‖ ≤ k ^ 2 / (4 * π) * ‖U₀ y‖ := by
    intro z hz y
    rw [hrest]
    dsimp only
    rw [norm_mul, heightKernel, ← hrad]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h := norm_diffractionKernel_sub_le k (hne z hz y)
    rwa [hv2] at h
  have hmeas : ∀ z : ℝ, 0 < z → AEStronglyMeasurable (rest z) volume := by
    intro z hz
    have hK : Continuous fun y => diffractionKernel k (v z y) :=
      (contDiffOn_diffractionKernel k (n := 0)).continuousOn.comp_continuous
        (by simp only [hv]; fun_prop) (hne z hz)
    exact (hK.sub (continuous_heightKernel_sub hz x₀)).aestronglyMeasurable.mul
      hU.aestronglyMeasurable
  refine ⟨fun z hz => (hU.norm.const_mul (k ^ 2 / (4 * π))).mono' (hmeas z hz)
    (ae_of_all _ (hbound z hz)), ?_⟩
  change Tendsto (fun z => ∫ y, rest z y) (𝓝[>] 0) (𝓝 0)
  rw [← integral_zero (Fin 2 → ℝ) ℂ]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => k ^ 2 / (4 * π) * ‖U₀ y‖)
    (eventually_nhdsWithin_of_forall hmeas)
    (eventually_nhdsWithin_of_forall fun z hz => ae_of_all _ (hbound z hz))
    (hU.norm.const_mul _) ?_
  have hae : ∀ᵐ y : Fin 2 → ℝ, y ≠ x₀ := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hae] with y hy
  have hρ : 0 < √(radiusSq (x₀ - y) + 0 ^ 2) := by
    rw [zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_pos.2 (radiusSq_pos (sub_ne_zero.2 (Ne.symm hy)))
  have h0 : v 0 y ≠ 0 := fun h => by
    rw [← hrad, h, radius_eq_zero.2 rfl] at hρ
    exact hρ.false
  have hK0 : ContinuousAt (diffractionKernel k) (v 0 y) :=
    (contDiffOn_diffractionKernel k (n := 0)).continuousOn.continuousAt (isOpen_ne.mem_nhds h0)
  have hK : ContinuousAt (fun z => diffractionKernel k (v z y)) 0 :=
    hK0.comp (f := fun z => v z y) (by simp only [hv]; fun_prop)
  have hHc : ContinuousAt (fun z => (heightKernel z (x₀ - y) : ℂ)) 0 := by
    refine continuous_ofReal.continuousAt.comp ?_
    unfold heightKernel
    refine continuousAt_id.div (by fun_prop) ?_
    positivity
  have e : (diffractionKernel k (v 0 y) - (heightKernel 0 (x₀ - y) : ℂ)) * U₀ y = 0 := by
    simp [diffractionKernel_eq k h0, hv2, heightKernel]
  rw [← e]
  exact ((hK.sub hHc).mul_const _).tendsto.mono_left nhdsWithin_le_nhds

/-- **The boundary values**: at a point where the bounded integrable `U₀` is continuous, the field
tends to `U₀` as the point approaches the screen. -/
theorem tendsto_screenField (k : ℝ) {U₀ : (Fin 2 → ℝ) → ℂ} (hU : Integrable U₀) {C : ℝ}
    (hC : ∀ y, ‖U₀ y‖ ≤ C) {x₀ : Fin 2 → ℝ} (hc : ContinuousAt U₀ x₀) :
    Tendsto (fun z : ℝ => screenField k U₀ ![x₀ 0, x₀ 1, z]) (𝓝[>] 0) (𝓝 (U₀ x₀)) := by
  -- the field is the Poisson integral plus a remainder
  obtain ⟨hr, h2⟩ := integrable_and_tendsto_integral_kernel_sub k hU x₀
  have h1 : Tendsto (fun z : ℝ => ∫ w, poissonKernel w • U₀ (x₀ - z • w)) (𝓝[>] 0)
      (𝓝 (U₀ x₀)) :=
    (tendsto_integral_poissonKernel_smul hU.aestronglyMeasurable hC hc).mono_left
      nhdsWithin_le_nhds
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  refine eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => ?_
  dsimp only
  unfold screenField
  rw [← integral_heightKernel_mul hz,
    ← integral_add (integrable_heightKernel_mul hz hU x₀) (hr z hz)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  ring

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
