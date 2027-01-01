module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PhysicsMath.Mathematics.IsotropicLength

/-!
# The shortest closed curve with an isotropic density of mass

Let `v : [0, ℓ] → ℂ` be a closed curve with a continuous derivative, and let `P ≥ 0` be a continuous
density of mass on it with the total mass `1` and the covariance matrix `C`. The length `L` of the
curve satisfies `L⁴ ≥ 729 · 4 det C`. In particular **`L ≥ 3√3`** if the mean is zero and the
variance is `1/2` in every direction. This is the continuous form of `IsotropicLength.lean`: the
moments of the density are a limit of the moments of finitely many masses on the curve. Pure
mathematics; no physical assumption is used.

## Main results
- `two_mul_sub_le_integral_abs`: a closed tour on a line
- `integral_integral_abs_component`: the length of a curve as an integral over its projections
- `covarianceDet_le_integral_norm`: the bound for finitely many masses on the curve
- `covariance_le_integral_norm`: **the bound for a density**
- `three_sqrt_three_le_integral_norm`: **the length is at least `3√3`**
-/

@[expose] public section

open Complex Finset MeasureTheory

namespace PhysicsMath.Mathematics

variable {ℓ : ℝ}

/-- **A closed tour on a line** is at least twice as long as the distance of any two points that it
visits. -/
theorem two_mul_sub_le_integral_abs {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hc : f ℓ = f 0) {x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) : 2 * (f x - f y) ≤ ∫ t in 0..ℓ, |f' t| := by
  have hi : ∀ a b, IntervalIntegrable f' volume a b := fun a b => hf'.intervalIntegrable a b
  have hi' : ∀ a b, IntervalIntegrable (fun t => |f' t|) volume a b := fun a b =>
    hf'.abs.intervalIntegrable a b
  have h1 : ∀ a b, a ≤ b → |f b - f a| ≤ ∫ t in a..b, |f' t| := fun a b hab => by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hi a b)]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∀ a b, a ∈ Set.Icc 0 ℓ → b ∈ Set.Icc 0 ℓ → a ≤ b →
      2 * |f b - f a| ≤ ∫ t in 0..ℓ, |f' t| := fun a b ha hb hab => by
    have h3 := h1 0 a ha.1
    have h4 := h1 a b hab
    have h5 := h1 b ℓ hb.2
    have h6 : |f b - f a| ≤ |f a - f 0| + |f ℓ - f b| := by
      rw [hc, ← abs_neg (f b - f a)]
      exact (abs_add_le _ _).trans_eq' (by congr 1; ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi' 0 a) (hi' a ℓ),
      ← intervalIntegral.integral_add_adjacent_intervals (hi' a b) (hi' b ℓ)]
    linarith
  rcases le_total x y with h | h
  · refine le_trans ?_ (h2 x y hx hy h)
    linarith [neg_abs_le (f y - f x)]
  · refine le_trans ?_ (h2 y x hy hx h)
    linarith [le_abs_self (f x - f y)]

/-- The length of a curve is a quarter of the integral of the lengths of its projections over all
directions. -/
theorem integral_integral_abs_component {w : ℝ → ℂ} (hw : Continuous w) (ℓ : ℝ) :
    ∫ θ in 0..2 * Real.pi, ∫ x in 0..ℓ, |(w x).re * Real.cos θ + (w x).im * Real.sin θ|
      = 4 * ∫ x in 0..ℓ, ‖w x‖ := by
  rw [intervalIntegral_intervalIntegral_swap, ← intervalIntegral.integral_const_mul]
  · exact intervalIntegral.integral_congr fun x _ => integral_abs_component (w x)
  · have h1 : Continuous (Function.uncurry fun θ x =>
        |(w x).re * Real.cos θ + (w x).im * Real.sin θ|) := by
      unfold Function.uncurry
      fun_prop
    exact (h1.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

section curve

variable {v v' : ℝ → ℂ}

/-- **The bound for finitely many masses on a closed curve**: with the weights `μ` at the points
`v (s k)` and their covariance matrix `C`, `729 · 4 det C ≤ L⁴`. -/
theorem covarianceDet_le_integral_norm (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v')
    (hc : v ℓ = v 0) {ι : Type*} [Fintype ι] {s : ι → ℝ} {μ : ι → ℝ}
    (hs : ∀ k, s k ∈ Set.Icc 0 ℓ) (h0 : ∀ k, 0 ≤ μ k) (h1 : ∑ k, μ k = 1) :
    729 * covarianceDet (fun k => v (s k)) μ ≤ (∫ x in 0..ℓ, ‖v' x‖) ^ 4 := by
  refine covarianceDet_le_of_shadow h0 h1 (W := fun θ =>
    ∫ x in 0..ℓ, |(v' x).re * Real.cos θ + (v' x).im * Real.sin θ|)
    (Continuous.intervalIntegrable ?_ _ _) (integral_integral_abs_component hv' ℓ)
    fun i j θ => ?_
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 ℓ
    unfold Function.uncurry
    fun_prop
  · have h3 := two_mul_sub_le_integral_abs (ℓ := ℓ)
      (f := fun x => (v x).re * Real.cos θ + (v x).im * Real.sin θ)
      (f' := fun x => (v' x).re * Real.cos θ + (v' x).im * Real.sin θ)
      (fun x => ((reCLM.hasFDerivAt.comp_hasDerivAt x (hv x)).mul_const _).add
        ((imCLM.hasFDerivAt.comp_hasDerivAt x (hv x)).mul_const _))
      (by fun_prop) (by rw [hc]) (hs i) (hs j)
    refine le_of_eq_of_le ?_ h3
    rw [sub_re, sub_im]
    ring

/-- **The bound for a density of mass on a closed curve**: `729 · 4 det C ≤ L⁴` for a density `P`
with the total mass `1` and the covariance matrix `C`. -/
theorem covariance_le_integral_norm (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v')
    (hℓ : 0 ≤ ℓ) (hc : v ℓ = v 0) {P : ℝ → ℝ} (hP : Continuous P) (h0 : ∀ x, 0 ≤ P x)
    (h1 : ∫ x in 0..ℓ, P x = 1) :
    729 * ((∫ x in 0..ℓ, P x * normSq (v x)) - normSq (∫ x in 0..ℓ, P x * v x)) ^ 2
      - 729 * normSq ((∫ x in 0..ℓ, P x * v x ^ 2) - (∫ x in 0..ℓ, P x * v x) ^ 2)
      ≤ (∫ x in 0..ℓ, ‖v' x‖) ^ 4 := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  -- the moments of a mass at one point, and those that obey the bound
  set g : ℝ → ℂ × ℂ × ℝ := fun x => (v x, v x ^ 2, normSq (v x)) with hg
  have hgc : Continuous g := by fun_prop
  set C : Set (ℂ × ℂ × ℝ) := {m | 729 * (m.2.2 - normSq m.1) ^ 2
    - 729 * normSq (m.2.1 - m.1 ^ 2) ≤ (∫ x in 0..ℓ, ‖v' x‖) ^ 4} with hC
  have hCc : IsClosed C := isClosed_le (by fun_prop) continuous_const
  have hsub : convexHull ℝ (g '' Set.Icc 0 ℓ) ⊆ C := fun m hm => by
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hm
    choose s hs hsz using hz
    have h2 := covarianceDet_le_integral_norm hv hv' hc hs hw0 hw1
    have e1 : ∑ k, w k • z k = (∑ k, (w k : ℂ) * v (s k), ∑ k, (w k : ℂ) * v (s k) ^ 2,
        ∑ k, w k * normSq (v (s k))) := by
      simp only [← hsz, hg, Prod.smul_mk, real_smul, smul_eq_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sum, Prod.snd_sum]
    rw [e1]
    rw [covarianceDet, mul_sub] at h2
    exact h2
  -- the density as a probability measure
  set μ : Measure ℝ := (volume.restrict (Set.Ioc 0 ℓ)).withDensity fun x => ENNReal.ofReal (P x)
    with hμ
  have hPi : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}, Continuous f →
      IntegrableOn f (Set.Ioc 0 ℓ) := fun hf =>
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hPi hP) (.of_forall h0),
      ← intervalIntegral.integral_of_le hℓ, h1, ENNReal.ofReal_one]⟩
  have hint : ∫ x, g x ∂μ = (∫ x in 0..ℓ, (P x : ℂ) * v x, ∫ x in 0..ℓ, (P x : ℂ) * v x ^ 2,
      ∫ x in 0..ℓ, P x * normSq (v x)) := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    simp only [ENNReal.toReal_ofReal (h0 _), hg, Prod.smul_mk, real_smul, smul_eq_mul]
    rw [integral_pair (hPi (by fun_prop)) (hPi (by fun_prop)),
      integral_pair (hPi (by fun_prop)) (hPi (by fun_prop))]
    simp only [intervalIntegral.integral_of_le hℓ]
  have hmem : ∫ x, g x ∂μ ∈ closure (convexHull ℝ (g '' Set.Icc 0 ℓ)) := by
    refine (convex_convexHull ℝ _).closure.integral_mem isClosed_closure ?_ ?_
    · rw [hμ]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact subset_closure (subset_convexHull ℝ _ ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩)
    · rw [hμ, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
      simp only [ENNReal.toReal_ofReal (h0 _)]
      exact hPi (by fun_prop)
  have h3 := closure_minimal hsub hCc hmem
  rw [hint] at h3
  exact h3

/-- **The shortest closed curve with an isotropic density of mass** has at least the length `3√3`:
the mean is zero, and the variance is `1/2` in every direction. -/
theorem three_sqrt_three_le_integral_norm (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v')
    (hℓ : 0 ≤ ℓ) (hc : v ℓ = v 0) {P : ℝ → ℝ} (hP : Continuous P) (h0 : ∀ x, 0 ≤ P x)
    (h1 : ∫ x in 0..ℓ, P x = 1) (h2 : ∫ x in 0..ℓ, P x * v x = 0)
    (h3 : ∫ x in 0..ℓ, P x * v x ^ 2 = 0) (h4 : ∫ x in 0..ℓ, P x * normSq (v x) = 1) :
    3 * √3 ≤ ∫ x in 0..ℓ, ‖v' x‖ := by
  have h5 := covariance_le_integral_norm hv hv' hℓ hc hP h0 h1
  rw [h2, h3, h4] at h5
  refine three_sqrt_three_le_of_pow
    (intervalIntegral.integral_nonneg hℓ fun _ _ => norm_nonneg _) (le_of_eq_of_le ?_ h5)
  simp

end curve

end PhysicsMath.Mathematics
