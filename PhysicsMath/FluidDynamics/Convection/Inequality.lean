module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.LayerFourier
public import PhysicsMath.Mathematics.LayerGradient
public import PhysicsMath.Mathematics.Wirtinger
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Patterns.Convection

/-!
# The inequality behind the threshold of convection

For periodic fields in the layer `0 ≤ x₃ ≤ 1`, a divergence-free `u` and a scalar `φ` with
`u₃ = φ = 0` at the walls,
`2 ∫ u₃ φ ≤ (27π⁴/4)^{−1/2} (∫|∇u|² + ∫|∇φ|²)`,
for all periods. Rayleigh's number `27π⁴/4` enters here without any linearization.

The proof uses the Fourier coefficients in `(x₁, x₂)` at a fixed height. For the wave vector
`κ ≠ 0` the condition `div u = 0` gives `|u₃'| ≤ |κ| |(u₁, u₂)|`, and Wirtinger's inequality and
`critical_rayleigh` finish.

## Physical assumptions
None: this is analysis.

## Main results
- `two_mul_layerIntegral_le`

## References
- D. D. Joseph, *On the stability of the Boussinesq equations*, Arch. Ration. Mech. Anal. **20**,
  59 (1965)
-/

@[expose] public section

open MeasureTheory Set Real Complex intervalIntegral PhysicsMath.Mathematics
  PhysicsMath.ContinuumMechanics
open scoped ComplexConjugate

namespace PhysicsMath.FluidDynamics.Convection

/-- Wirtinger's inequalities for a complex function that vanishes at both ends of `[0, 1]`. -/
private theorem wirtinger_complex {a a' a'' : ℝ → ℂ} (h1 : ∀ z, HasDerivAt a (a' z) z)
    (h2 : ∀ z, HasDerivAt a' (a'' z) z) (hc : Continuous a'') (h0 : a 0 = 0) (h3 : a 1 = 0) :
    π ^ 2 * (∫ z in (0 : ℝ)..1, ‖a z‖ ^ 2) ≤ (∫ z in (0 : ℝ)..1, ‖a' z‖ ^ 2)
      ∧ π ^ 4 * (∫ z in (0 : ℝ)..1, ‖a z‖ ^ 2) ≤ ∫ z in (0 : ℝ)..1, ‖a'' z‖ ^ 2 := by
  have ca : Continuous a := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have ca' : Continuous a' := continuous_iff_continuousAt.2 fun z => (h2 z).continuousAt
  have real : ∀ L : ℂ →L[ℝ] ℝ,
      π ^ 2 * (∫ z in (0 : ℝ)..1, L (a z) ^ 2) ≤ (∫ z in (0 : ℝ)..1, L (a' z) ^ 2)
        ∧ π ^ 4 * (∫ z in (0 : ℝ)..1, L (a z) ^ 2) ≤ ∫ z in (0 : ℝ)..1, L (a'' z) ^ 2 := by
    intro L
    have d1 : ∀ z, HasDerivAt (fun z => L (a z)) (L (a' z)) z := fun z =>
      L.hasFDerivAt.comp_hasDerivAt z (h1 z)
    have d2 : ∀ z, HasDerivAt (fun z => L (a' z)) (L (a'' z)) z := fun z =>
      L.hasFDerivAt.comp_hasDerivAt z (h2 z)
    have e1 : deriv (fun z => L (a z)) = fun z => L (a' z) := funext fun z => (d1 z).deriv
    have e2 : deriv (fun z => L (a' z)) = fun z => L (a'' z) := funext fun z => (d2 z).deriv
    have s1 : ContDiff ℝ 1 fun z => L (a' z) :=
      contDiff_one_iff_deriv.2 ⟨fun z => (d2 z).differentiableAt, e2 ▸ L.continuous.comp hc⟩
    have s2 : ContDiff ℝ 2 fun z => L (a z) := by
      rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
      exact ⟨fun z => (d1 z).differentiableAt, by simp, e1 ▸ s1⟩
    have z0 : L (a 0) = 0 := by rw [h0, map_zero]
    have z1 : L (a 1) = 0 := by rw [h3, map_zero]
    have w1 := wirtinger (s2.of_le one_le_two) one_pos z0 z1
    have w2 := sq_wirtinger_second s2 one_pos z0 z1
    rw [e1, div_one] at w1
    rw [e1, e2, div_one] at w2
    exact ⟨w1, w2⟩
  have split : ∀ {u : ℝ → ℂ}, Continuous u → ∫ z in (0 : ℝ)..1, ‖u z‖ ^ 2
      = (∫ z in (0 : ℝ)..1, (u z).re ^ 2) + ∫ z in (0 : ℝ)..1, (u z).im ^ 2 := by
    intro u hu
    have c1 : Continuous fun z => (u z).re ^ 2 := (continuous_re.comp hu).pow 2
    have c2 : Continuous fun z => (u z).im ^ 2 := (continuous_im.comp hu).pow 2
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine integral_congr fun z _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [split ca, split ca', split hc, mul_add, mul_add]
  exact ⟨add_le_add (real reCLM).1 (real imCLM).1, add_le_add (real reCLM).2 (real imCLM).2⟩

/-- Cauchy–Schwarz for two real weights. -/
private theorem norm_sq_add_le (k l : ℝ) (b c : ℂ) :
    ‖(k : ℂ) * b + (l : ℂ) * c‖ ^ 2 ≤ (k ^ 2 + l ^ 2) * (‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [sq_nonneg (k * c.re - l * b.re), sq_nonneg (k * c.im - l * b.im)]

/-- The pointwise step: `2 Re(ā f) ≤ λ (α |a|² + β |f|²)` if `λ² α β ≥ 1`. -/
private theorem two_mul_re_le {a f : ℂ} {α β c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : 1 ≤ c ^ 2 * (α * β)) :
    2 * (conj a * f).re ≤ c * (α * ‖a‖ ^ 2 + β * ‖f‖ ^ 2) := by
  have h1 : (conj a * f).re ≤ ‖a‖ * ‖f‖ := by
    refine (re_le_norm _).trans_eq ?_
    rw [norm_mul, RCLike.norm_conj]
  have h2 : 2 * (‖a‖ * ‖f‖) ≤ c * α * ‖a‖ ^ 2 + (c * α)⁻¹ * ‖f‖ ^ 2 := by
    have e : c * α * ‖a‖ ^ 2 + (c * α)⁻¹ * ‖f‖ ^ 2 - 2 * (‖a‖ * ‖f‖)
        = (c * α * ‖a‖ - ‖f‖) ^ 2 / (c * α) := by
      field_simp
      ring
    have : 0 ≤ (c * α * ‖a‖ - ‖f‖) ^ 2 / (c * α) :=
      div_nonneg (sq_nonneg _) (mul_pos hc hα).le
    linarith
  have h3 : (c * α)⁻¹ ≤ c * β := by
    rw [inv_le_iff_one_le_mul₀ (mul_pos hc hα)]
    linear_combination h
  have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖f‖)
  linear_combination 2 * h1 + h2 + this

/-- **The inequality of the threshold**: for periodic fields in the layer `0 ≤ x₃ ≤ 1` with
`div u = 0` and `u₃ = φ = 0` at the walls,
`2 ∫ u₃ φ ≤ (27π⁴/4)^{−1/2} (∫|∇u|² + ∫|∇φ|²)`. -/
theorem two_mul_layerIntegral_le {L₁ L₂ t : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {u : VectorField}
    {φ : ScalarField} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ) (pu : IsCellPeriodic L₁ L₂ u)
    (pφ : IsCellPeriodic L₁ L₂ φ)
    (hdiv : ∀ x y, ∀ z ∈ Icc (0 : ℝ) 1, spatialDiv u (layerPoint t x y z) = 0)
    (u0 : ∀ x y, u (layerPoint t x y 0) 2 = 0) (u1 : ∀ x y, u (layerPoint t x y 1) 2 = 0)
    (φ0 : ∀ x y, φ (layerPoint t x y 0) = 0) (φ1 : ∀ x y, φ (layerPoint t x y 1) = 0) :
    2 * layerIntegral L₁ L₂ 1 (fun x => u x 2 * φ x) t
      ≤ (√(27 * π ^ 4 / 4))⁻¹ * (layerIntegral L₁ L₂ 1 (gradSq u) t
        + layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2) t) := by
  set c := (√(27 * π ^ 4 / 4))⁻¹ with hc
  have hπ := pi_pos
  have hc0 : 0 < c := inv_pos.2 (sqrt_pos.2 (by positivity))
  have hc2 : c ^ 2 * (27 * π ^ 4 / 4) = 1 := by
    rw [hc, inv_pow, sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have huj : ∀ j, ContDiff ℝ 2 fun y => u y j := contDiff_pi.1 hu
  have huj1 : ∀ j, ContDiff ℝ 1 fun y => u y j := fun j => (huj j).of_le one_le_two
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have pj : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => u y j := fun j => pu.comp fun w => w j
  have hd : ∀ (κ : Fin 4) (j : Fin 3), ContDiff ℝ 1 (partialDeriv κ fun y => u y j) :=
    fun _ j => contDiff_partialDeriv (n := 1) (huj j)
  have hdφ : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ φ) := fun _ =>
    contDiff_partialDeriv (n := 1) hφ
  -- the coefficients
  set U : Fin 3 → ℤ × ℤ → ℝ → ℂ := fun j k z => layerCoeff L₁ L₂ (fun y => u y j) t z k with hU
  set D : Fin 3 → Fin 3 → ℤ × ℤ → ℝ → ℂ := fun i j k z =>
    layerCoeff L₁ L₂ (partialDeriv j.succ fun y => u y i) t z k with hD
  set E : Fin 3 → ℤ × ℤ → ℝ → ℂ := fun j k z => layerCoeff L₁ L₂ (partialDeriv j.succ φ) t z k
    with hE
  set f : ℤ × ℤ → ℝ → ℂ := fun k z => layerCoeff L₁ L₂ φ t z k with hf
  have cD : ∀ i j k, Continuous (D i j k) := fun i j k =>
    continuous_layerCoeff (hd _ _).continuous _ _ _ k
  have cE : ∀ j k, Continuous (E j k) := fun j k =>
    continuous_layerCoeff (hdφ _).continuous _ _ _ k
  have cU : ∀ j k, Continuous (U j k) := fun j k =>
    continuous_layerCoeff (huj j).continuous _ _ _ k
  have cf : ∀ k, Continuous (f k) := fun k => continuous_layerCoeff hφ.continuous _ _ _ k
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e0 : (0 : Fin 3).succ = 1 := rfl
  set G : ℤ × ℤ → ℝ → ℝ := fun k z =>
    (∑ i : Fin 3, ∑ j : Fin 3, ‖D i j k z‖ ^ 2) + ∑ j : Fin 3, ‖E j k z‖ ^ 2 with hG
  have cG : ∀ k, Continuous (G k) := fun k =>
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cD i j k).norm.pow 2).add
      (continuous_finsetSum _ fun j _ => (cE j k).norm.pow 2)
  -- the estimate for one wave number
  have mode : ∀ k, ∫ z in (0 : ℝ)..1, 2 * (conj (U 2 k z) * f k z).re
      ≤ c * ∫ z in (0 : ℝ)..1, G k z := by
    intro k
    set κ₁ := 2 * π * k.1 / L₁ with hκ1
    set κ₂ := 2 * π * k.2 / L₂ with hκ2
    have D0 : ∀ (i : Fin 3) z, D i 0 k z = (κ₁ : ℂ) * I * U i k z := fun i z =>
      layerCoeff_partialDeriv_one hL₁ (huj1 i) (pj i) t z k
    have D1 : ∀ (i : Fin 3) z, D i 1 k z = (κ₂ : ℂ) * I * U i k z := fun i z =>
      layerCoeff_partialDeriv_two hL₂ (huj1 i) (pj i) t z k
    have dU : ∀ (i : Fin 3) z, HasDerivAt (U i k) (D i 2 k z) z := fun i z =>
      hasDerivAt_layerCoeff (huj1 i) _ _ _ z k
    have U0 : U 2 k 0 = 0 := layerCoeff_eq_zero u0 k
    have U1 : U 2 k 1 = 0 := layerCoeff_eq_zero u1 k
    -- `div u = 0` for the coefficients
    have div : ∀ z ∈ Icc (0 : ℝ) 1, D 0 0 k z + D 1 1 k z + D 2 2 k z = 0 := by
      intro z hz
      have c1 := (hd 1 0).continuous
      have c2 := (hd 2 1).continuous
      have c3 := (hd 3 2).continuous
      have h := layerCoeff_eq_zero (L₁ := L₁) (L₂ := L₂) (t := t) (z := z)
        (F := fun q => partialDeriv 1 (fun y => u y 0) q + partialDeriv 2 (fun y => u y 1) q
          + partialDeriv 3 (fun y => u y 2) q) (fun x y => by
        have h := hdiv x y z hz
        rwa [spatialDiv, Fin.sum_univ_three, e0, e1, e2] at h) k
      rw [layerCoeff_add (c1.fun_add c2) c3, layerCoeff_add c1 c2] at h
      exact h
    have hGz : ∀ z, G k z = (∑ i : Fin 3, ∑ j : Fin 3, ‖D i j k z‖ ^ 2)
        + ∑ j : Fin 3, ‖E j k z‖ ^ 2 := fun _ => rfl
    have G0 : ∀ z, 0 ≤ G k z := fun z => by
      rw [hGz]
      positivity
    by_cases hk : k = 0
    · have h1 : κ₁ = 0 := by simp [hκ1, hk]
      have h2 : κ₂ = 0 := by simp [hκ2, hk]
      have zero : ∀ z ∈ Icc (0 : ℝ) 1, U 2 k z = 0 := by
        intro z hz
        have h := constant_of_has_deriv_right_zero (f := U 2 k) (a := 0) (b := 1)
          (cU 2 k).continuousOn (fun w hw => by
            have h := div w (Ico_subset_Icc_self hw)
            rw [D0, D1, h1, h2] at h
            simp only [Complex.ofReal_zero, zero_mul, zero_add] at h
            have d := dU 2 w
            rw [h] at d
            exact d.hasDerivWithinAt) z hz
        rw [h, U0]
      have : ∫ z in (0 : ℝ)..1, 2 * (conj (U 2 k z) * f k z).re = 0 := by
        rw [integral_congr (g := fun _ => (0 : ℝ)) fun z hz => by
          rw [uIcc_of_le zero_le_one] at hz
          simp [zero z hz]]
        exact intervalIntegral.integral_zero
      rw [this]
      exact mul_nonneg hc0.le (integral_nonneg zero_le_one fun z _ => G0 z)
    have hκ : κ₁ ^ 2 + κ₂ ^ 2 ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      have z : ∀ (L : ℝ) (m : ℤ), 0 < L → 2 * π * m / L = 0 → m = 0 := by
        intro L m hL h
        rw [div_eq_zero_iff, or_iff_left hL.ne', mul_eq_zero,
          or_iff_right (by positivity : (2 : ℝ) * π ≠ 0)] at h
        exact_mod_cast h
      exact hk (Prod.ext (z L₁ k.1 hL₁ (pow_eq_zero_iff two_ne_zero |>.1 h1))
        (z L₂ k.2 hL₂ (pow_eq_zero_iff two_ne_zero |>.1 h2)))
    set K := κ₁ ^ 2 + κ₂ ^ 2 with hK
    have K0 : 0 < K := lt_of_le_of_ne (by positivity) (Ne.symm hκ)
    -- the derivative of the vertical velocity
    set a' : ℝ → ℂ := D 2 2 k with ha'
    set a'' : ℝ → ℂ := fun z => layerCoeff L₁ L₂ (partialDeriv 3 (partialDeriv 3 fun y => u y 2))
      t z k with ha''
    have da' : ∀ z, HasDerivAt a' (a'' z) z := fun z => by
      have h := hasDerivAt_layerCoeff (hd 3 2) L₁ L₂ t z k
      rw [ha', hD]
      simpa only [e2] using h
    have ca'' : Continuous a'' := continuous_layerCoeff
      (continuous_partialDeriv (hd 3 2)) _ _ _ k
    have w := wirtinger_complex (a := U 2 k) (a' := a') (a'' := a'') (dU 2) da' ca'' U0 U1
    have wf := (wirtinger_complex (a := f k) (a' := E 2 k)
      (a'' := fun z => layerCoeff L₁ L₂ (partialDeriv 3 (partialDeriv 3 φ)) t z k)
      (fun z => hasDerivAt_layerCoeff hφ1 _ _ _ z k)
      (fun z => by
        have h := hasDerivAt_layerCoeff (hdφ 3) L₁ L₂ t z k
        simpa only [hE, e2] using h)
      (continuous_layerCoeff (continuous_partialDeriv (hdφ 3)) _ _ _ k)
      (layerCoeff_eq_zero φ0 k) (layerCoeff_eq_zero φ1 k)).1
    -- the horizontal velocity bounds the derivatives of the vertical one
    have hb : ∀ z ∈ Icc (0 : ℝ) 1,
        ‖a' z‖ ^ 2 ≤ K * (‖U 0 k z‖ ^ 2 + ‖U 1 k z‖ ^ 2) := by
      intro z hz
      have h := div z hz
      rw [D0, D1] at h
      have : a' z = -I * ((κ₁ : ℂ) * U 0 k z + (κ₂ : ℂ) * U 1 k z) := by
        rw [ha']
        linear_combination h
      rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact norm_sq_add_le _ _ _ _
    have hb' : ∀ z ∈ Icc (0 : ℝ) 1,
        ‖a'' z‖ ^ 2 ≤ K * (‖D 0 2 k z‖ ^ 2 + ‖D 1 2 k z‖ ^ 2) := by
      -- differentiate the relation inside the layer and extend by continuity
      have inner : EqOn a'' (fun z => -I * ((κ₁ : ℂ) * D 0 2 k z + (κ₂ : ℂ) * D 1 2 k z))
          (Ioo 0 1) := by
        intro z hz
        have h1 : HasDerivAt (fun w => -I * ((κ₁ : ℂ) * U 0 k w + (κ₂ : ℂ) * U 1 k w))
            (-I * ((κ₁ : ℂ) * D 0 2 k z + (κ₂ : ℂ) * D 1 2 k z)) z :=
          (((dU 0 z).const_mul _).add ((dU 1 z).const_mul _)).const_mul _
        have h2 : a' =ᶠ[nhds z] fun w => -I * ((κ₁ : ℂ) * U 0 k w + (κ₂ : ℂ) * U 1 k w) := by
          filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
          have h := div w (Ioo_subset_Icc_self hw)
          rw [D0, D1] at h
          rw [ha']
          linear_combination h
        exact (da' z).unique (h1.congr_of_eventuallyEq h2)
      have cl : EqOn a'' (fun z => -I * ((κ₁ : ℂ) * D 0 2 k z + (κ₂ : ℂ) * D 1 2 k z))
          (Icc 0 1) := by
        have h := inner.closure ca'' (continuous_const.mul
          ((continuous_const.mul (cD 0 2 k)).add (continuous_const.mul (cD 1 2 k))))
        rwa [closure_Ioo zero_ne_one] at h
      intro z hz
      rw [cl hz, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact norm_sq_add_le _ _ _ _
    -- the lower bound for the gradients
    set α := (π ^ 2 + K) ^ 2 / K with hα
    set β := π ^ 2 + K with hβ
    have low : ∀ z ∈ Icc (0 : ℝ) 1, K⁻¹ * ‖a'' z‖ ^ 2 + 2 * ‖a' z‖ ^ 2 + K * ‖U 2 k z‖ ^ 2
        + (K * ‖f k z‖ ^ 2 + ‖E 2 k z‖ ^ 2) ≤ G k z := by
      intro z hz
      have sq : ∀ (m : ℝ) (w : ℂ), ‖(m : ℂ) * I * w‖ ^ 2 = m ^ 2 * ‖w‖ ^ 2 := fun m w => by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_pow,
          Real.norm_eq_abs, sq_abs]
      have E0 : E 0 k z = (κ₁ : ℂ) * I * f k z :=
        layerCoeff_partialDeriv_one hL₁ hφ1 pφ t z k
      have E1 : E 1 k z = (κ₂ : ℂ) * I * f k z :=
        layerCoeff_partialDeriv_two hL₂ hφ1 pφ t z k
      have p1 : K⁻¹ * ‖a'' z‖ ^ 2 ≤ ‖D 0 2 k z‖ ^ 2 + ‖D 1 2 k z‖ ^ 2 := by
        rw [inv_mul_le_iff₀ K0]
        exact hb' z hz
      have p2 := hb z hz
      rw [hGz]
      simp only [Fin.sum_univ_three, D0, D1, E0, E1, sq]
      rw [← ha']
      linear_combination p1 + p2
    have c1 : Continuous fun z => K⁻¹ * ‖a'' z‖ ^ 2 := continuous_const.mul (ca''.norm.pow 2)
    have ca' : Continuous a' := cD 2 2 k
    have c2 : Continuous fun z => 2 * ‖a' z‖ ^ 2 := continuous_const.mul (ca'.norm.pow 2)
    have c3 : Continuous fun z => K * ‖U 2 k z‖ ^ 2 := continuous_const.mul ((cU 2 k).norm.pow 2)
    have c4 : Continuous fun z => K * ‖f k z‖ ^ 2 := continuous_const.mul ((cf k).norm.pow 2)
    have c5 : Continuous fun z => ‖E 2 k z‖ ^ 2 := (cE 2 k).norm.pow 2
    have c12 := c1.fun_add c2
    have c123 := c12.fun_add c3
    have c45 := c4.fun_add c5
    have i := fun {g : ℝ → ℝ} (hg : Continuous g) => hg.intervalIntegrable (μ := volume) 0 1
    have grad := integral_mono_on zero_le_one (i (c123.fun_add c45)) (i (cG k)) low
    rw [intervalIntegral.integral_add (i c123) (i c45),
      intervalIntegral.integral_add (i c12) (i c3), intervalIntegral.integral_add (i c1) (i c2),
      intervalIntegral.integral_add (i c4) (i c5), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at grad
    set A := ∫ z in (0 : ℝ)..1, ‖U 2 k z‖ ^ 2 with hA
    set B := ∫ z in (0 : ℝ)..1, ‖f k z‖ ^ 2 with hB
    have low' : α * A + β * B ≤ ∫ z in (0 : ℝ)..1, G k z := by
      have h1 := mul_le_mul_of_nonneg_left w.2 (inv_nonneg.2 K0.le)
      have e : α * A = K⁻¹ * (π ^ 4 * A) + 2 * (π ^ 2 * A) + K * A := by
        rw [hα]
        field_simp
        ring
      rw [e, hβ]
      linear_combination h1 + 2 * w.1 + wf + grad
    -- Rayleigh's number
    have crit : 27 * π ^ 4 / 4 ≤ α * β := by
      have hs : √K ^ 2 = K := sq_sqrt K0.le
      have h := (PhysicsMath.StatisticalMechanics.SelfOrganization.critical_rayleigh
        (k := √K) (sqrt_pos.2 K0).ne').1
      rw [hs] at h
      refine h.trans_eq ?_
      rw [hα, hβ]
      ring
    have hα0 : 0 < α := div_pos (pow_pos (by positivity) 2) K0
    have one : 1 ≤ c ^ 2 * (α * β) := by
      have := mul_le_mul_of_nonneg_left crit (sq_nonneg c)
      rwa [hc2] at this
    have c6 : Continuous fun z => 2 * (conj (U 2 k z) * f k z).re :=
      continuous_const.mul (continuous_re.comp ((continuous_conj.comp (cU 2 k)).mul (cf k)))
    have c7 : Continuous fun z => α * ‖U 2 k z‖ ^ 2 := continuous_const.mul ((cU 2 k).norm.pow 2)
    have c8 : Continuous fun z => β * ‖f k z‖ ^ 2 := continuous_const.mul ((cf k).norm.pow 2)
    have c9 : Continuous fun z => c * (α * ‖U 2 k z‖ ^ 2 + β * ‖f k z‖ ^ 2) :=
      continuous_const.mul (c7.add c8)
    refine (integral_mono_on zero_le_one (i c6) (i c9)
      fun z _ => two_mul_re_le hα0 hc0 one).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i c7) (i c8),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left low' hc0.le
  -- summation over the wave numbers
  set N := (L₁ * L₂)⁻¹ with hN
  have N0 : 0 < N := inv_pos.2 (mul_pos hL₁ hL₂)
  have cu2 := (huj 2).continuous
  set Qt : ℝ → ℝ := fun z => 2 * (N * planeIntegral L₁ L₂ (fun x => u x 2 * φ x) t z) with hQt
  set B : ℝ → ℝ := fun z => N * planeIntegral L₁ L₂ (fun x => u x 2 ^ 2) t z
    + N * planeIntegral L₁ L₂ (fun x => φ x ^ 2) t z with hB
  set Pt : ℝ → ℝ := fun z =>
    (∑ i : Fin 3, ∑ j : Fin 3,
      N * planeIntegral L₁ L₂ (fun x => partialDeriv j.succ (fun y => u y i) x ^ 2) t z)
    + ∑ j : Fin 3, N * planeIntegral L₁ L₂ (fun x => partialDeriv j.succ φ x ^ 2) t z with hPt
  have cu : ∀ (i j : Fin 3), Continuous fun x => partialDeriv j.succ (fun y => u y i) x ^ 2 :=
    fun i j => (hd _ _).continuous.pow 2
  have cp : ∀ j : Fin 3, Continuous fun x => partialDeriv j.succ φ x ^ 2 :=
    fun j => (hdφ _).continuous.pow 2
  have cPt : Continuous Pt :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_planeIntegral_height (cu i j) t)).add
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_planeIntegral_height (cp j) t))
  have cB : Continuous B :=
    (continuous_const.mul (continuous_planeIntegral_height (cu2.pow 2) t)).add
      (continuous_const.mul (continuous_planeIntegral_height (hφ.continuous.pow 2) t))
  have key := integral_le_of_forall_modes (a := 0) (b := 1) (c := c) zero_le_one hc0.le
    (Q := fun k z => 2 * (conj (U 2 k z) * f k z).re) (P := G) (Qt := Qt) (Pt := Pt) (B := B)
    (fun k => continuous_const.mul
      (continuous_re.comp ((continuous_conj.comp (cU 2 k)).mul (cf k))))
    cG cPt cB mode
    (fun z => (hasSum_re_layerCoeff hL₁ hL₂ cu2 hφ.continuous t z).mul_left 2)
    (fun s z => by
      have pt : ∀ k, |2 * (conj (U 2 k z) * f k z).re| ≤ ‖U 2 k z‖ ^ 2 + ‖f k z‖ ^ 2 := by
        intro k
        have h1 : |(conj (U 2 k z) * f k z).re| ≤ ‖U 2 k z‖ * ‖f k z‖ := by
          refine (abs_re_le_norm _).trans_eq ?_
          rw [norm_mul, RCLike.norm_conj]
        rw [abs_mul, abs_two]
        nlinarith [sq_nonneg (‖U 2 k z‖ - ‖f k z‖)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => pt k).trans ?_)
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_norm_sq_layerCoeff_le hL₁ hL₂ cu2 t z s)
        (sum_norm_sq_layerCoeff_le hL₁ hL₂ hφ.continuous t z s))
    (fun s z => by
      simp only [hG, hPt]
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ =>
          sum_norm_sq_layerCoeff_le hL₁ hL₂ (hd _ _).continuous t z s
      · rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ =>
          sum_norm_sq_layerCoeff_le hL₁ hL₂ (hdφ _).continuous t z s)
  have eQ : (∫ z in (0 : ℝ)..1, Qt z)
      = N * (2 * layerIntegral L₁ L₂ 1 (fun x => u x 2 * φ x) t) := by
    simp only [hQt, layerIntegral, intervalIntegral.integral_const_mul]
    ring
  have eP : (∫ z in (0 : ℝ)..1, Pt z) = N * (layerIntegral L₁ L₂ 1 (gradSq u) t
      + layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2) t) := by
    have e : ∀ z, Pt z = N * (planeIntegral L₁ L₂ (gradSq u) t z
        + planeIntegral L₁ L₂ (fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2) t z) := by
      intro z
      have h1 : planeIntegral L₁ L₂ (gradSq u) t z = ∑ i : Fin 3, ∑ j : Fin 3,
          planeIntegral L₁ L₂ (fun x => partialDeriv j.succ (fun y => u y i) x ^ 2) t z := by
        unfold gradSq
        rw [planeIntegral_sum _ fun i _ => continuous_finsetSum _ fun j _ => cu i j]
        exact Finset.sum_congr rfl fun i _ => planeIntegral_sum _ fun j _ => cu i j
      rw [h1, planeIntegral_sum _ fun j _ => cp j]
      simp only [hPt, mul_add, Finset.mul_sum]
    have cg : Continuous (gradSq u) := continuous_gradSq (hu.of_le one_le_two)
    have cs : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2 :=
      continuous_finsetSum _ fun j _ => cp j
    rw [integral_congr (g := fun z => N * (planeIntegral L₁ L₂ (gradSq u) t z
        + planeIntegral L₁ L₂ (fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2) t z))
      fun z _ => e z, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_planeIntegral cg _ _ _)
        (intervalIntegrable_planeIntegral cs _ _ _)]
    rfl
  rw [eQ, eP, mul_left_comm c] at key
  exact le_of_mul_le_mul_left key N0

end PhysicsMath.FluidDynamics.Convection
