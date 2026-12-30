module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The curve of growth of a spectral line

Light of constant intensity passes through `N` absorbers per area with the cross section `σ(x)` at
the frequency `x`. The transmitted fraction is `e^{-Nσ(x)}`, and the **equivalent width** of the
line is `W(N) = ∫ (1 - e^{-Nσ}) dx`: the width of a black gap that takes away as much light.

`W` increases and is concave, `W ≤ N ∫σ`, and `W/N → ∫σ` for weak lines. For a line with the
Lorentzian shape `σ = s/(1 + x²)`, `W/√N → 2√(πs)`: strong lines grow only like `√N`, because
their centre is black and only the wings can still absorb more.

## Physical assumptions
- Pure absorption by `N` absorbers (no emission, no scattering back into the ray), and the cross
  section, are inputs that describe the system.

## Main definitions
- `equivalentWidth σ N`

## Main results
- `monotoneOn_equivalentWidth`, `concaveOn_equivalentWidth`, `equivalentWidth_le`
- `tendsto_equivalentWidth_div`: the linear part
- `tendsto_equivalentWidth_lorentzian`: the square root part

## References
- A. Schuster, *Radiation Through a Foggy Atmosphere*, Astrophys. J. 21, 1 (1905)
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The **equivalent width** `W(N) = ∫ (1 - e^{-Nσ(x)}) dx`. -/
noncomputable def equivalentWidth (σ : ℝ → ℝ) (N : ℝ) : ℝ := ∫ x, (1 - exp (-(N * σ x)))

variable {σ : ℝ → ℝ} {N s : ℝ}

private theorem absorbed_nonneg (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - exp (-(N * x)) :=
  sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hN hx)))

private theorem absorbed_le (y : ℝ) : 1 - exp (-y) ≤ y := by
  linarith [add_one_le_exp (-y)]

theorem integrable_absorbed (h0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hN : 0 ≤ N) :
    Integrable (fun x => 1 - exp (-(N * σ x))) := by
  refine (hσ.const_mul N).mono' (aestronglyMeasurable_const.sub
    (continuous_exp.comp_aestronglyMeasurable (hσ.aestronglyMeasurable.const_mul N).neg))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (absorbed_nonneg hN (h0 x))]
  exact absorbed_le _

theorem monotoneOn_equivalentWidth (h0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) :
    MonotoneOn (equivalentWidth σ) (Ici 0) := fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab =>
  integral_mono (integrable_absorbed h0 hσ ha) (integrable_absorbed h0 hσ hb) fun x =>
    sub_le_sub_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab (h0 x)))) _

/-- The curve of growth is concave: every new absorber takes away less light than the one
before. -/
theorem concaveOn_equivalentWidth (h0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) :
    ConcaveOn ℝ (Ici 0) (equivalentWidth σ) := by
  refine ⟨convex_Ici 0, fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) u v hu hv huv => ?_⟩
  have hc : 0 ≤ u • a + v • b := add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
  have ia := integrable_absorbed h0 hσ ha
  have ib := integrable_absorbed h0 hσ hb
  simp only [equivalentWidth, smul_eq_mul] at *
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ia.const_mul u) (ib.const_mul v)]
  refine integral_mono ((ia.const_mul u).add (ib.const_mul v)) (integrable_absorbed h0 hσ hc)
    fun x => ?_
  have h := convexOn_exp.2 (mem_univ (-(a * σ x))) (mem_univ (-(b * σ x))) hu hv huv
  simp only [smul_eq_mul] at h
  have e : u * -(a * σ x) + v * -(b * σ x) = -((u * a + v * b) * σ x) := by ring
  rw [e] at h
  linear_combination h + huv

/-- `W ≤ N ∫σ`. -/
theorem equivalentWidth_le (h0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hN : 0 ≤ N) :
    equivalentWidth σ N ≤ N * ∫ x, σ x := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_absorbed h0 hσ hN) (hσ.const_mul N) fun x => absorbed_le _

/-- **Weak lines grow linearly**: `W/N → ∫σ` for `N → 0`. -/
theorem tendsto_equivalentWidth_div (h0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) :
    Tendsto (fun N => equivalentWidth σ N / N) (𝓝[>] 0) (𝓝 (∫ x, σ x)) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun N x => (1 - exp (-(N * σ x))) / N) (f := σ) σ
    (eventually_mem_nhdsWithin.mono fun N (hN : 0 < N) =>
      ((integrable_absorbed h0 hσ hN.le).div_const N).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun N (hN : 0 < N) => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (div_nonneg (absorbed_nonneg hN.le (h0 x)) hN.le), div_le_iff₀' hN]
      exact absorbed_le _)
    hσ (ae_of_all _ fun x => by
      have hd : HasDerivAt (fun N => 1 - exp (-(N * σ x))) (σ x) 0 := by
        refine (((hasDerivAt_id (0 : ℝ)).mul_const (σ x)).neg.exp.const_sub 1).congr_deriv ?_
        simp
      refine (hd.tendsto_slope_zero_right).congr' (Eventually.of_forall fun N => ?_)
      dsimp only
      rw [zero_add, zero_mul, neg_zero, exp_zero, sub_self, sub_zero, smul_eq_mul, div_eq_inv_mul])
  refine key.congr fun N => ?_
  rw [equivalentWidth, integral_div]

/-! ### The Lorentzian line -/

private theorem tendsto_one_sub_exp_neg_sq_div :
    Tendsto (fun u : ℝ => (1 - exp (-u ^ 2)) / u) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun u : ℝ => 1 - exp (-u ^ 2)) 0 0 := by
    refine ((hasDerivAt_pow 2 (0 : ℝ)).neg.exp.const_sub 1).congr_deriv ?_
    simp
  refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [zero_add, zero_pow two_ne_zero, neg_zero, exp_zero, sub_self, sub_zero, smul_eq_mul,
    div_eq_inv_mul]

private theorem absorbed_sq_le (u : ℝ) : (1 - exp (-u ^ 2)) / u ^ 2 ≤ 1 :=
  div_le_one_of_le₀ (absorbed_le _) (sq_nonneg _)

/-- `∫₀^∞ (1 - e^{-u²})/u² du = √π`. -/
private theorem integral_absorbed_div_sq :
    IntegrableOn (fun u : ℝ => (1 - exp (-u ^ 2)) / u ^ 2) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (1 - exp (-u ^ 2)) / u ^ 2 = √π := by
  have hn : ∀ u : ℝ, 0 ≤ (1 - exp (-u ^ 2)) / u ^ 2 := fun u =>
    div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))) (sq_nonneg _)
  have hm : AEStronglyMeasurable (fun u : ℝ => (1 - exp (-u ^ 2)) / u ^ 2) volume :=
    (by fun_prop : Measurable fun u : ℝ => (1 - exp (-u ^ 2)) / u ^ 2).aestronglyMeasurable
  have hi : IntegrableOn (fun u : ℝ => (1 - exp (-u ^ 2)) / u ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hm.restrict
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (hn u)]
      exact absorbed_sq_le u
    · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).mono'
        hm.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 1 < u) => ?_)
      rw [Real.norm_of_nonneg (hn u), rpow_neg (by linarith), rpow_two, ← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) (sq_nonneg _)
  refine ⟨hi, ?_⟩
  have hg : IntegrableOn (fun u : ℝ => 2 * exp (-u ^ 2)) (Ioi 0) := by
    refine ((integrable_exp_neg_mul_sq one_pos).const_mul 2).integrableOn.congr_fun
      (fun u _ => ?_) measurableSet_Ioi
    simp
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (a' := 0) (b' := 0)
    (u := fun u => 1 - exp (-u ^ 2)) (v := fun u => -u⁻¹)
    (u' := fun u => 2 * u * exp (-u ^ 2)) (v' := fun u => (u ^ 2)⁻¹)
    (fun u _ => by
      refine ((hasDerivAt_pow 2 u).neg.exp.const_sub 1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.neg_apply]
      ring)
    (fun u (hu : 0 < u) => (hasDerivAt_inv hu.ne').neg.congr_deriv (by rw [neg_neg]))
    (hi.congr_fun (fun u _ => by simp only [Pi.mul_apply, div_eq_mul_inv]) measurableSet_Ioi)
    (hg.neg.congr_fun (fun u (hu : 0 < u) => by
      simp only [Pi.mul_apply, Pi.neg_apply]
      have := hu.ne'
      field_simp) measurableSet_Ioi)
    (by
      have h0 := tendsto_one_sub_exp_neg_sq_div.neg
      rw [neg_zero] at h0
      refine h0.congr fun u => ?_
      simp only [Pi.mul_apply, div_eq_mul_inv, mul_neg])
    (by
      have h1 : Tendsto (fun u : ℝ => 1 - exp (-u ^ 2)) atTop (𝓝 (1 - 0)) :=
        (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop two_ne_zero))).const_sub 1
      have h2 := h1.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
      rw [neg_zero, mul_zero] at h2
      exact h2)
  have e : ∫ u in Ioi (0 : ℝ), 2 * u * exp (-u ^ 2) * -u⁻¹
      = -∫ u in Ioi (0 : ℝ), 2 * exp (-u ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have := hu.ne'
    field_simp
  have eg : ∫ u in Ioi (0 : ℝ), 2 * exp (-u ^ 2) = √π := by
    have h1 := integral_gaussian_Ioi 1
    simp only [neg_mul, one_mul, div_one] at h1
    rw [integral_const_mul, h1]
    ring
  simp only [div_eq_mul_inv] at h ⊢
  rw [h, e, eg]
  ring

/-- `∫ (1 - e^{-1/y²}) dy = 2√π`. -/
private theorem integral_absorbed_wings :
    Integrable (fun y : ℝ => 1 - exp (-(y ^ 2)⁻¹)) ∧
      ∫ y : ℝ, (1 - exp (-(y ^ 2)⁻¹)) = 2 * √π := by
  set f : ℝ → ℝ := fun y => 1 - exp (-(y ^ 2)⁻¹) with hf
  set g : ℝ → ℝ := fun u => (1 - exp (-u ^ 2)) / u ^ 2 with hg
  have e : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)) = f x := by
    intro x (hx : 0 < x)
    have h1 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, rpow_neg hx.le, rpow_two]
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, h1, rpow_neg_one, hf, hg]
    dsimp only
    rw [inv_pow]
    have := hx.ne'
    field_simp
  have hiI : IntegrableOn f (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).2
      integral_absorbed_div_sq.1
    exact h.congr_fun e measurableSet_Ioi
  have hval : ∫ y in Ioi (0 : ℝ), f y = √π := by
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_comp_rpow_Ioi g (by norm_num),
      integral_absorbed_div_sq.2]
  have heven : ∀ y, f |y| = f y := fun y => by
    simp only [hf, sq_abs]
  have hint : Integrable f := by
    have hneg : IntegrableOn f (Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)
      have h' := h.2 hiI
      have e1 : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
        ext x
        simp
      have e2 : f ∘ Neg.neg = f := by
        funext y
        simp only [Function.comp_apply, hf, neg_sq]
      rwa [e1, e2] at h'
    have := hneg.union hiI
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hint, ?_⟩
  have h := integral_comp_abs (f := f)
  simp only [heven] at h
  rw [h, hval]

/-- **Strong lines grow like the square root**: for the Lorentzian shape `σ = s/(1 + x²)`,
`W/√N → 2√(πs)`. -/
theorem tendsto_equivalentWidth_lorentzian (hs : 0 < s) :
    Tendsto (fun N => equivalentWidth (fun x => s / (1 + x ^ 2)) N / √N) atTop
      (𝓝 (2 * √(π * s))) := by
  set f : ℝ → ℝ := fun y => 1 - exp (-(y ^ 2)⁻¹) with hf
  have key : Tendsto (fun N : ℝ => ∫ y, (1 - exp (-(N * (s / (1 + (√(N * s) * y) ^ 2))))))
      atTop (𝓝 (∫ y, f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun N => (by fun_prop : Measurable fun y : ℝ =>
        1 - exp (-(N * (s / (1 + (√(N * s) * y) ^ 2))))).aestronglyMeasurable)
      ((eventually_gt_atTop 0).mono fun N hN => ?_) integral_absorbed_wings.1 ?_
    · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
      have hNs : 0 < N * s := mul_pos hN hs
      have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hy).symm
      rw [Real.norm_of_nonneg (absorbed_nonneg hN.le
        (div_nonneg hs.le (add_nonneg zero_le_one (sq_nonneg _))))]
      refine sub_le_sub_left (exp_le_exp.2 (neg_le_neg ?_)) _
      rw [mul_pow, sq_sqrt hNs.le, mul_div_assoc', inv_eq_one_div,
        div_le_div_iff₀ (by positivity) hy2]
      linarith
    · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
      have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hy).symm
      have h1 : Tendsto (fun N : ℝ => (N⁻¹ * s⁻¹ + y ^ 2)⁻¹) atTop (𝓝 (0 * s⁻¹ + y ^ 2)⁻¹) :=
        ((tendsto_inv_atTop_zero.mul_const s⁻¹).add_const (y ^ 2)).inv₀ (by
          rw [zero_mul, zero_add]
          exact hy2.ne')
      rw [zero_mul, zero_add] at h1
      have h2 := (continuous_exp.tendsto _).comp h1.neg |>.const_sub 1
      refine h2.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
      have e : (N⁻¹ * s⁻¹ + y ^ 2)⁻¹ = N * (s / (1 + (√(N * s) * y) ^ 2)) := by
        rw [mul_pow, sq_sqrt (mul_pos hN hs).le]
        have := hN.ne'
        have := hs.ne'
        have : 0 < 1 + N * s * y ^ 2 := by positivity
        field_simp
      simp only [Function.comp_apply, e]
  have hlim : (∫ y, f y) * √s = 2 * √(π * s) := by
    rw [integral_absorbed_wings.2, sqrt_mul pi_pos.le]
    ring
  rw [← hlim]
  refine (key.mul_const (√s)).congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
  have hNs : 0 < √(N * s) := sqrt_pos.2 (mul_pos hN hs)
  have h := Measure.integral_comp_mul_left
    (fun x => 1 - exp (-(N * (s / (1 + x ^ 2))))) (√(N * s))
  rw [abs_of_pos (inv_pos.2 hNs), smul_eq_mul] at h
  dsimp only
  rw [h, equivalentWidth, sqrt_mul hN.le]
  have h1 := (sqrt_pos.2 hN).ne'
  have h2 := (sqrt_pos.2 hs).ne'
  field_simp

end PhysicsMath.Astrophysics.RadiativeTransfer
