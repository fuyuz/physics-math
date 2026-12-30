module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Integration by parts for independent standard Gaussian variables

For finitely many independent standard Gaussian variables `g k`, and a function `F` whose
partial derivative in `g k` exists, with `F` and the derivative of at most exponential growth,
`E[g_k F(g)] = E[∂_k F(g)]`. Pure analysis; no physical assumption is used.

## Main definitions
- `stdGaussianPi κ`: the law of independent standard Gaussian variables indexed by `κ`
- `HasExponentialGrowth F`: `|F g| ≤ C exp (c ∑ |g k|)`

## Main results
- `HasExponentialGrowth.integrable`: such a function is integrable
- `integral_eval_mul_stdGaussianPi`: integration by parts
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace PhysicsMath.Mathematics

/-- The law of independent standard Gaussian variables indexed by `κ`. -/
noncomputable abbrev stdGaussianPi (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

variable {κ : Type*} [Fintype κ] {F G : (κ → ℝ) → ℝ}

/-- At most exponential growth: `|F g| ≤ C exp (c ∑ |g k|)`. -/
def HasExponentialGrowth (F : (κ → ℝ) → ℝ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g, |F g| ≤ C * exp (c * ∑ k, |g k|)

theorem HasExponentialGrowth.const (a : ℝ) : HasExponentialGrowth (fun _ : κ → ℝ => a) :=
  ⟨|a|, 0, abs_nonneg a, le_rfl, fun g => by simp⟩

/-- A function with `|F g| ≤ a + b ∑ |g k|` has at most exponential growth. -/
theorem HasExponentialGrowth.of_le_add_mul_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ g, |F g| ≤ a + b * ∑ k, |g k|) : HasExponentialGrowth F := by
  refine ⟨a + b, 1, add_nonneg ha hb, zero_le_one, fun g => (h g).trans ?_⟩
  have hs : 0 ≤ ∑ k, |g k| := sum_nonneg fun k _ => abs_nonneg _
  rw [one_mul, add_mul]
  have h1 : 1 ≤ exp (∑ k, |g k|) := one_le_exp hs
  have h2 : ∑ k, |g k| ≤ exp (∑ k, |g k|) := by
    linarith [add_one_le_exp (∑ k, |g k|)]
  exact add_le_add (le_mul_of_one_le_right ha h1) (mul_le_mul_of_nonneg_left h2 hb)

theorem HasExponentialGrowth.of_abs_le (h : ∀ g, |F g| ≤ |G g|) (hG : HasExponentialGrowth G) :
    HasExponentialGrowth F := by
  obtain ⟨C, c, hC, hc, hb⟩ := hG
  exact ⟨C, c, hC, hc, fun g => (h g).trans (hb g)⟩

theorem HasExponentialGrowth.add (hF : HasExponentialGrowth F) (hG : HasExponentialGrowth G) :
    HasExponentialGrowth (fun g => F g + G g) := by
  obtain ⟨C, c, hC, hc, h⟩ := hF
  obtain ⟨D, d, hD, hd, h'⟩ := hG
  refine ⟨C + D, c + d, add_nonneg hC hD, add_nonneg hc hd, fun g => ?_⟩
  have hs : 0 ≤ ∑ k, |g k| := sum_nonneg fun k _ => abs_nonneg _
  refine (abs_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add
    ((h g).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) hs)) hC))
    ((h' g).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) hs)) hD))

theorem HasExponentialGrowth.mul (hF : HasExponentialGrowth F) (hG : HasExponentialGrowth G) :
    HasExponentialGrowth (fun g => F g * G g) := by
  obtain ⟨C, c, hC, hc, h⟩ := hF
  obtain ⟨D, d, hD, hd, h'⟩ := hG
  refine ⟨C * D, c + d, mul_nonneg hC hD, add_nonneg hc hd, fun g => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (h g) (h' g) (abs_nonneg _)
    (mul_nonneg hC (exp_pos _).le)).trans_eq ?_
  rw [add_mul c, exp_add]
  ring

theorem HasExponentialGrowth.sum {ι : Type*} (s : Finset ι) {F : ι → (κ → ℝ) → ℝ}
    (h : ∀ i ∈ s, HasExponentialGrowth (F i)) : HasExponentialGrowth (fun g => ∑ i ∈ s, F i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasExponentialGrowth.const (κ := κ) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem HasExponentialGrowth.eval (k : κ) : HasExponentialGrowth (fun g : κ → ℝ => g k) :=
  .of_le_add_mul_sum le_rfl zero_le_one fun g => by
    rw [zero_add, one_mul]
    exact single_le_sum (f := fun k => |g k|) (fun _ _ => abs_nonneg _) (mem_univ k)

private theorem integrable_exp_mul_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ => exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add
    (integrable_exp_mul_gaussianReal (-c))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (exp_pos _).le
  · rw [mul_neg, neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem integrable_exp_mul_sum_abs (c : ℝ) :
    Integrable (fun g : κ → ℝ => exp (c * ∑ k, |g k|)) (stdGaussianPi κ) := by
  simp only [mul_sum, exp_sum]
  exact Integrable.fintype_prod (f := fun _ x => exp (c * |x|))
    fun _ => integrable_exp_mul_abs_gaussianReal c

theorem HasExponentialGrowth.integrable (h : HasExponentialGrowth F)
    (hF : AEStronglyMeasurable F (stdGaussianPi κ)) : Integrable F (stdGaussianPi κ) := by
  obtain ⟨C, c, _, _, h⟩ := h
  exact ((integrable_exp_mul_sum_abs c).const_mul C).mono' hF (.of_forall h)

/-- Changing one coordinate to an independent standard Gaussian variable does not change the law.
-/
theorem measurePreserving_update_stdGaussianPi [DecidableEq κ] (k : κ) :
    MeasurePreserving (fun p : (κ → ℝ) × ℝ => Function.update p.1 k p.2)
      ((stdGaussianPi κ).prod (gaussianReal 0 1)) (stdGaussianPi κ) := by
  have hm : Measurable (fun p : (κ → ℝ) × ℝ => Function.update p.1 k p.2) :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have : (fun p : (κ → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (Function.update s k Set.univ)) ×ˢ s k := by
    ext ⟨g, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun i => ?_, by simpa using h k⟩, fun ⟨h, hx⟩ i => ?_⟩
    · rcases eq_or_ne i k with rfl | hi
      · simp
      · simpa [Function.update_of_ne hi] using h i
    · rcases eq_or_ne i k with rfl | hi
      · simpa using hx
      · simpa [Function.update_of_ne hi] using h i
  have hu : (fun i => gaussianReal 0 1 (Function.update s k Set.univ i))
      = Function.update (fun i => gaussianReal 0 1 (s i)) k 1 := by
    funext i
    rcases eq_or_ne i k with rfl | hi
    · simp
    · simp [Function.update_of_ne hi]
  rw [this, Measure.prod_prod, Measure.pi_pi, hu, prod_update_of_mem (mem_univ k), one_mul,
    mul_comm, ← prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ k)
      (fun i => gaussianReal 0 1 (s i))]

/-- The integral is the same after first redrawing one coordinate. -/
theorem integral_stdGaussianPi_eq_integral_update [DecidableEq κ] (k : κ)
    (hF : Integrable F (stdGaussianPi κ)) :
    ∫ g, F g ∂stdGaussianPi κ
      = ∫ g, ∫ x, F (Function.update g k x) ∂gaussianReal 0 1 ∂stdGaussianPi κ := by
  have h := measurePreserving_update_stdGaussianPi (κ := κ) k
  have hi : Integrable (fun p : (κ → ℝ) × ℝ => F (Function.update p.1 k p.2))
      ((stdGaussianPi κ).prod (gaussianReal 0 1)) := h.integrable_comp_of_integrable hF
  rw [integral_integral (f := fun g x => F (Function.update g k x)) hi,
    ← integral_map (f := F) h.measurable.aemeasurable (h.map_eq.symm ▸ hF.1), h.map_eq]

/-- The integral of a bounded function is the same after first redrawing two coordinates. -/
theorem integral_stdGaussianPi_eq_integral_update₂ [DecidableEq κ] {k l : κ} (hkl : k ≠ l)
    (hF : Measurable F) {C : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) :
    ∫ g, F g ∂stdGaussianPi κ
      = ∫ g, ∫ a, ∫ b, F (Function.update (Function.update g k a) l b)
          ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂stdGaussianPi κ := by
  have hFi : Integrable F (stdGaussianPi κ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hC)
  have hGi : Integrable (fun g => ∫ a, F (Function.update g k a) ∂gaussianReal 0 1)
      (stdGaussianPi κ) :=
    ((measurePreserving_update_stdGaussianPi k).integrable_comp_of_integrable
      hFi).integral_prod_left
  rw [integral_stdGaussianPi_eq_integral_update k hFi,
    integral_stdGaussianPi_eq_integral_update l hGi]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hpair : Integrable (fun q : ℝ × ℝ =>
      F (Function.update (Function.update g l q.1) k q.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (hF.comp ?_).aestronglyMeasurable C (.of_forall fun q => hC _)
    exact measurable_update'.comp
      ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  simp only
  rw [integral_integral_swap
    (f := fun b a => F (Function.update (Function.update g l b) k a)) hpair]
  refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => ?_))
  exact congrArg F (Function.update_comm hkl.symm _ _ _)

private theorem hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv ?_
    push_cast
    ring
  refine (h.exp.const_mul (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹).congr_deriv ?_
  ring

/-- Integration by parts for one standard Gaussian variable. -/
theorem integral_mul_gaussianReal_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : Integrable f (gaussianReal 0 1))
    (h1 : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (h' : Integrable f' (gaussianReal 0 1)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have key : ∀ {u : ℝ → ℝ}, Integrable u (gaussianReal 0 1) →
      Integrable (fun x => gaussianPDFReal 0 1 x * u x) := by
    intro u hu
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (.of_forall fun _ => gaussianPDF_lt_top)] at hu
    simpa only [toReal_gaussianPDF, mul_comm] using hu
  simp only [integral_gaussianReal_eq_integral_smul (one_ne_zero), smul_eq_mul]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hf x) (fun x _ => hasDerivAt_gaussianPDFReal_std x)
    ((key h1).neg.congr (.of_forall fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    ((key h').congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    ((key h0).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x)
      = -∫ x, f x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have e2 : ∫ x, gaussianPDFReal 0 1 x * f' x = ∫ x, f' x * gaussianPDFReal 0 1 x :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, e2, h, neg_neg]

/-- **Integration by parts**: `E[g_k F(g)] = E[∂_k F(g)]`, where `F' g` is the derivative of `F`
at `g` with respect to the coordinate `k`, and `F`, `F'` have at most exponential growth. -/
theorem integral_eval_mul_stdGaussianPi [DecidableEq κ] (k : κ) {F F' : (κ → ℝ) → ℝ}
    (hF : Measurable F) (hF' : Measurable F')
    (hgF : HasExponentialGrowth F) (hgF' : HasExponentialGrowth F')
    (hd : ∀ g, HasDerivAt (fun x => F (Function.update g k x)) (F' g) (g k)) :
    ∫ g, g k * F g ∂stdGaussianPi κ = ∫ g, F' g ∂stdGaussianPi κ := by
  have h1 : Integrable (fun g => g k * F g) (stdGaussianPi κ) :=
    ((HasExponentialGrowth.eval k).mul hgF).integrable
      ((measurable_pi_apply k).mul hF).aestronglyMeasurable
  have h2 : Integrable F' (stdGaussianPi κ) := hgF'.integrable hF'.aestronglyMeasurable
  have h0 : Integrable F (stdGaussianPi κ) := hgF.integrable hF.aestronglyMeasurable
  have hmp := measurePreserving_update_stdGaussianPi (κ := κ) k
  have ha1 : ∀ᵐ g ∂stdGaussianPi κ,
      Integrable (fun x => Function.update g k x k * F (Function.update g k x))
        (gaussianReal 0 1) := (hmp.integrable_comp_of_integrable h1).prod_right_ae
  have ha2 : ∀ᵐ g ∂stdGaussianPi κ,
      Integrable (fun x => F' (Function.update g k x)) (gaussianReal 0 1) :=
    (hmp.integrable_comp_of_integrable h2).prod_right_ae
  have ha0 : ∀ᵐ g ∂stdGaussianPi κ,
      Integrable (fun x => F (Function.update g k x)) (gaussianReal 0 1) :=
    (hmp.integrable_comp_of_integrable h0).prod_right_ae
  rw [integral_stdGaussianPi_eq_integral_update k h1,
    integral_stdGaussianPi_eq_integral_update k h2]
  refine integral_congr_ae ?_
  filter_upwards [ha0, ha1, ha2] with g g0 g1 g2
  simp only [Function.update_self] at g1 ⊢
  refine integral_mul_gaussianReal_of_hasDerivAt (fun x => ?_) g0 g1 g2
  have := hd (Function.update g k x)
  simpa only [Function.update_idem, Function.update_self] using this

end PhysicsMath.Mathematics
