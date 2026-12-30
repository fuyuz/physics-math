module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.Horizons.LightCone
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# The particle horizon

The conformal time since the beginning, `∫_{t_i}^t dx⁰/a`, bounds the comoving distance that a
signal can have travelled. It is finite for `a = (x⁰)^n` with `n < 1` and infinite for `n ≥ 1` and
for exponential expansion since `x⁰ → -∞`. For a flat universe with one fluid `p = w ε` whose scale
factor starts at zero it is finite exactly if `w > -1/3`. If it is finite, comoving observers who
are farther apart than twice this distance have no common event in their past: with dust or
radiation this is the horizon problem.

## Physical assumptions
- Signals move on causal curves.
- Einstein's equation, through `FriedmannEquations`, for the statement about one fluid.

## Inputs
The symmetric form of the metric and the matter; for one fluid, `p = w ε`.

## Main definitions
- `particleHorizon`

## Main results
- `integrableOn_inv_powerScaleFactor_iff`, `particleHorizon_powerScaleFactor`
- `not_integrableOn_inv_exponentialScaleFactor`
- `integrableOn_inv_scaleFactor_iff`: finite iff `w > -1/3`
- `norm_sub_le_two_mul_particleHorizon`

## References
- A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*,
  Phys. Rev. D 23, 347 (1981)
- R. M. Wald, *General Relativity*, §5.3
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k κ w n t ti : ℝ} {ε : ℝ → ℝ} {s : Set ℝ}

/-- The **particle horizon** at the time `t` as a comoving distance: the conformal time
`∫ dx⁰/a` since `t_i`. It has this meaning if `1/a` is integrable on `(t_i, t]`. -/
noncomputable def particleHorizon (a : ScaleFactor) (ti t : ℝ) : ℝ :=
  ∫ x in Ioc ti t, (a.toFun x)⁻¹

private theorem inv_powerScaleFactor_eqOn (n : ℝ) :
    EqOn (fun x => ((powerScaleFactor n).toFun x)⁻¹) (fun x => x ^ (-n)) (Ioi 0) :=
  fun _ hx => (rpow_neg (le_of_lt hx) n).symm

/-- **For `a = (x⁰)^n` the horizon is finite exactly if `n < 1`**. -/
theorem integrableOn_inv_powerScaleFactor_iff (ht : 0 < t) :
    IntegrableOn (fun x => ((powerScaleFactor n).toFun x)⁻¹) (Ioc 0 t) ↔ n < 1 := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,
    integrableOn_congr_fun ((inv_powerScaleFactor_eqOn n).mono Ioo_subset_Ioi_self)
      measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff ht, neg_lt_neg_iff]

/-- The particle horizon of `a = (x⁰)^n` with `n < 1` is `t^(1-n)/(1-n)`. -/
theorem particleHorizon_powerScaleFactor (hn : n < 1) (ht : 0 ≤ t) :
    particleHorizon (powerScaleFactor n) 0 t = t ^ (1 - n) / (1 - n) := by
  rw [particleHorizon, setIntegral_congr_fun measurableSet_Ioc
      ((inv_powerScaleFactor_eqOn n).mono Ioc_subset_Ioi_self),
    ← intervalIntegral.integral_of_le ht, integral_rpow (Or.inl (by linarith)),
    zero_rpow (by linarith), sub_zero, neg_add_eq_sub]

/-- **Exponential expansion since `x⁰ → -∞` has no particle horizon**: the conformal time is
infinite. -/
theorem not_integrableOn_inv_exponentialScaleFactor {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    ¬IntegrableOn (fun x => ((exponentialScaleFactor H).toFun x)⁻¹) (Iic t) := by
  intro h
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) (Iic (min t 0)) := by
    refine Integrable.mono' (h.mono_set (Iic_subset_Iic.2 (min_le_left t 0)))
      aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx => ?_))
    have hx0 : x ≤ 0 := le_trans hx (min_le_right t 0)
    rw [norm_one]
    exact (one_le_inv₀ (exp_pos _)).2 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hH hx0))
  rw [integrableOn_const_iff] at h1
  simp at h1

/-- **One fluid**: let the scale factor of a flat universe with `p = w ε`, run through all
values between `0` and `A` while the times run through the interval `s`. Then the conformal time
`∫_s dx⁰/a` is finite exactly if `w > -1/3`. -/
theorem integrableOn_inv_scaleFactor_iff {A t₀ : ℝ}
    (hF : ∀ t ∈ s, FriedmannEquations a 0 0 κ ε (fun t => w * ε t) t)
    (hs : IsOpen s) (hs' : Convex ℝ s) (hsa : s ⊆ a.times) (h₀ : t₀ ∈ s)
    (hexp : ∀ t ∈ s, 0 < deriv a.toFun t) (himage : a.toFun '' s = Ioo 0 A) :
    IntegrableOn (fun t => (a.toFun t)⁻¹) s ↔ -(1 / 3) < w := by
  have hA : 0 < A := by
    have h : a.toFun t₀ ∈ Ioo 0 A := himage ▸ mem_image_of_mem _ h₀
    exact h.1.trans h.2
  -- the first Friedmann equation gives `0 < κ ε` while the universe expands
  have hκε : 0 < κ * ε t₀ := by
    have h1 := (hF t₀ h₀).first
    rw [add_zero, sub_zero] at h1
    rw [← h1]
    have := hexp t₀ h₀
    have := a.pos t₀ (hsa h₀)
    positivity
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hκε.ne'
  set C := κ * (ε t₀ * a.toFun t₀ ^ (3 * (1 + w))) / 3 with hC
  have hC0 : 0 < C := by
    rw [hC, ← mul_assoc]
    exact div_pos (mul_pos hκε (rpow_pos_of_pos (a.pos t₀ (hsa h₀)) _)) three_pos
  -- `a' = √C a^(-(1+3w)/2)`
  have hda : ∀ t ∈ s, deriv a.toFun t = √C * a.toFun t ^ (-(1 + 3 * w) / 2) := fun t ht => by
    have ha := a.pos t (hsa ht)
    have hcons := mul_rpow_eq_of_equationOfState (ε := ε) (w := w) hs hs'.isPreconnected hsa
      (fun t ht => hasDerivAt_energyDensity_of_eventually
        (Filter.eventually_of_mem (hs.mem_nhds ht) hF) hκ (hsa ht)) ht h₀
    have h1 := (hF t ht).first
    rw [add_zero, sub_zero] at h1
    have h2 : deriv a.toFun t ^ 2 = κ * ε t * a.toFun t ^ 2 / 3 := by
      rw [← h1]
      have := ha.ne'
      field_simp
    have e : a.toFun t ^ (3 * (1 + w)) * a.toFun t ^ (-(1 + 3 * w)) = a.toFun t ^ 2 := by
      rw [← rpow_add ha, ← rpow_natCast (a.toFun t) 2]
      congr 1
      push_cast
      ring
    have h3 : deriv a.toFun t ^ 2 = C * a.toFun t ^ (-(1 + 3 * w)) := by
      rw [h2, hC, ← hcons, ← e]
      ring
    rw [← sqrt_sq (hexp t ht).le, h3, sqrt_mul hC0.le]
    congr 1
    rw [sqrt_eq_rpow, ← rpow_mul ha.le]
    congr 1
    ring
  have hmono : StrictMonoOn a.toFun s :=
    strictMonoOn_of_deriv_pos hs' (a.smooth.continuousOn.mono hsa)
      fun t ht => hexp t (interior_subset ht)
  have hcv := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := a.toFun)
    (f' := deriv a.toFun) hs.measurableSet
    (fun t ht => (a.hasDerivAt (hsa ht)).hasDerivWithinAt) hmono.injOn
    (fun u => u ^ ((3 * w - 1) / 2))
  have heq : EqOn (fun t => |deriv a.toFun t| • a.toFun t ^ ((3 * w - 1) / 2))
      (fun t => √C * (a.toFun t)⁻¹) s := fun t ht => by
    have ha := a.pos t (hsa ht)
    simp only [smul_eq_mul]
    rw [abs_of_pos (hexp t ht), hda t ht, mul_assoc, ← rpow_add ha, ← rpow_neg_one]
    congr 2
    ring
  have hsmul : IntegrableOn (fun t => √C * (a.toFun t)⁻¹) s
      ↔ IntegrableOn (fun t => (a.toFun t)⁻¹) s :=
    integrable_const_mul_iff (IsUnit.mk0 _ (sqrt_ne_zero'.2 hC0)) _
  rw [himage, integrableOn_congr_fun heq hs.measurableSet, hsmul,
    intervalIntegral.integrableOn_Ioo_rpow_iff hA] at hcv
  rw [← hcv]
  constructor <;> intro h <;> linarith

/-- **The horizon problem**: two comoving observers of a flat universe whose particle horizon is
finite cannot both have been reached at the time `t` from one event after `t_i`, unless their
comoving distance is at most twice the particle horizon. -/
theorem norm_sub_le_two_mul_particleHorizon {x y v w : ℝ → Fin 4 → ℝ} {l₁ l₂ m₁ m₂ te : ℝ}
    (hsub : Ioc ti t ⊆ a.times) (hint : IntegrableOn (fun x => (a.toFun x)⁻¹) (Ioc ti t))
    (hx : IsFutureCausalOn a 0 x v (Icc l₁ l₂)) (hy : IsFutureCausalOn a 0 y w (Icc m₁ m₂))
    (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) (hstart : x l₁ = y m₁) (hte : x l₁ 0 = te) (hi : ti < te)
    (hxt : x l₂ 0 = t) (hyt : y m₂ 0 = t) :
    ‖comovingPosition (x l₂) - comovingPosition (y m₂)‖ ≤ 2 * particleHorizon a ti t := by
  -- a causal curve towards the future does not go back in time
  have hcoord : ∀ l ∈ Icc l₁ l₂, HasDerivAt (fun l => x l 0) (v l 0) l := fun l hl =>
    hasDerivAt_pi.1 (hx l hl).2.1 0
  have het : te ≤ t := by
    rw [← hte, ← hxt]
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l₁ l₂)
      (fun l hl => (hcoord l hl).continuousAt.continuousWithinAt)
      (fun l hl => (hcoord l (interior_subset hl)).hasDerivWithinAt)
      (fun l hl => (hx l (interior_subset hl)).2.2.2) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  refine (norm_sub_le_two_mul_of_common_event hx hy hl hm hstart hte hxt hyt).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [intervalIntegral.integral_of_le het, particleHorizon]
  refine setIntegral_mono_set hint ?_ (ae_of_all _ (Ioc_subset_Ioc_left hi.le))
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (ae_of_all _ fun x hx => inv_nonneg.2 (a.pos x (hsub hx)).le)

end PhysicsMath.Relativity.Cosmology
