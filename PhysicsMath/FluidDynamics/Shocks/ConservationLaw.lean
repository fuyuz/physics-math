module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ElementaryIntegrals
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# Conservation laws in one dimension

A density `u(t, x)`, for instance of cars on a road or of particles in a narrow channel, changes
only because it flows, and the current at a point is a given function `j(u)` of the density there.
In integral form the content of every interval `[a, b]` changes by what enters at `a` and leaves at
`b`. For a continuously differentiable density this is the differential equation
`∂ₜu + ∂ₓ j(u) = 0`. The integral form makes sense for densities with jumps as well
(`RankineHugoniot.lean`).

## Physical assumptions
The balance in integral form, with a current that depends on the density alone. The current `j`
describes the system; it is not derived from the motion of the particles.

## Main definitions
- `IntegralBalance j u`: the balance over all intervals and all times from `0` on

## Main results
- `integralBalance_iff`: for `C¹` densities and currents it is equivalent to `∂ₜu + ∂ₓ j(u) = 0`
- `integralBalance_of_primitive`: a density with a primitive satisfies the balance

## Not covered
Currents that depend on derivatives of the density, sources, more than one dimension or component.

## References
- P. D. Lax, *Hyperbolic systems of conservation laws II*, Commun. Pure Appl. Math. **10**, 537
  (1957)
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.FluidDynamics.Shocks

/-- **The balance in integral form**: for `a < b` and `0 ≤ t₁ < t₂`, the content of `[a, b]`
changes between `t₁` and `t₂` by the time integral of the current `j(u)` into the interval at `a`
minus the current out of it at `b`. The density and the current have to be integrable, so that
these integrals have a meaning. -/
structure IntegralBalance (j : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Every interval has a finite content. -/
  integrable_density : ∀ t, 0 ≤ t → ∀ a b, IntervalIntegrable (u t) volume a b
  /-- In a finite time a finite amount passes every point. -/
  integrable_current : ∀ x t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ →
    IntervalIntegrable (fun t => j (u t x)) volume t₁ t₂
  /-- The content changes by what flows in at `a` and out at `b`. -/
  balance : ∀ a b t₁ t₂, a < b → 0 ≤ t₁ → t₁ < t₂ →
    (∫ x in a..b, u t₂ x) - ∫ x in a..b, u t₁ x = ∫ t in t₁..t₂, (j (u t a) - j (u t b))

/-- **For a continuously differentiable density the integral form is equivalent to the
differential equation** `∂ₜu + ∂ₓ j(u) = 0`. -/
theorem integralBalance_iff {j : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hj : ContDiff ℝ 1 j)
    (hu : ContDiff ℝ 1 ↿u) :
    IntegralBalance j u ↔
      ∀ t x, 0 ≤ t → deriv (fun s => u s x) t + deriv (fun y => j (u t y)) x = 0 := by
  have hq : ContDiff ℝ 1 fun p : ℝ × ℝ => j (u p.1 p.2) := hj.comp hu
  set ut : ℝ → ℝ → ℝ := fun t x => fstDeriv ↿u (t, x) with hut
  set qx : ℝ → ℝ → ℝ := fun t x => sndDeriv (fun p : ℝ × ℝ => j (u p.1 p.2)) (t, x) with hqx
  have hutc : Continuous ↿ut := (contDiff_fstDeriv (n := 0) hu).continuous
  have hqxc : Continuous ↿qx := (contDiff_sndDeriv (n := 0) hq).continuous
  have hdt : ∀ t x, HasDerivAt (fun s => u s x) (ut t x) t := fun t x =>
    hasDerivAt_fstDeriv (f := ↿u) (p := (t, x)) (hu.differentiable one_ne_zero _)
  have hdx : ∀ t x, HasDerivAt (fun y => j (u t y)) (qx t x) x := fun t x =>
    hasDerivAt_sndDeriv (f := fun p : ℝ × ℝ => j (u p.1 p.2)) (p := (t, x))
      (hq.differentiable one_ne_zero _)
  set g : ℝ → ℝ → ℝ := fun t x => ut t x + qx t x with hg
  have hgc : Continuous ↿g := hutc.add hqxc
  have hgt : ∀ t, Continuous (g t) := fun t => hgc.comp (Continuous.prodMk_right t)
  have hslice : ∀ t, Continuous (u t) := fun t => hu.continuous.comp (Continuous.prodMk_right t)
  -- The balance of `[a, b]` says that the integral of `∫ g dx` over the time interval vanishes.
  set G : ℝ → ℝ → ℝ → ℝ := fun a b t => ∫ x in a..b, g t x with hG
  have hGc : ∀ a b, Continuous (G a b) := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc a b
  have key : ∀ a b t₁ t₂ : ℝ, ((∫ x in a..b, u t₂ x) - ∫ x in a..b, u t₁ x)
      - (∫ t in t₁..t₂, (j (u t a) - j (u t b))) = ∫ t in t₁..t₂, G a b t := by
    intro a b t₁ t₂
    have hU : ∀ t, HasDerivAt (fun s => ∫ x in a..b, u s x) (∫ x in a..b, ut t x) t :=
      hasDerivAt_intervalIntegral_of_continuous hslice hutc hdt
    have hUc : Continuous fun t => ∫ x in a..b, ut t x :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hutc a b
    have hflux : ∀ t, j (u t a) - j (u t b) = -∫ x in a..b, qx t x := fun t => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdx t x)
        ((hqxc.comp (Continuous.prodMk_right t)).intervalIntegrable _ _), neg_sub]
    have hQc : Continuous fun t => ∫ x in a..b, qx t x :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hqxc a b
    have hGsplit : ∀ t, G a b t = (∫ x in a..b, ut t x) + ∫ x in a..b, qx t x := fun t =>
      intervalIntegral.integral_add
        ((hutc.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
        ((hqxc.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hU t)
      (hUc.intervalIntegrable _ _)]
    simp only [hflux, hGsplit, intervalIntegral.integral_neg, sub_neg_eq_add]
    rw [intervalIntegral.integral_add (hUc.intervalIntegrable _ _)
      (hQc.intervalIntegrable _ _)]
  have hpde : ∀ t x, deriv (fun s => u s x) t + deriv (fun y => j (u t y)) x = g t x :=
    fun t x => by rw [(hdt t x).deriv, (hdx t x).deriv]
  simp only [hpde]
  constructor
  · intro h t x ht
    have hG0 : ∀ a b, a < b → G a b t = 0 := fun a b hab =>
      eq_zero_of_integral_eq_zero (hGc a b) fun s hs => by
        rw [← key, h.balance a b t s hab ht hs, sub_self]
    exact eq_zero_of_integral_eq_zero (hgt t) fun b hb => hG0 x b hb
  · intro h
    refine ⟨fun t _ a b => (hslice t).intervalIntegrable a b, fun x t₁ t₂ _ _ =>
      (hq.continuous.comp (Continuous.prodMk_left x)).intervalIntegrable t₁ t₂,
      fun a b t₁ t₂ _ ht₁ ht => ?_⟩
    have hz : ∫ t in t₁..t₂, G a b t = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t htm => ?_)
      rw [uIoc_of_le ht.le] at htm
      exact intervalIntegral.integral_zero_ae
        (ae_of_all _ fun x _ => h t x (ht₁.trans htm.1.le))
    rw [← sub_eq_zero, key, hz]

/-! ### Densities with a primitive -/

/-- A density satisfies the balance if it is the derivative in `x` of a function `P` whose
derivative in `t` is minus the flow, both up to countably many points. -/
theorem integralBalance_of_primitive {j : ℝ → ℝ} {u P : ℝ → ℝ → ℝ} {C D : ℝ}
    (hj : Measurable j) (hu : Measurable ↿u) (hC : ∀ t x, ‖u t x‖ ≤ C)
    (hD : ∀ t x, ‖j (u t x)‖ ≤ D) (hPx : ∀ t, 0 ≤ t → Continuous (P t))
    (hPt : ∀ x, ContinuousOn (fun t => P t x) (Ici 0))
    (hdx : ∀ t, 0 ≤ t → ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, HasDerivAt (P t) (u t x) x)
    (hdt : ∀ x, ∃ s : Set ℝ, s.Countable ∧ ∀ t, 0 < t → t ∉ s →
      HasDerivAt (fun t => P t x) (-j (u t x)) t) :
    IntegralBalance j u := by
  have hux : ∀ t a b, IntervalIntegrable (u t) volume a b := fun t =>
    intervalIntegrable_of_bounded (hu.comp measurable_prodMk_left) (hC t)
  have hjt : ∀ x a b, IntervalIntegrable (fun t => j (u t x)) volume a b := fun x =>
    intervalIntegrable_of_bounded (hj.comp (hu.comp measurable_prodMk_right)) fun t => hD t x
  refine ⟨fun t _ => hux t, fun x t₁ t₂ _ _ => hjt x t₁ t₂, fun a b t₁ t₂ hab ht₁ ht => ?_⟩
  have space : ∀ t, 0 ≤ t → ∫ x in a..b, u t x = P t b - P t a := by
    intro t ht
    obtain ⟨s, hs, h⟩ := hdx t ht
    exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (P t) (u t) hab.le hs
      (hPx t ht).continuousOn (fun x hx => h x hx.2) (hux t a b)
  have time : ∀ x, ∫ t in t₁..t₂, -j (u t x) = P t₂ x - P t₁ x := by
    intro x
    obtain ⟨s, hs, h⟩ := hdt x
    exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun t => P t x)
      (fun t => -j (u t x)) ht.le hs
      ((hPt x).mono fun t htm => mem_Ici.2 (ht₁.trans htm.1))
      (fun t htm => h t (ht₁.trans_lt htm.1.1) htm.2) (hjt x t₁ t₂).neg
  have hb := time b
  have ha := time a
  rw [intervalIntegral.integral_neg] at ha hb
  rw [space t₂ (ht₁.trans ht.le), space t₁ ht₁, intervalIntegral.integral_sub (hjt a _ _)
    (hjt b _ _)]
  linarith

end PhysicsMath.FluidDynamics.Shocks
