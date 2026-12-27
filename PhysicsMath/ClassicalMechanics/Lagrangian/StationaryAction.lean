module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PhysicsMath.ClassicalMechanics.Lagrangian.EulerLagrange
public import PhysicsMath.ClassicalMechanics.Lagrangian.FirstVariation
public import PhysicsMath.ClassicalMechanics.Lagrangian.Postulates

/-!
# Stationary action is equivalent to the Euler–Lagrange equation

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Main results
- `IsStationary.solvesEulerLagrange`: a stationary path solves the Euler–Lagrange equation
- `SolvesEulerLagrange.isStationary`: a solution of the Euler–Lagrange equation is stationary
- `isStationary_iff_solvesEulerLagrange`: the two conditions are equivalent
- `SolvesEulerLagrange.congr`, `IsStationary.congr`: the values of `L` outside its domain do not
  matter

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fundamental lemma of the calculus of variations**: a continuous function `g` is zero if
`∫ φ g = 0` on every interval `[a, b]` for every smooth `φ` vanishing at `a` and `b`. -/
theorem eq_zero_of_integral_variation_mul_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ a b : ℝ, a < b → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ t in a..b, φ t * g t = 0) (t : ℝ) : g t = 0 := by
  have hab : t - 1 < t + 1 := by linarith
  have hae : ∀ᵐ s ∂volume, s ∈ Ioo (t - 1) (t + 1) → g s = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn _) fun φ hφ _ hsupp => ?_
    have hzero : ∀ s ∉ Ioo (t - 1) (t + 1), φ s = 0 := fun s hs =>
      image_eq_zero_of_notMem_tsupport fun hmem => hs (hsupp hmem)
    have hint := h _ _ hab φ hφ (hzero _ (by simp)) (hzero _ (by simp))
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
      at hint
    · simpa only [smul_eq_mul] using hint
    · intro s hs
      rw [hzero s fun hs' => hs (Ioo_subset_Ioc_self hs'), zero_mul]
  have heq : EqOn g 0 (Ioo (t - 1) (t + 1)) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hae) isOpen_Ioo
      hg.continuousOn continuousOn_const
  exact heq ⟨by linarith, by linarith⟩

/-- **Euler–Lagrange equation from stationary action**: a path making the action stationary
solves `d/dt (∂L/∂v) = ∂L/∂x`. -/
theorem IsStationary.solvesEulerLagrange {L : Lagrangian E} {x : ℝ → E}
    (hx : IsStationary L x) : SolvesEulerLagrange L x := by
  refine ⟨hx.contDiff, hx.mem_domain, fun t => ?_⟩
  have hx1 : ContDiff ℝ 1 x := hx.contDiff.of_le (by norm_num)
  set p : ℝ → E →L[ℝ] ℝ := fun s => L.momentum s (x s) (deriv x s) with hp_def
  set f : ℝ → E →L[ℝ] ℝ := fun s => L.force s (x s) (deriv x s) with hf_def
  have hp : ContDiff ℝ 1 p := contDiff_momentum_path L hx.contDiff hx.mem_domain
  have hf : Continuous f := continuous_force_path L hx1 hx.mem_domain
  have hpd : ∀ s, HasDerivAt p (deriv p s) s := fun s =>
    ((hp.differentiable one_ne_zero) s).hasDerivAt
  have hp' : Continuous (deriv p) := hp.continuous_deriv le_rfl
  have key : ∀ (e : E) (s : ℝ), f s e - deriv p s e = 0 := by
    intro e
    refine eq_zero_of_integral_variation_mul_eq_zero
      ((hf.clm_apply continuous_const).sub (hp'.clm_apply continuous_const))
      fun a b hab φ hφ ha hb => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hφc : Continuous φ := hφ1.continuous
    have hφ' : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
      ((hφ1.differentiable one_ne_zero) s).hasDerivAt
    have hfe : Continuous fun s => f s e := hf.clm_apply continuous_const
    have hpe : Continuous fun s => p s e := hp.continuous.clm_apply continuous_const
    have hp'e : Continuous fun s => deriv p s e := hp'.clm_apply continuous_const
    -- the first variation along `η = φ e` vanishes
    have h1 : ∫ s in a..b, (φ s * f s e + deriv φ s * p s e) = 0 := by
      have hη : ContDiff ℝ ∞ fun s => φ s • e := hφ.smul contDiff_const
      have hfirst := hasDerivAt_action L hx1 (hη.of_le (by exact_mod_cast le_top)) a b
        fun s _ => hx.mem_domain s
      have h0 := (hx.stationary a b hab _ hη (by simp [ha]) (by simp [hb])).unique hfirst
      rw [h0]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [((hφd s).smul_const e).deriv, map_smul, smul_eq_mul, hp_def, hf_def]
    -- integration by parts
    have h2 : ∫ s in a..b, deriv φ s * p s e = -∫ s in a..b, φ s * deriv p s e := by
      have hpde : ∀ s, HasDerivAt (fun s => p s e) (deriv p s e) s := fun s => by
        simpa using (hpd s).clm_apply (hasDerivAt_const s e)
      have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (fun s _ => hpde s) (fun s _ => hφd s) (hp'e.intervalIntegrable _ _)
        (hφ'.intervalIntegrable _ _)
      simpa only [ha, hb, mul_zero, zero_mul, sub_zero, zero_sub, mul_comm] using this
    rw [intervalIntegral.integral_add (f := fun s => φ s * f s e)
      (g := fun s => deriv φ s * p s e) ((hφc.mul hfe).intervalIntegrable _ _)
      ((hφ'.mul hpe).intervalIntegrable _ _), h2, ← sub_eq_add_neg] at h1
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun s => φ s * f s e)
      (g := fun s => φ s * deriv p s e) ((hφc.mul hfe).intervalIntegrable _ _)
      ((hφc.mul hp'e).intervalIntegrable _ _)]
    exact h1
  have heq : f t = deriv p t := ContinuousLinearMap.ext fun e => sub_eq_zero.1 (key e t)
  change HasDerivAt p (f t) t
  rw [heq]
  exact hpd t

/-- A solution of the Euler–Lagrange equation makes the action stationary. -/
theorem SolvesEulerLagrange.isStationary {L : Lagrangian E} {x : ℝ → E}
    (hx : SolvesEulerLagrange L x) : IsStationary L x := by
  refine ⟨hx.contDiff, hx.mem_domain, fun a b _ η hη ha hb => ?_⟩
  have hx1 : ContDiff ℝ 1 x := hx.contDiff.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hfirst := hasDerivAt_action L hx1 hη1 a b fun t _ => hx.mem_domain t
  have hcont : Continuous fun t => L.force t (x t) (deriv x t) (η t)
      + L.momentum t (x t) (deriv x t) (deriv η t) :=
    ((continuous_force_path L hx1 hx.mem_domain).clm_apply hη1.continuous).add
      ((contDiff_momentum_path L hx.contDiff hx.mem_domain).continuous.clm_apply
        (hη1.continuous_deriv le_rfl))
  -- the integrand is the total derivative of `(∂L/∂v) η`
  have htotal := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => (hx.equation t).clm_apply ((hη1.differentiable one_ne_zero) t).hasDerivAt)
    (hcont.intervalIntegrable _ _)
  rw [htotal, ha, hb, map_zero, map_zero, sub_zero] at hfirst
  exact hfirst

/-- The action of `L` is stationary at `x` if and only if `x` solves the Euler–Lagrange equation
of `L`. -/
theorem isStationary_iff_solvesEulerLagrange {L : Lagrangian E} {x : ℝ → E} :
    IsStationary L x ↔ SolvesEulerLagrange L x :=
  ⟨IsStationary.solvesEulerLagrange, SolvesEulerLagrange.isStationary⟩

/-- Solutions only depend on the values of the Lagrangian on its domain: a solution for `L` is a
solution for every `L'` that agrees with `L` on the domain of `L`. -/
theorem SolvesEulerLagrange.congr {L L' : Lagrangian E} {x : ℝ → E}
    (hx : SolvesEulerLagrange L x) (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    SolvesEulerLagrange L' x := by
  have hmom : ∀ t y v, (t, y, v) ∈ L.domain → L'.momentum t y v = L.momentum t y v := by
    intro t y v h
    have hnhds : ∀ᶠ w in 𝓝 v, (t, y, w) ∈ L.domain :=
      (L.isOpen_domain.preimage (by fun_prop : Continuous fun w : E => (t, y, w))).mem_nhds h
    exact Filter.EventuallyEq.fderiv_eq (hnhds.mono fun w hw => (heq t y w hw).symm)
  have hforce : ∀ t y v, (t, y, v) ∈ L.domain → L'.force t y v = L.force t y v := by
    intro t y v h
    have hnhds : ∀ᶠ z in 𝓝 y, (t, z, v) ∈ L.domain :=
      (L.isOpen_domain.preimage (by fun_prop : Continuous fun z : E => (t, z, v))).mem_nhds h
    exact Filter.EventuallyEq.fderiv_eq (hnhds.mono fun z hz => (heq t z v hz).symm)
  refine ⟨hx.contDiff, fun t => hsub (hx.mem_domain t), fun t => ?_⟩
  simp only [fun s => hmom s _ _ (hx.mem_domain s), hforce t _ _ (hx.mem_domain t)]
  exact hx.equation t

/-- Stationary paths only depend on the values of the Lagrangian on its domain. -/
theorem IsStationary.congr {L L' : Lagrangian E} {x : ℝ → E} (hx : IsStationary L x)
    (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    IsStationary L' x :=
  (hx.solvesEulerLagrange.congr hsub heq).isStationary

end PhysicsMath.ClassicalMechanics.Lagrangian
