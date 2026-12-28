module

public import PhysicsMath.Mathematics.VariationalLemma
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.ClassicalMechanics.Lagrangian.EulerLagrange
public import PhysicsMath.ClassicalMechanics.Lagrangian.FirstVariation
public import PhysicsMath.ClassicalMechanics.Lagrangian.Postulates

/-!
# Stationary action is equivalent to the Euler–Lagrange equation

The equivalence is local in time: it holds on every open set of times.

## Physical assumptions
- The principle of stationary action, `IsStationaryOn`, and its case for all times, `IsStationary`
  (from `Lagrangian/Postulates.lean`).

## Main results
- `isStationaryOn_iff_solvesEulerLagrangeOn`: the principle on an open set of times is equivalent to
  the Euler–Lagrange equation there
- `isStationary_iff_solvesEulerLagrange`: the case of all times
- `IsStationaryOn.iUnion`: a path that is stationary on each of a family of open sets is stationary
  on their union
- `SolvesEulerLagrange.congr`, `IsStationary.congr`, `IsStationaryOn.congr`: the values of `L`
  outside its domain do not matter

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Euler–Lagrange equation from stationary action**, on an open set of times: a path making the
action stationary during `s` solves `d/dt (∂L/∂v) = ∂L/∂x` there. -/
theorem IsStationaryOn.solvesEulerLagrangeOn {L : Lagrangian E} {s : Set ℝ} {x : ℝ → E}
    (hx : IsStationaryOn L s x) : SolvesEulerLagrangeOn L s x := by
  have hs := hx.isOpen
  refine ⟨hs, hx.contDiffOn, hx.mem_domain, fun t ht => ?_⟩
  have hx1 : ContDiffOn ℝ 1 x s := hx.contDiffOn.of_le (by norm_num)
  set p : ℝ → E →L[ℝ] ℝ := fun r => L.momentum r (x r) (deriv x r) with hp_def
  set f : ℝ → E →L[ℝ] ℝ := fun r => L.force r (x r) (deriv x r) with hf_def
  have hp : ContDiffOn ℝ 1 p s := contDiffOn_momentum_path L hs hx.contDiffOn hx.mem_domain
  have hf : ContinuousOn f s := continuousOn_force_path L hs hx1 hx.mem_domain
  have hpd : ∀ r ∈ s, HasDerivAt p (deriv p r) r := fun r hr =>
    ((hp.contDiffAt (hs.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  have hp' : ContinuousOn (deriv p) s := hp.continuousOn_deriv_of_isOpen hs le_rfl
  have key : ∀ e : E, EqOn (fun r => f r e - deriv p r e) 0 s := by
    intro e
    have hfe : ContinuousOn (fun r => f r e) s := hf.clm_apply continuousOn_const
    have hpe : ContinuousOn (fun r => p r e) s := hp.continuousOn.clm_apply continuousOn_const
    have hp'e : ContinuousOn (fun r => deriv p r e) s := hp'.clm_apply continuousOn_const
    refine eqOn_zero_of_integral_variation_mul_eq_zero hs (hfe.sub hp'e)
      fun a b hab hsub φ hφ ha hb => ?_
    have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hφc : Continuous φ := hφ1.continuous
    have hφ' : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hφd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
      ((hφ1.differentiable one_ne_zero) r).hasDerivAt
    -- the first variation along `η = φ e` vanishes
    have h1 : ∫ r in a..b, (φ r * f r e + deriv φ r * p r e) = 0 := by
      have hη : ContDiff ℝ ∞ fun r => φ r • e := hφ.smul contDiff_const
      have hfirst := hasDerivAt_action_of_contDiffOn L hs hx1
        (hη.of_le (by exact_mod_cast le_top)) hu fun r hr => hx.mem_domain r (hu hr)
      have h0 := (hx.stationary a b hab hsub _ hη (by simp [ha]) (by simp [hb])).unique hfirst
      rw [h0]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [((hφd r).smul_const e).deriv, map_smul, smul_eq_mul, hp_def, hf_def]
    -- integration by parts
    have h2 : ∫ r in a..b, deriv φ r * p r e = -∫ r in a..b, φ r * deriv p r e := by
      have hpde : ∀ r ∈ uIcc a b, HasDerivAt (fun r => p r e) (deriv p r e) r := fun r hr => by
        simpa using (hpd r (hu hr)).clm_apply (hasDerivAt_const r e)
      have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        hpde (fun r _ => hφd r) (hp'e.mono hu).intervalIntegrable
        (hφ'.intervalIntegrable _ _)
      simpa only [ha, hb, mul_zero, zero_mul, sub_zero, zero_sub, mul_comm] using this
    have hA : IntervalIntegrable (fun r => φ r * f r e) volume a b :=
      (hφc.continuousOn.mul (hfe.mono hu)).intervalIntegrable
    have hB : IntervalIntegrable (fun r => deriv φ r * p r e) volume a b :=
      (hφ'.continuousOn.mul (hpe.mono hu)).intervalIntegrable
    have hC : IntervalIntegrable (fun r => φ r * deriv p r e) volume a b :=
      (hφc.continuousOn.mul (hp'e.mono hu)).intervalIntegrable
    rw [intervalIntegral.integral_add hA hB, h2, ← sub_eq_add_neg] at h1
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hA hC]
    exact h1
  have heq : f t = deriv p t := ContinuousLinearMap.ext fun e => sub_eq_zero.1 (key e ht)
  change HasDerivAt p (f t) t
  rw [heq]
  exact hpd t ht

/-- A solution of the Euler–Lagrange equation on an open set of times makes the action stationary
there. -/
theorem SolvesEulerLagrangeOn.isStationaryOn {L : Lagrangian E} {s : Set ℝ} {x : ℝ → E}
    (hx : SolvesEulerLagrangeOn L s x) : IsStationaryOn L s x := by
  have hs := hx.isOpen
  refine ⟨hs, hx.contDiffOn, hx.mem_domain, fun a b hab hsub η hη ha hb => ?_⟩
  have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
  have hx1 : ContDiffOn ℝ 1 x s := hx.contDiffOn.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hfirst := hasDerivAt_action_of_contDiffOn L hs hx1 hη1 hu
    fun t ht => hx.mem_domain t (hu ht)
  have hcont : ContinuousOn (fun t => L.force t (x t) (deriv x t) (η t)
      + L.momentum t (x t) (deriv x t) (deriv η t)) s :=
    ((continuousOn_force_path L hs hx1 hx.mem_domain).clm_apply hη1.continuous.continuousOn).add
      ((contDiffOn_momentum_path L hs hx.contDiffOn hx.mem_domain).continuousOn.clm_apply
        (hη1.continuous_deriv le_rfl).continuousOn)
  -- the integrand is the total derivative of `(∂L/∂v) η`
  have htotal := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t ht => (hx.equation t (hu ht)).clm_apply
      ((hη1.differentiable one_ne_zero) t).hasDerivAt)
    (hcont.mono hu).intervalIntegrable
  rw [htotal, ha, hb, map_zero, map_zero, sub_zero] at hfirst
  exact hfirst

/-- **The principle of stationary action on an open set of times is equivalent to the
Euler–Lagrange equation there.** -/
theorem isStationaryOn_iff_solvesEulerLagrangeOn {L : Lagrangian E} {s : Set ℝ} {x : ℝ → E} :
    IsStationaryOn L s x ↔ SolvesEulerLagrangeOn L s x :=
  ⟨IsStationaryOn.solvesEulerLagrangeOn, SolvesEulerLagrangeOn.isStationaryOn⟩

/-- **Gluing**: a path that is stationary on each set of a family of open sets of times is
stationary on their union. -/
theorem IsStationaryOn.iUnion {ι : Sort*} {L : Lagrangian E} {s : ι → Set ℝ} {x : ℝ → E}
    (hx : ∀ i, IsStationaryOn L (s i) x) : IsStationaryOn L (⋃ i, s i) x := by
  have h := fun i => (hx i).solvesEulerLagrangeOn
  refine SolvesEulerLagrangeOn.isStationaryOn ⟨isOpen_iUnion fun i => (h i).isOpen,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  all_goals obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  · exact ((h i).contDiffOn.contDiffAt ((h i).isOpen.mem_nhds hi)).contDiffWithinAt
  · exact (h i).mem_domain t hi
  · exact (h i).equation t hi

/-- **Euler–Lagrange equation from stationary action**: a path making the action stationary
solves `d/dt (∂L/∂v) = ∂L/∂x`. -/
theorem IsStationary.solvesEulerLagrange {L : Lagrangian E} {x : ℝ → E}
    (hx : IsStationary L x) : SolvesEulerLagrange L x :=
  solvesEulerLagrange_iff_solvesEulerLagrangeOn_univ.2
    (isStationary_iff_isStationaryOn_univ.1 hx).solvesEulerLagrangeOn

/-- A solution of the Euler–Lagrange equation makes the action stationary. -/
theorem SolvesEulerLagrange.isStationary {L : Lagrangian E} {x : ℝ → E}
    (hx : SolvesEulerLagrange L x) : IsStationary L x :=
  isStationary_iff_isStationaryOn_univ.2
    (hx.solvesEulerLagrangeOn isOpen_univ).isStationaryOn

/-- The action of `L` is stationary at `x` if and only if `x` solves the Euler–Lagrange equation
of `L`. -/
theorem isStationary_iff_solvesEulerLagrange {L : Lagrangian E} {x : ℝ → E} :
    IsStationary L x ↔ SolvesEulerLagrange L x :=
  ⟨IsStationary.solvesEulerLagrange, SolvesEulerLagrange.isStationary⟩

/-- Solutions on an open set of times only depend on the values of the Lagrangian on its
domain. -/
theorem SolvesEulerLagrangeOn.congr {L L' : Lagrangian E} {s : Set ℝ} {x : ℝ → E}
    (hx : SolvesEulerLagrangeOn L s x) (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    SolvesEulerLagrangeOn L' s x := by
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
  refine ⟨hx.isOpen, hx.contDiffOn, fun t ht => hsub (hx.mem_domain t ht), fun t ht => ?_⟩
  rw [hforce t _ _ (hx.mem_domain t ht)]
  refine (hx.equation t ht).congr_of_eventuallyEq ?_
  exact Filter.eventuallyEq_of_mem (hx.isOpen.mem_nhds ht) fun r hr =>
    hmom r _ _ (hx.mem_domain r hr)

/-- Solutions only depend on the values of the Lagrangian on its domain: a solution for `L` is a
solution for every `L'` that agrees with `L` on the domain of `L`. -/
theorem SolvesEulerLagrange.congr {L L' : Lagrangian E} {x : ℝ → E}
    (hx : SolvesEulerLagrange L x) (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    SolvesEulerLagrange L' x :=
  solvesEulerLagrange_iff_solvesEulerLagrangeOn_univ.2
    ((hx.solvesEulerLagrangeOn isOpen_univ).congr hsub heq)

/-- Stationary paths only depend on the values of the Lagrangian on its domain. -/
theorem IsStationary.congr {L L' : Lagrangian E} {x : ℝ → E} (hx : IsStationary L x)
    (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    IsStationary L' x :=
  (hx.solvesEulerLagrange.congr hsub heq).isStationary

/-- Paths that are stationary on an open set of times only depend on the values of the Lagrangian
on its domain. -/
theorem IsStationaryOn.congr {L L' : Lagrangian E} {s : Set ℝ} {x : ℝ → E}
    (hx : IsStationaryOn L s x) (hsub : L.domain ⊆ L'.domain)
    (heq : ∀ t y v, (t, y, v) ∈ L.domain → L.toFun t y v = L'.toFun t y v) :
    IsStationaryOn L' s x :=
  (hx.solvesEulerLagrangeOn.congr hsub heq).isStationaryOn

end PhysicsMath.ClassicalMechanics.Lagrangian
