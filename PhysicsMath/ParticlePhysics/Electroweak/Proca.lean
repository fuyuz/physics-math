module

public import PhysicsMath.Electromagnetism.Maxwell.ChargeConservation
public import PhysicsMath.Electromagnetism.Maxwell.Wave
public import PhysicsMath.ParticlePhysics.Electroweak.Postulates

/-!
# The equations of motion of a massive vector field

The action of a massive field is stationary exactly if it solves Maxwell's equations with the
current `J^ν = -m² A^ν`, that is the Proca equation `∂_μ F^μν + m² A^ν = 0`. For `m ≠ 0` it follows
that `∂_μ A^μ = 0` and `(□ + m²) A = 0`: the parameter `m` of the Lagrangian density is the mass of
the particle (`ħ = c = 1`).

## Physical assumptions
`IsProcaStationary`.

## Main results
- `isProcaStationary_iff_solvesMaxwell`: the Proca equation
- `IsProcaStationary.lorenz`: `∂_μ A^μ = 0`
- `IsProcaStationary.klein_gordon`: `□ A_ν + m² A_ν = 0`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.1
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.ParticlePhysics.Electroweak

variable {m : ℝ} {A : Potential}

/-- The current `-m² A^ν` that the mass term amounts to. -/
noncomputable def procaCurrent (m : ℝ) (A : Potential) : Current :=
  fun x ν => -(m ^ 2 * (metricSign ν * A x ν))

theorem contDiff_procaCurrent {n : ℕ∞ω} (m : ℝ) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (procaCurrent m A) :=
  contDiff_pi.2 fun ν => (contDiff_const.mul (contDiff_const.mul (contDiff_pi.1 hA ν))).neg

/-- The change of the Proca action is that of the Maxwell action with the current `-m² A^ν`, up to
terms of second order. -/
private theorem hasDerivAt_proca_iff (hA : ContDiff ℝ 2 A) {a : Potential}
    (ha : ContDiff ℝ 1 a) (has : HasCompactSupport a) :
    HasDerivAt (fun ε : ℝ => ∫ x, (procaLagrangian m (A + ε • a) x - procaLagrangian m A x))
        0 0 ↔
      HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity (A + ε • a) (procaCurrent m A) x
          - lagrangianDensity A (procaCurrent m A) x)) 0 0 := by
  set q : FourVector → ℝ := fun x => m ^ 2 / 2 * ∑ μ, metricSign μ * a x μ ^ 2
  have hJ : Continuous (procaCurrent m A) := (contDiff_procaCurrent m hA).continuous
  have hq : Integrable q := by
    refine (integrable_finsetSum _ fun μ _ => Integrable.const_mul ?_ _).const_mul _
    refine Continuous.integrable_of_hasCompactSupport
      (((continuous_apply μ).comp ha.continuous).pow 2) ?_
    exact has.comp_left (g := fun v : Fin 4 → ℝ => v μ ^ 2) (by simp)
  have hmax : ∀ ε : ℝ, Integrable fun x => lagrangianDensity (A + ε • a) (procaCurrent m A) x
      - lagrangianDensity A (procaCurrent m A) x := fun ε => by
    simp only [lagrangianDensity_add_smul_sub (hA.differentiable two_ne_zero)
      (ha.differentiable one_ne_zero)]
    exact ((integrable_linearVariation hA hJ ha has).const_mul ε).add
      ((integrable_quadraticVariation ha has).const_mul (ε ^ 2))
  have hsplit : (fun ε : ℝ => ∫ x, (procaLagrangian m (A + ε • a) x - procaLagrangian m A x))
      = fun ε => (∫ x, (lagrangianDensity (A + ε • a) (procaCurrent m A) x
          - lagrangianDensity A (procaCurrent m A) x)) + ε ^ 2 * ∫ x, q x := by
    funext ε
    rw [← integral_const_mul, ← integral_add (hmax ε) (hq.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [procaLagrangian, lagrangianDensity, procaCurrent, q, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * ∫ x, q x) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, q x)
  rw [hsplit]
  constructor
  · intro h
    simpa only [add_sub_cancel_right, sub_zero] using h.fun_sub h2
  · intro h
    simpa only [add_zero] using h.fun_add h2

/-- A massive field is stationary exactly if it is stationary as a Maxwell field with the current
`-m² A^ν`. -/
theorem isProcaStationary_iff_isStationary :
    IsProcaStationary m A ↔ IsStationary (procaCurrent m A) A := by
  constructor
  · intro h
    exact ⟨h.contDiff, (contDiff_procaCurrent m h.contDiff).continuous, fun a ha has =>
      (hasDerivAt_proca_iff h.contDiff (ha.of_le (by exact_mod_cast le_top)) has).1
        (h.stationary a ha has)⟩
  · intro h
    exact ⟨h.contDiff, fun a ha has =>
      (hasDerivAt_proca_iff h.contDiff (ha.of_le (by exact_mod_cast le_top)) has).2
        (h.stationary a ha has)⟩

/-- **The Proca equation** `∂_μ F^μν = -m² A^ν`. -/
theorem isProcaStationary_iff_solvesMaxwell :
    IsProcaStationary m A ↔ SolvesMaxwell (procaCurrent m A) A := by
  rw [isProcaStationary_iff_isStationary, isStationary_iff_solvesMaxwell]

/-- **The Lorenz condition** `∂_μ A^μ = 0` follows from the field equations if `m ≠ 0`. -/
theorem IsProcaStationary.lorenz (h : IsProcaStationary m A) (hm : m ≠ 0) (x : FourVector) :
    ∑ ν, metricSign ν * partialDeriv ν (fun y => A y ν) x = 0 := by
  have hcons := (isProcaStationary_iff_isStationary.1 h).partialDeriv_current
    (contDiff_procaCurrent m (h.contDiff.of_le one_le_two)) x
  have hd : ∀ ν : Fin 4, partialDeriv ν (fun y => procaCurrent m A y ν) x
      = -(m ^ 2) * (metricSign ν * partialDeriv ν (fun y => A y ν) x) := by
    intro ν
    have hA : DifferentiableAt ℝ (fun y => A y ν) x :=
      differentiableAt_pi.1 (h.contDiff.differentiable two_ne_zero x) ν
    have hfun : (fun y => procaCurrent m A y ν)
        = fun y => -(m ^ 2) * (metricSign ν * A y ν) := by
      funext y
      rw [procaCurrent, neg_mul]
    rw [hfun, partialDeriv_const_mul _ (hA.const_mul _), partialDeriv_const_mul _ hA]
  simp only [hd, ← Finset.mul_sum] at hcons
  exact (mul_eq_zero.1 hcons).resolve_left (neg_ne_zero.2 (pow_ne_zero 2 hm))

/-- **The Klein–Gordon equation** `□ A_ν + m² A_ν = 0` for every component: `m` is the mass. -/
theorem IsProcaStationary.klein_gordon (h : IsProcaStationary m A) (hm : m ≠ 0) (ν : Fin 4)
    (x : FourVector) : dalembertian (fun y => A y ν) x + m ^ 2 * A x ν = 0 := by
  have hA : ∀ α, ContDiff ℝ 2 fun y => A y α := contDiff_pi.1 h.contDiff
  have hd : ∀ α β : Fin 4, DifferentiableAt ℝ (partialDeriv α fun y => A y β) x :=
    fun α β => (contDiff_partialDeriv (n := 1) (hA β)).differentiable one_ne_zero x
  have hmax := (isProcaStationary_iff_solvesMaxwell.1 h).sum_metricSign_partialDeriv ν x
  have hF : ∀ κ, partialDeriv κ (fun y => fieldStrength A y κ ν) x
      = partialDeriv κ (partialDeriv κ fun y => A y ν) x
        - partialDeriv ν (partialDeriv κ fun y => A y κ) x := by
    intro κ
    simp only [fieldStrength]
    rw [partialDeriv_sub (hd κ ν) (hd ν κ), partialDeriv_comm (hA κ) κ ν]
  have hzero : ∑ κ, metricSign κ * partialDeriv ν (partialDeriv κ fun y => A y κ) x = 0 := by
    have hfun : (fun y => ∑ κ, metricSign κ * partialDeriv κ (fun z => A z κ) y) = fun _ => 0 :=
      funext (h.lorenz hm)
    have h0 := congrArg (fun f => partialDeriv ν f x) hfun
    simp only [partialDeriv_const] at h0
    rw [partialDeriv_sum fun κ _ => (hd κ κ).const_mul _] at h0
    simpa only [partialDeriv_const_mul _ (hd _ _)] using h0
  have hsq : metricSign ν * metricSign ν = 1 := by fin_cases ν <;> simp [metricSign]
  simp only [hF, mul_sub, Finset.sum_sub_distrib, hzero, sub_zero] at hmax
  rw [dalembertian, hmax, procaCurrent]
  linear_combination (-(m ^ 2 * A x ν)) * hsq

end PhysicsMath.ParticlePhysics.Electroweak
