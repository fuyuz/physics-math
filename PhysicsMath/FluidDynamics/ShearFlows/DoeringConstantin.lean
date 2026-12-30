module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import PhysicsMath.FluidDynamics.ShearFlows.BackgroundMethod

/-!
# The bound of Doering and Constantin on the dissipation between two plates

For the flow between a plate at rest and a plate that moves with the speed `U`, the mean over time
of the dissipation per mass is at most `U³/(8√2 h)` once the Reynolds number `Re = U h/ν` is at
least `8√2`, plus a term that decays like `1/T`. **The viscosity does not appear**: this is the law
of turbulent dissipation, as an upper bound. It holds for every solution, laminar or turbulent; a
bound does not decide whether turbulent flows come near it. For `Re < 8√2` see `Serrin.lean`.

The method is the background flow of `BackgroundMethod.lean`.

No existence of solutions is claimed, see `Layers/Flow.lean`.

## Physical assumptions
Those of `IsCouetteFlow`.

## Main results
- `IsCouetteFlow.integral_dissipationRate_le`: `⟨ε⟩_T ≤ U³/(8√2 h) + C/T`, `C` given by the
  initial velocity
- `IsCouetteFlow.limsup_dissipationRate_le`: `limsup ⟨ε⟩_T ≤ U³/(8√2 h)`
- `IsCouetteFlow.integral_plateForce_le`: the mean force on the plate per area is at most
  `ρ₀U²/(8√2) + C'/T`

## Not covered
The best constant of this method, larger Reynolds numbers with logarithmic improvements, and
pressure driven flow.

## References
- C. R. Doering, P. Constantin, *Energy dissipation in shear driven turbulence*,
  Phys. Rev. Lett. **69**, 1648 (1992)
- C. R. Doering, P. Constantin, *Variational bounds on energy dissipation in incompressible flows:
  Shear flow*, Phys. Rev. E **49**, 4087 (1994)
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

namespace IsCouetteFlow

variable {lam mu ρ₀ h L₁ L₂ U T : ℝ} {v : VectorField} {p : ScalarField}

/-- The time integral of `ν ∫|∇v|²`. -/
private theorem integral_gradSq_add_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Icc 0 T) v p)
    (hT : 0 ≤ T) (hRe : 8 * √2 ≤ U * h / (mu / ρ₀)) :
    mu / ρ₀ * (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ h (gradSq v) t)
        + backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v T
      ≤ L₁ * L₂ * (U ^ 3 / (8 * √2)) * T
        + backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0 := by
  set W := backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v with hW
  set K := L₁ * L₂ * (U ^ 3 / (8 * √2)) with hK
  set D := layerIntegral L₁ L₂ h (gradSq v) with hD
  have Dc : Continuous D :=
    continuous_layerIntegral (continuous_gradSq (H.contDiff_velocity.of_le one_le_two))
  have der : ∀ t ∈ Icc 0 T, ∃ Φ' : ℝ, 0 ≤ Φ' ∧ HasDerivAt
      (fun s => K * s - mu / ρ₀ * (∫ r in (0 : ℝ)..s, D r) - W s) Φ' t := by
    intro t ht
    obtain ⟨W', hW', hle⟩ := H.deriv_deviation_le ht hRe
    refine ⟨K - mu / ρ₀ * D t - W', by
      rw [← hD, ← hK] at hle
      linarith, ?_⟩
    have h1 : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, D r) (D t) t :=
      (Dc.integral_hasStrictDerivAt 0 t).hasDerivAt
    exact ((((hasDerivAt_id' t).const_mul K).sub (h1.const_mul _)).sub hW').congr_deriv
      (by rw [mul_one])
  have mono : MonotoneOn (fun s => K * s - mu / ρ₀ * (∫ r in (0 : ℝ)..s, D r) - W s)
      (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => ?_
    · obtain ⟨_, _, h⟩ := der t ht
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨_, _, h⟩ := der t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨_, h0, h⟩ := der t (interior_subset ht)
      rwa [h.deriv]
  have h1 := mono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, intervalIntegral.integral_same, sub_zero, zero_sub] at h1
  linarith

/-- **The bound of Doering and Constantin**: for `Re = U h/ν ≥ 8√2` the mean over `[0, T]` of the
dissipation per mass is at most `U³/(8√2 h)` plus `∫|v(0) − φ e₁|²/(h L₁L₂ T)`. -/
theorem integral_dissipationRate_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Icc 0 T) v p)
    (hT : 0 < T) (hRe : 8 * √2 ≤ U * h / (mu / ρ₀)) :
    (∫ t in (0 : ℝ)..T, dissipationRate lam mu ρ₀ h L₁ L₂ v t) / T
      ≤ U ^ 3 / (8 * √2 * h)
        + backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0
          / (h * L₁ * L₂) / T := by
  have hh := H.height_pos
  have hρ := H.density_pos
  have hL₁ := H.period_one_pos
  have hL₂ := H.period_two_pos
  have e : (∫ t in (0 : ℝ)..T, dissipationRate lam mu ρ₀ h L₁ L₂ v t)
      = mu / ρ₀ * (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ h (gradSq v) t) / (h * L₁ * L₂) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [dissipationRate, H.integral_dissipation ht]
    field_simp
  have key := H.integral_gradSq_add_le hT.le hRe
  have W0 := backgroundDeviation_nonneg hL₁.le hL₂.le hh.le (couetteBackground U (mu / ρ₀) h) v T
  have s2 : (0 : ℝ) < √2 := by positivity
  rw [e]
  have rhs : U ^ 3 / (8 * √2 * h)
      + backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0 / (h * L₁ * L₂) / T
      = (L₁ * L₂ * (U ^ 3 / (8 * √2)) * T
        + backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0)
          / (h * L₁ * L₂) / T := by
    field_simp
  rw [rhs]
  gcongr
  linarith

/-- For a solution for all times the mean dissipation per mass is in the limit at most
`U³/(8√2 h)`. -/
theorem limsup_dissipationRate_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Ici 0) v p)
    (hRe : 8 * √2 ≤ U * h / (mu / ρ₀)) :
    limsup (fun T => (∫ t in (0 : ℝ)..T, dissipationRate lam mu ρ₀ h L₁ L₂ v t) / T) atTop
      ≤ U ^ 3 / (8 * √2 * h) := by
  set C := backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0 / (h * L₁ * L₂)
    with hC
  have lim : Tendsto (fun T : ℝ => U ^ 3 / (8 * √2 * h) + C / T) atTop
      (nhds (U ^ 3 / (8 * √2 * h))) := by
    simpa using (tendsto_const_nhds (x := U ^ 3 / (8 * √2 * h))).add
      (Tendsto.const_div_atTop tendsto_id C)
  have le : ∀ᶠ T in atTop,
      (∫ t in (0 : ℝ)..T, dissipationRate lam mu ρ₀ h L₁ L₂ v t) / T
        ≤ U ^ 3 / (8 * √2 * h) + C / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (H.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)).integral_dissipationRate_le hT hRe
  have nonneg : ∀ᶠ T in atTop,
      0 ≤ (∫ t in (0 : ℝ)..T, dissipationRate lam mu ρ₀ h L₁ L₂ v t) / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine div_nonneg (intervalIntegral.integral_nonneg hT.le fun t ht => ?_) hT.le
    have h1 := (H.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)).integral_dissipation ht
    rw [dissipationRate, h1]
    exact div_nonneg (mul_nonneg H.viscosity_pos.le
      (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le H.height_pos.le
        fun _ => gradSq_nonneg _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg H.density_pos.le H.height_pos.le) H.period_one_pos.le)
        H.period_two_pos.le)
  refine (limsup_le_limsup le (isCoboundedUnder_le_of_eventually_le _ nonneg)
    lim.isBoundedUnder_le).trans_eq lim.limsup_eq

/-- **The force on the plate**: its mean over `[0, T]` per area is at most `ρ₀U²/(8√2)` plus a term
that decays like `1/T`, given by the initial velocity. -/
theorem integral_plateForce_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Icc 0 T) v p)
    (hT : 0 < T) (hRe : 8 * √2 ≤ U * h / (mu / ρ₀)) :
    (∫ t in (0 : ℝ)..T, plateForce lam mu h L₁ L₂ p v t) / T / (L₁ * L₂)
      ≤ ρ₀ * U ^ 2 / (8 * √2)
        + ρ₀ * (backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v 0
            - layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) 0 / 2
            + layerIntegral L₁ L₂ h (fun x => couetteBackground U (mu / ρ₀) h (x 3) ^ 2) 0)
          / (U * L₁ * L₂) / T := by
  have hρ := H.density_pos
  have hmu := H.viscosity_pos
  have hU := H.speed_pos
  have hh := H.height_pos
  have hL₁ := H.period_one_pos
  have hL₂ := H.period_two_pos
  set φ := couetteBackground U (mu / ρ₀) h with hφ
  have hφc : Continuous φ := continuous_couetteBackground _ _ _
  set E : ℝ → ℝ := layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) with hE
  set D : ℝ → ℝ := layerIntegral L₁ L₂ h (gradSq v) with hD
  set F : ℝ → ℝ := fun t => planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t h with hF
  have hv1 : ContDiff ℝ 1 v := H.contDiff_velocity.of_le one_le_two
  have Dc : Continuous D := continuous_layerIntegral (continuous_gradSq hv1)
  have Fc : Continuous F :=
    (continuous_planeIntegral (continuous_partialDeriv (contDiff_pi.1 hv1 0))).comp
      (continuous_id.prodMk continuous_const)
  have c1 : Continuous fun t => mu * U * F t := continuous_const.mul Fc
  have c2 : Continuous fun t => mu * D t := continuous_const.mul Dc
  have bal : (∫ t in (0 : ℝ)..T, (mu * U * F t - mu * D t))
      = ρ₀ / 2 * E T - ρ₀ / 2 * E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ρ₀ / 2 * E t) (fun t ht => by
        rw [uIcc_of_le hT.le] at ht
        exact H.hasDerivAt_energy ht) ((c1.sub c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at bal
  have force : (∫ t in (0 : ℝ)..T, plateForce lam mu h L₁ L₂ p v t)
      = mu * ∫ t in (0 : ℝ)..T, F t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    exact H.plateForce_eq ht
  have key := H.integral_gradSq_add_le hT.le hRe
  rw [← hφ, ← hD] at key
  -- `½ ∫|v|² − ∫|v − φe₁|² ≤ ∫ φ²`
  have young : E T / 2 - backgroundDeviation L₁ L₂ h φ v T
      ≤ layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0 := by
    have hvc : ∀ j, Continuous fun x => v x j := fun j => (contDiff_pi.1 hv1 j).continuous
    have hφ3 : Continuous fun x : Event => φ (x 3) := hφc.comp (continuous_apply 3)
    have a1 : Continuous fun x => (1 / 2 : ℝ) * ∑ i : Fin 3, v x i ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => (hvc i).pow 2)
    have a2 : Continuous fun x => (v x 0 - φ (x 3)) ^ 2 + v x 1 ^ 2 + v x 2 ^ 2 :=
      ((((hvc 0).sub hφ3).pow 2).add ((hvc 1).pow 2)).add ((hvc 2).pow 2)
    have a3 : Continuous fun x : Event => φ (x 3) ^ 2 := hφ3.pow 2
    have h1 := layerIntegral_mono (t := T) (f := fun x => (1 / 2 : ℝ) * ∑ i : Fin 3, v x i ^ 2)
      (g := fun x => ((v x 0 - φ (x 3)) ^ 2 + v x 1 ^ 2 + v x 2 ^ 2) + φ (x 3) ^ 2)
      hL₁.le hL₂.le hh.le a1 (a2.add a3) fun x y z _ => by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (v (layerPoint T x y z) 0 - 2 * φ (layerPoint T x y z 3)),
          sq_nonneg (v (layerPoint T x y z) 1), sq_nonneg (v (layerPoint T x y z) 2)]
    rw [layerIntegral_const_mul, layerIntegral_add a2 a3, ← hE] at h1
    have h2 : layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) T
        = layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0 := rfl
    rw [backgroundDeviation]
    linarith
  have main : U * (mu * ∫ t in (0 : ℝ)..T, F t)
      ≤ ρ₀ * (L₁ * L₂ * (U ^ 3 / (8 * √2)) * T + (backgroundDeviation L₁ L₂ h φ v 0 - E 0 / 2
        + layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0)) := by
    have h1 := mul_le_mul_of_nonneg_left key hρ.le
    have h2 := mul_le_mul_of_nonneg_left young hρ.le
    have e : ρ₀ * (mu / ρ₀ * ∫ t in (0 : ℝ)..T, D t) = mu * ∫ t in (0 : ℝ)..T, D t := by
      field_simp
    linear_combination bal + h1 + h2 - e
  have s2 : (0 : ℝ) < √2 := by positivity
  rw [force]
  have rhs : ρ₀ * U ^ 2 / (8 * √2)
      + ρ₀ * (backgroundDeviation L₁ L₂ h φ v 0 - E 0 / 2
        + layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0) / (U * L₁ * L₂) / T
      = ρ₀ * (L₁ * L₂ * (U ^ 3 / (8 * √2)) * T + (backgroundDeviation L₁ L₂ h φ v 0 - E 0 / 2
        + layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0)) / U / T / (L₁ * L₂) := by
    field_simp
  rw [rhs]
  gcongr
  rw [le_div_iff₀ hU, mul_comm]
  exact main

end IsCouetteFlow

end PhysicsMath.FluidDynamics.ShearFlows
