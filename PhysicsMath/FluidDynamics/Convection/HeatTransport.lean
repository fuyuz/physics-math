module

public import PhysicsMath.FluidDynamics.Convection.HeatBackground
public import PhysicsMath.Mathematics.DecayBound

/-!
# A bound on the heat carried by convection

For every solution of the equations of Boussinesq with `Ra ≥ 128/3`, every Prandtl number and
every `T > 0`, the mean over `[0, T]` of the Nusselt number satisfies
`⟨Nu⟩ ≤ (3√3/(16√2)) √Ra − ½ + C/T`,
where `C` is given by the initial data. So for solutions that exist for all times
`limsup ⟨Nu⟩ ≤ (3√3/(16√2)) √Ra − ½`. The bound does not depend on the Prandtl number and holds
between rigid and between free walls. Also `⟨Nu⟩ ≥ 1 − C'/T`.

The proof is the background method of Doering and Constantin, in the form that goes back to
Howard: the temperature is compared with a profile that falls from `1` to `0` in two layers of
width `δ` at the walls and is constant between them.

Whether turbulent convection reaches the power `½` of `Ra` is not decided by an upper bound;
nothing of this kind is claimed here.

## Physical assumptions
The equations and boundary conditions of `Boussinesq.lean`.

## Main results
- `IsBoussinesqFlow.mean_nusselt_le`, `limsup_mean_nusselt_le`
- `IsBoussinesqFlow.le_mean_nusselt`

## References
- L. N. Howard, *Heat transport by turbulent convection*, J. Fluid Mech. **17**, 405 (1963)
- C. R. Doering, P. Constantin, *Variational bounds on energy dissipation in incompressible flows.
  III. Convection*, Phys. Rev. E **53**, 5957 (1996)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
  PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

namespace IsBoussinesqFlow

variable {Pr Ra L₁ L₂ T t : ℝ} {S : Set ℝ} {u : VectorField} {θ p : ScalarField}

/-- The background method: `(2/3) ∫u₃θ ≤ (1/(2δ) − 1) L₁L₂ − dΦ/dt`. -/
private theorem exists_hasDerivAt_backgroundFunctional
    (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    ∃ Φ', HasDerivAt (backgroundFunctional Pr Ra L₁ L₂ δ u θ) Φ' t
      ∧ 2 / 3 * layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t + Φ'
        ≤ (1 / (2 * δ) - 1) * (L₁ * L₂) := by
  refine ⟨_, ((H.hasDerivAt_temperature_sq ht).sub
    ((H.hasDerivAt_backgroundExcess ht hδ h2).const_mul 2)).add
    ((H.hasDerivAt_velocity_sq ht).div_const (3 * Ra)), ?_⟩
  have h := H.layers_flux_le ht hδ h2 hRa hsq
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
  set G := layerIntegral L₁ L₂ 1 (gradSq u) t
  set D := layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
  set J1 := (∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
    + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z
  set J2 := (∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
    + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z
  have e : 2 / 3 * X + (X - D - 2 * (X + (J2 - J1) / (2 * δ)) + (Ra * X - G) / (3 * Ra))
      = J1 / δ - J2 / δ - D - G / (3 * Ra) := by
    field_simp
    ring
  rw [e]
  linear_combination h

/-- The mean of `u₃θ` over `[0, T]`. -/
private theorem integral_flux_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 ≤ T)
    {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    2 / 3 * (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t)
        + backgroundFunctional Pr Ra L₁ L₂ δ u θ T
      ≤ (1 / (2 * δ) - 1) * (L₁ * L₂) * T + backgroundFunctional Pr Ra L₁ L₂ δ u θ 0 := by
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) with hX
  set Φ := backgroundFunctional Pr Ra L₁ L₂ δ u θ with hΦ
  set K := (1 / (2 * δ) - 1) * (L₁ * L₂) with hK
  have Xc : Continuous X := continuous_layerIntegral
    ((contDiff_pi.1 H.contDiff_velocity 2).continuous.mul H.contDiff_temperature.continuous)
  choose! Φ' hΦ' using fun s (hs : s ∈ Icc 0 T) =>
    H.exists_hasDerivAt_backgroundFunctional hs hδ h2 hRa hsq
  rw [← hX, ← hΦ, ← hK] at hΦ'
  have der : ∀ s ∈ Icc 0 T, HasDerivAt
      (fun s => Φ s + 2 / 3 * (∫ r in (0 : ℝ)..s, X r) - K * s) (Φ' s + 2 / 3 * X s - K) s := by
    intro s hs
    refine (((hΦ' s hs).1.add ((Xc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _)).sub
      ((hasDerivAt_id' s).const_mul K)).congr_deriv ?_
    rw [mul_one]
  have h := le_mul_exp_neg_of_hasDerivAt (c := 0) der (fun s hs => by
    rw [neg_zero, zero_mul]
    linear_combination (hΦ' s hs).2) (right_mem_Icc.2 hT)
  rw [neg_zero, zero_mul, exp_zero, mul_one, intervalIntegral.integral_same, mul_zero, mul_zero,
    add_zero, sub_zero] at h
  linear_combination h

private theorem functional_bounds (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) {δ : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (t : ℝ) :
    -(2 * (L₁ * L₂)) ≤ backgroundFunctional Pr Ra L₁ L₂ δ u θ t
      ∧ backgroundFunctional Pr Ra L₁ L₂ δ u θ t
        ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t + 2 * (L₁ * L₂)
          + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) := by
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have cθ := H.contDiff_temperature.continuous
  have cg : Continuous fun x : Event => backgroundExcess δ (x 3) :=
    (continuous_backgroundExcess δ).comp (continuous_apply 3)
  set W : ScalarField := fun x => 1 / 2 * θ x ^ 2 + -2 * (backgroundExcess δ (x 3) * θ x) with hW
  have c1 : Continuous fun x => 1 / 2 * θ x ^ 2 := continuous_const.mul (cθ.pow 2)
  have c2 : Continuous fun x => -2 * (backgroundExcess δ (x 3) * θ x) :=
    continuous_const.mul (cg.mul cθ)
  have cW : Continuous W := c1.add c2
  have eg : (∫ z in (0 : ℝ)..1, backgroundExcess δ z * planeIntegral L₁ L₂ θ t z)
      = layerIntegral L₁ L₂ 1 (fun x => backgroundExcess δ (x 3) * θ x) t := by
    refine integral_congr fun z _ => ?_
    rw [← planeIntegral_const_mul]
    exact planeIntegral_congr fun x y => by rw [layerPoint_apply_three]
  have eW : 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t
        - 2 * (∫ z in (0 : ℝ)..1, backgroundExcess δ z * planeIntegral L₁ L₂ θ t z)
      = layerIntegral L₁ L₂ 1 W t := by
    rw [eg, hW, layerIntegral_add c1 c2, layerIntegral_const_mul, layerIntegral_const_mul]
    ring
  have const : ∀ a : ℝ, layerIntegral L₁ L₂ 1 (fun _ => a) t = L₁ * L₂ * a := fun a => by
    simp [layerIntegral, planeIntegral_const]
  have low : -(2 * (L₁ * L₂)) ≤ layerIntegral L₁ L₂ 1 W t := by
    have h := layerIntegral_mono (t := t) hL₁ hL₂ zero_le_one (f := fun _ => (-2 : ℝ))
      continuous_const cW fun x y z hz => by
        have g := sq_backgroundExcess_le hδ h2 hz
        simp only [hW, layerPoint_apply_three]
        nlinarith [sq_nonneg (θ (layerPoint t x y z) - 2 * backgroundExcess δ z)]
    rw [const] at h
    linear_combination h
  have up : layerIntegral L₁ L₂ 1 W t
      ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t + 2 * (L₁ * L₂) := by
    have c3 : Continuous fun x => θ x ^ 2 + 2 := (cθ.pow 2).add continuous_const
    have h := layerIntegral_mono (t := t) hL₁ hL₂ zero_le_one cW c3 fun x y z hz => by
      have g := sq_backgroundExcess_le hδ h2 hz
      simp only [hW, layerPoint_apply_three]
      nlinarith [sq_nonneg (θ (layerPoint t x y z) + 2 * backgroundExcess δ z)]
    rw [layerIntegral_add (f := fun x => θ x ^ 2) (cθ.pow 2) continuous_const, const] at h
    linear_combination h
  have U0 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t :=
    layerIntegral_nonneg hL₁ hL₂ zero_le_one fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eU : 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / Pr / (3 * Ra)
      = layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) := by
    have := H.prandtl_pos.ne'
    field_simp
    ring
  have q : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) :=
    div_nonneg U0 (mul_nonneg (mul_nonneg (by norm_num) H.prandtl_pos.le) hRa.le)
  unfold backgroundFunctional
  rw [eW, eU]
  exact ⟨by linarith, by linarith⟩

private theorem continuous_flux (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) :
    Continuous (layerIntegral L₁ L₂ 1 fun x => u x 2 * θ x) :=
  continuous_layerIntegral
    ((contDiff_pi.1 H.contDiff_velocity 2).continuous.mul H.contDiff_temperature.continuous)

private theorem mean_nusselt_eq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T
      = 1 + (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t)
          / (L₁ * L₂) / T := by
  unfold nusselt
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((H.continuous_flux.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, sub_zero, smul_eq_mul,
    mul_one, add_div, div_self hT.ne']

/-- **The bound on the heat transport**: for `Ra ≥ 128/3` and every Prandtl number the mean of the
Nusselt number over `[0, T]` is at most `(3√3/(16√2))√Ra − ½` plus a term that decays like `1/T`,
given by the initial data. -/
theorem mean_nusselt_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 < T)
    (hRa : 128 / 3 ≤ Ra) :
    (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T
      ≤ 3 * √3 / (16 * √2) * √Ra - 1 / 2
        + (6 + 3 * (layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
              + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra))
            / (2 * (L₁ * L₂))) / T := by
  have Ra0 : 0 < Ra := lt_of_lt_of_le (by norm_num) hRa
  have A0 : 0 < L₁ * L₂ := mul_pos H.period_one_pos H.period_two_pos
  set δ := √(32 / (3 * Ra)) with hδdef
  have hδ : 0 < δ := sqrt_pos.2 (by positivity)
  have hsq : δ ^ 2 * (3 * Ra) = 32 := by
    rw [hδdef, sq_sqrt (by positivity), div_mul_cancel₀]
    positivity
  have h2 : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := by
      rw [hδdef, sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
      linear_combination (3 / 4 : ℝ) * hRa
    linear_combination 2 * this
  have val : 3 / (4 * δ) = 3 * √3 / (16 * √2) * √Ra := by
    have s32 : √32 = 4 * √2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, sqrt_mul (by positivity),
        sqrt_sq (by norm_num)]
    have e : δ = 4 * √2 / (√3 * √Ra) := by
      rw [hδdef, sqrt_div (by norm_num), s32, sqrt_mul (by norm_num)]
    have s2 : (0 : ℝ) < √2 := by positivity
    have s3 : (0 : ℝ) < √3 := by positivity
    have sR : 0 < √Ra := sqrt_pos.2 Ra0
    rw [e]
    field_simp
    ring
  have key := H.integral_flux_le hT.le hδ h2 Ra0 hsq
  have lo := (H.functional_bounds hδ h2 Ra0 T).1
  have hi := (H.functional_bounds hδ h2 Ra0 0).2
  rw [H.mean_nusselt_eq hT, ← val]
  set I := ∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
  set N := layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
    + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra) with hN
  have I_le : I ≤ 3 / 2 * ((1 / (2 * δ) - 1) * (L₁ * L₂) * T + N + 4 * (L₁ * L₂)) := by
    rw [hN]
    linear_combination (3 / 2 : ℝ) * key + (3 / 2 : ℝ) * lo + (3 / 2 : ℝ) * hi
  have rhs : 3 / (4 * δ) - 1 / 2 + (6 + 3 * N / (2 * (L₁ * L₂))) / T
      = 1 + 3 / 2 * ((1 / (2 * δ) - 1) * (L₁ * L₂) * T + N + 4 * (L₁ * L₂))
        / (L₁ * L₂) / T := by
    have := H.period_one_pos.ne'
    have := H.period_two_pos.ne'
    have := hT.ne'
    field_simp
    ring
  rw [rhs]
  gcongr

/-- The mean heat flux is at least that of conduction, up to a term that decays like `1/T`:
`⟨Nu⟩ ≥ 1 − ∫|u(0)|²/(2 Pr Ra L₁L₂ T)`. -/
theorem le_mean_nusselt (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 < T)
    (hRa : 0 < Ra) :
    1 - layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂)) / T
      ≤ (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T := by
  have hPr := H.prandtl_pos
  have A0 : 0 < L₁ * L₂ := mul_pos H.period_one_pos H.period_two_pos
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) with hX
  set K : ℝ → ℝ := fun s =>
    1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s / Pr with hK
  have Xc : Continuous X := H.continuous_flux
  have der : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => K s - Ra * ∫ r in (0 : ℝ)..s, X r)
      (-layerIntegral L₁ L₂ 1 (gradSq u) s) s := by
    intro s hs
    refine ((H.hasDerivAt_velocity_sq hs).sub
      ((Xc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul Ra)).congr_deriv ?_
    rw [hX]
    ring
  have h := le_mul_exp_neg_of_hasDerivAt (c := 0) der (fun s _ => by
    rw [neg_zero, zero_mul, neg_nonpos]
    exact layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one
      (gradSq_nonneg u)) (right_mem_Icc.2 hT.le)
  rw [neg_zero, zero_mul, exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
    sub_zero] at h
  have KT : 0 ≤ K T := div_nonneg (mul_nonneg (by norm_num)
    (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)) hPr.le
  have I : -(K 0 / Ra) ≤ ∫ r in (0 : ℝ)..T, X r := by
    rw [neg_le, le_div_iff₀ hRa]
    linear_combination h + KT
  rw [H.mean_nusselt_eq hT]
  have e : layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂))
      = K 0 / Ra / (L₁ * L₂) := by
    have := hPr.ne'
    have := hRa.ne'
    have := H.period_one_pos.ne'
    have := H.period_two_pos.ne'
    simp only [hK]
    field_simp
  rw [e, sub_eq_add_neg, ← neg_div, ← neg_div]
  gcongr

/-- For a solution for all times the mean Nusselt number is in the limit at most
`(3√3/(16√2))√Ra − ½`. -/
theorem limsup_mean_nusselt_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Ici 0) u θ p)
    (hRa : 128 / 3 ≤ Ra) :
    limsup (fun T => (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T) atTop
      ≤ 3 * √3 / (16 * √2) * √Ra - 1 / 2 := by
  have Ra0 : 0 < Ra := lt_of_lt_of_le (by norm_num) hRa
  set B := 3 * √3 / (16 * √2) * √Ra - 1 / 2
  set C := 6 + 3 * (layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
      + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra))
    / (2 * (L₁ * L₂))
  set C' := layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂))
  have lim : Tendsto (fun T : ℝ => B + C / T) atTop (nhds B) := by
    simpa using (tendsto_const_nhds (x := B)).add (Tendsto.const_div_atTop tendsto_id C)
  have lim' : Tendsto (fun T : ℝ => 1 - C' / T) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Tendsto.const_div_atTop tendsto_id C')
  have mono : ∀ T : ℝ, IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p := fun T =>
    H.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have le : ∀ᶠ T in atTop, (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T ≤ B + C / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (mono T).mean_nusselt_le hT hRa
  have ge : ∀ᶠ T in atTop, 0 ≤ (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T := by
    filter_upwards [eventually_gt_atTop 0,
      lim'.eventually (eventually_ge_nhds zero_lt_one)] with T hT h
    exact h.trans ((mono T).le_mean_nusselt hT Ra0)
  exact (limsup_le_limsup le (isCoboundedUnder_le_of_eventually_le _ ge)
    lim.isBoundedUnder_le).trans_eq lim.limsup_eq

end IsBoussinesqFlow

end PhysicsMath.FluidDynamics.Convection
