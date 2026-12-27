module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Basic

/-!
# Diffusion in `d` dimensions

Without a force the components of a Brownian particle move as independent one-dimensional Brownian
particles. In equilibrium at temperature `T` the mean square displacement is `d` times the
one-dimensional one, `E |x(t) - x(0)|² → 2 d D t` for long times with `D = T/γ`, which is `6 D t` in
three dimensions.

## Physical assumptions
The Langevin equation and the isotropic random force (`Postulates.lean`), with `F = 0`. The mean
square displacement is computed for the noise strength `σ² = 2γT` and Maxwell-distributed
components of the initial velocity, as in one dimension.

## Main results
- `VectorEnsemble.position_zero_force_apply`: each component is a one-dimensional motion
- `VectorEnsemble.iIndepFun_displacement`: the components of the displacement are independent
- `VectorEnsemble.integral_sq_displacement`: `E |x(t) - x(0)|² = d` times the one-dimensional value
- `VectorEnsemble.tendsto_sq_displacement_long`: `E |x(t) - x(0)|² / (2t) → d D`

## References
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in
  ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. **17**, 549 (1905)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

namespace Ensemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (E : Ensemble P) {T t : ℝ}

/-- In equilibrium the displacement of a free particle has a finite variance. -/
theorem memLp_displacement (S : Particle) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (ht : 0 ≤ t) :
    MemLp (fun ω => E.position S 0 t ω - E.position S 0 0 ω) 2 P := by
  have := E.isProbabilityMeasure
  have hκ := S.rate_pos.ne'
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  have h2 := (moments_of_hasLaw_gaussian (div_nonneg hT S.mass_pos.le) h₀).1
  set f : ℝ → ℝ := fun s => 1 - Real.exp (-S.rate * (t - s)) with hf
  set f' : ℝ → ℝ := fun s => -(S.rate * Real.exp (-S.rate * (t - s))) with hf'
  have hderiv : ∀ s, HasDerivAt f (f' s) s := by
    intro s
    have h := ((((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp).const_sub 1
    refine h.congr_deriv ?_
    simp only [hf', id]
    ring
  have hf'c : Continuous f' := by
    simp only [hf']
    fun_prop
  have hY := (E.hasLaw_wienerIntegral_and_indepFun hderiv hf'c ht).1
  have hY2 := (moments_of_hasLaw_gaussian
    (intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg (f s)) hY).1
  have hdisp : (fun ω => E.position S 0 t ω - E.position S 0 0 ω)
      = fun ω => (1 - Real.exp (-S.rate * t)) / S.rate * E.initialVelocity ω
        + S.noise / S.friction * wienerIntegral f f' (path E.force ω) t := by
    funext ω
    have hL := E.isLangevinMotion S (F := 0) continuous_zero ω
    have hw := hL.sub_position_zero S ht
    have h00 : E.velocity S 0 0 ω = E.initialVelocity ω := velocity_zero S _ (E.path_zero ω)
    have hwY : wienerIntegral f f' (path E.force ω) t
        = path E.force ω t - noiseIntegral S.rate (path E.force ω) t := by
      have h3 : ∀ s, f' s * path E.force ω s
          = -(S.rate * Real.exp (-S.rate * (t - s)) * path E.force ω s) := fun s => by
        simp only [hf']
        ring
      simp only [noiseIntegral, wienerIntegral, h3, intervalIntegral.integral_neg, hf,
        sub_self, mul_zero, Real.exp_zero, zero_mul, one_mul]
      ring
    rw [hw, h00, E.velocity_zero_force, hwY, Particle.rate]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero]
    field_simp
    ring
  rw [hdisp]
  exact (h2.const_mul _).add (hY2.const_mul _)

end Ensemble

namespace VectorEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} (E : VectorEnsemble P d)
  {S : Particle} {T t : ℝ}

/-- Without a force, each component of the position is the position of a one-dimensional
particle. -/
theorem position_zero_force_apply (S : Particle) (ht : 0 ≤ t) (ω : Ω) (i : Fin d) :
    E.position S 0 t ω i = (E.component i).position S 0 t ω := by
  have h := E.isForceFieldMotion S (F := 0) (K := 0) (LipschitzWith.const 0) ω i
  have h' : IsLangevinMotion S 0 (Mathematics.path (E.component i).force ω)
      (fun t => E.position S 0 t ω i) (fun t => E.velocity S 0 t ω i) := h
  have h0 := E.isForceFieldMotion S (F := 0) (K := 0) (LipschitzWith.const 0) ω
  have hx : E.position S 0 0 ω i = E.initialPosition ω i :=
    congrFun (forcePosition_zero S (F := 0) (K := 0) (LipschitzWith.const 0)
      (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _) i
  have hv : E.velocity S 0 0 ω i = E.initialVelocity ω i :=
    congrFun (forceVelocity_zero S (F := 0) (K := 0) (LipschitzWith.const 0)
      (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _) i
  have := h'.position_eq S continuous_const ((E.component i).continuous_path ω) ht
  rw [hx, hv] at this
  exact this

/-- **The components of the displacement are independent** if the components of the initial velocity
are. -/
theorem iIndepFun_displacement (S : Particle)
    (hv : iIndepFun (fun i ω => E.initialVelocity ω i) P) (ht : 0 ≤ t) :
    iIndepFun (fun i ω => E.position S 0 t ω i - E.position S 0 0 ω i) P := by
  have := E.isProbabilityMeasure
  set τ : ℝ≥0 := t.toNNReal with hτ
  have hτt : (τ : ℝ) = t := Real.coe_toNNReal t ht
  -- The displacement of one component is a measurable function of its initial velocity and noise.
  obtain ⟨Φ, hΦ, hrep⟩ := exists_measurable_forceFieldState (d := 1) S (F := 0) (K := 0)
    (LipschitzWith.const 0) τ
  set Ψ : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p =>
    (Φ ((0, fun _ => p.1), fun s _ => p.2 s.1)).1 0 with hΨ
  have hΨm : Measurable Ψ := by
    have h1 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) =>
        (((0, fun _ => p.1), fun s _ => p.2 s.1) :
          ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Set.Iic τ → Fin 1 → ℝ)) := by
      refine Measurable.prodMk (measurable_const.prodMk
        (Measurable.of_eval fun _ => measurable_fst)) ?_
      exact Measurable.of_eval fun s => Measurable.of_eval fun _ =>
        (measurable_pi_apply s.1).comp measurable_snd
    exact (measurable_pi_apply 0).comp (measurable_fst.comp (hΦ.comp h1))
  set w : Fin d → Ω → ℝ≥0 → ℝ := fun i ω s => E.force s ω i with hw
  have hwm : ∀ i, Measurable (w i) := fun i =>
    Measurable.of_eval fun s => (E.isRandomForce.component i).measurable s
  set v : Fin d → Ω → ℝ := fun i ω => E.initialVelocity ω i with hvdef
  have hvm : ∀ i, AEMeasurable (v i) P := fun i =>
    (measurable_pi_apply i).comp_aemeasurable E.aemeasurable_initialVelocity
  have hdisp : ∀ i, (fun ω => E.position S 0 t ω i - E.position S 0 0 ω i)
      = fun ω => Ψ (v i ω, w i ω) := by
    intro i
    funext ω
    -- the one-dimensional motion of the component `i`, started at `0`
    have hcont : Continuous fun s : ℝ => fun _ : Fin 1 => E.noisePath ω s i :=
      continuous_pi fun _ => (continuous_apply i).comp (E.continuous_noisePath ω)
    have h1 := hrep (0, fun _ => v i ω) (fun s _ => E.noisePath ω s i) hcont
    have h2 := isForceFieldMotion_solution (d := 1) S (F := 0) (K := 0) (LipschitzWith.const 0)
      hcont (by funext _; simp [E.noisePath_zero]) 0 (fun _ => v i ω)
    have h3 : IsLangevinMotion S 0 (Mathematics.path (E.component i).force ω)
        (fun t => forcePosition S 0 (0 : Fin 1 → ℝ) (fun _ => v i ω)
            (fun s _ => E.noisePath ω s i) t 0)
        (fun t => forceVelocity S 0 (0 : Fin 1 → ℝ) (fun _ => v i ω)
            (fun s _ => E.noisePath ω s i) t 0) := h2 0
    have h4 := h3.position_eq S continuous_const ((E.component i).continuous_path ω) ht
    have h5 : forcePosition S 0 (0 : Fin 1 → ℝ) (fun _ => v i ω) (fun s _ => E.noisePath ω s i)
        0 0 = 0 :=
      congrFun (forcePosition_zero (d := 1) S (F := 0) (K := 0) (LipschitzWith.const 0)
        hcont (by funext _; simp [E.noisePath_zero]) _ _) 0
    have h6 : forceVelocity S 0 (0 : Fin 1 → ℝ) (fun _ => v i ω) (fun s _ => E.noisePath ω s i)
        0 0 = v i ω :=
      congrFun (forceVelocity_zero (d := 1) S (F := 0) (K := 0) (LipschitzWith.const 0)
        hcont (by funext _; simp [E.noisePath_zero]) _ _) 0
    rw [h5, h6] at h4
    have h7 : Ψ (v i ω, w i ω)
        = forcePosition S 0 (0 : Fin 1 → ℝ) (fun _ => v i ω)
            (fun s _ => E.noisePath ω s i) t 0 := by
      have h8 := congrArg (fun z => z.1 0) h1
      simp only [hτt] at h8
      rw [forcePosition, h8, hΨ]
      simp only [hw, noisePath, Real.toNNReal_coe]
    -- shifting the initial position does not change the displacement
    have h9 : ∀ x₀ : ℝ, BrownianMotion.position S 0 x₀ (v i ω)
          (Mathematics.path (E.component i).force ω) t
        = x₀ + BrownianMotion.position S 0 0 (v i ω) (Mathematics.path (E.component i).force ω) t :=
      fun x₀ => by simp [BrownianMotion.position]
    have h10 : E.position S 0 0 ω i = E.initialPosition ω i :=
      congrFun (forcePosition_zero S (F := 0) (K := 0) (LipschitzWith.const 0)
        (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _) i
    rw [h7, h4, E.position_zero_force_apply S ht, h10]
    change BrownianMotion.position S 0 (E.initialPosition ω i) (v i ω)
      (Mathematics.path (E.component i).force ω) t - E.initialPosition ω i = _
    rw [h9, add_sub_cancel_left]
  -- the pairs `(vᵢ, wᵢ)` are independent
  have hpair : iIndepFun (fun i ω => (v i ω, w i ω)) P := by
    have hwi : iIndepFun w P := E.isRandomForce.independent
    have hvw : IndepFun (fun ω i => v i ω) (fun ω i => w i ω) P := by
      have h1 : Measurable fun (u : ℝ≥0 → Fin d → ℝ) (i : Fin d) (s : ℝ≥0) => u s i :=
        Measurable.of_eval fun i => Measurable.of_eval fun s =>
          (measurable_pi_apply i).comp (measurable_pi_apply s)
      exact E.independent.comp measurable_snd h1
    have hvvec : AEMeasurable (fun ω i => v i ω) P := E.aemeasurable_initialVelocity
    have hwvec : AEMeasurable (fun ω i => w i ω) P := (Measurable.of_eval hwm).aemeasurable
    have hpm : ∀ i, AEMeasurable (fun ω => (v i ω, w i ω)) P := fun i =>
      (hvm i).prodMk (hwm i).aemeasurable
    have hv' := (iIndepFun_iff_map_fun_eq_pi_map hvm).1 hv
    have hw' := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hwm i).aemeasurable).1 hwi
    have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hvvec hwvec).1 hvw
    rw [hv', hw'] at hjoint
    have : ∀ i, IsProbabilityMeasure (P.map (v i)) := fun i =>
      (Measure.isProbabilityMeasure_map_iff (hvm i)).2 inferInstance
    have : ∀ i, IsProbabilityMeasure (P.map (w i)) := fun i =>
      (Measure.isProbabilityMeasure_map_iff (hwm i).aemeasurable).2 inferInstance
    have hmp := (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ≥0 → ℝ) (Fin d)
      (fun i => P.map (v i)) (fun i => P.map (w i))).symm
    rw [iIndepFun_iff_map_fun_eq_pi_map hpm]
    have hpi : ∀ i, P.map (fun ω => (v i ω, w i ω)) = (P.map (v i)).prod (P.map (w i)) := by
      intro i
      have h1 : IndepFun (v i) (w i) P :=
        hvw.comp (measurable_pi_apply i) (measurable_pi_apply i)
      exact (indepFun_iff_map_prod_eq_prod_map_map (hvm i) (hwm i).aemeasurable).1 h1
    simp only [hpi]
    rw [← hmp.map_eq, ← hjoint, AEMeasurable.map_map_of_aemeasurable
      hmp.measurable.aemeasurable (hvvec.prodMk hwvec)]
    rfl
  have h := hpair.comp (fun _ => Ψ) fun _ => hΨm
  rw [funext hdisp]
  exact h

/-- **The mean square displacement in `d` dimensions** is `d` times the one-dimensional one. -/
theorem integral_sq_displacement (S : Particle) (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : ∀ i, HasLaw (fun ω => E.initialVelocity ω i) (maxwell T S.mass) P) (ht : 0 ≤ t) :
    ∫ ω, ∑ i, (E.position S 0 t ω i - E.position S 0 0 ω i) ^ 2 ∂P
      = d * meanSquareDisplacement S T t := by
  have := E.isProbabilityMeasure
  have h1 : ∀ i, ∫ ω, (E.position S 0 t ω i - E.position S 0 0 ω i) ^ 2 ∂P
      = meanSquareDisplacement S T t := by
    intro i
    simp only [E.position_zero_force_apply S ht, E.position_zero_force_apply S le_rfl]
    exact (E.component i).integral_sq_displacement S hT hσ (h₀ i) ht
  have hint : ∀ i, Integrable (fun ω => (E.position S 0 t ω i - E.position S 0 0 ω i) ^ 2) P := by
    intro i
    simp only [E.position_zero_force_apply S ht, E.position_zero_force_apply S le_rfl]
    exact ((E.component i).memLp_displacement S hT (h₀ i) ht).integrable_sq
  rw [integral_finsetSum _ fun i _ => hint i]
  simp [h1]

/-- **The Einstein relation in `d` dimensions**: `E |x(t) - x(0)|² / (2t) → d D` with `D = T/γ`, so
that the mean square displacement grows like `6 D t` in three dimensions. -/
theorem tendsto_sq_displacement_long (S : Particle) (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : ∀ i, HasLaw (fun ω => E.initialVelocity ω i) (maxwell T S.mass) P) :
    Tendsto (fun t => (∫ ω, ∑ i, (E.position S 0 t ω i - E.position S 0 0 ω i) ^ 2 ∂P) / (2 * t))
      atTop (𝓝 (d * diffusionConstant S T)) := by
  refine ((tendsto_meanSquareDisplacement_long S T).const_mul (d : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [E.integral_sq_displacement S hT hσ h₀ ht, mul_div_assoc]

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
