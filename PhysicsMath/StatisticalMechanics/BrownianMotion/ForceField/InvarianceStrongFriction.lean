module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Invariance
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.StrongFriction

/-!
# Equilibrium for strong friction

If the initial position of a Brownian particle for strong friction has the Boltzmann distribution
`∝ e^{-U/T}` and the noise has the strength `σ² = 2γT`, then the position has this distribution at
all times.

This follows from the invariance for the Langevin equation (`Invariance`) in the limit of small
mass (`StrongFriction`): particles of the masses `1/(k+1)` with the same noise, the same initial
position and velocities of the Maxwell distribution are in equilibrium, and their positions
converge to the motion for strong friction.

## Physical assumptions
The equation of motion for strong friction and the isotropic random force (`Postulates.lean`),
`F = -∇U` with `U` of class `C¹` and `F` Lipschitz continuous, `T > 0`, `σ² = 2γT`, and
`∫ e^{-U/T} < ∞`.

## Main definitions
- `VectorEnsemble.withGaussianVelocity`: an ensemble with the same noise, a given distribution of
  the initial position and Gaussian initial velocities

## Main results
- `VectorEnsemble.hasLaw_overdampedPosition_of_hasLaw_gibbs`

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open scoped NNReal ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {T γ σ : ℝ}

/-- Velocities of the Maxwell distribution are obtained from standard Gaussian ones. -/
theorem measurePreserving_smul_velocityGibbs (S : Particle) (hT : 0 ≤ T) :
    MeasurePreserving (fun v : Fin d → ℝ => √(T / S.mass) • v)
      (Measure.pi fun _ => gaussianReal 0 1) (velocityGibbs S T d) := by
  have : IsProbabilityMeasure (maxwell T S.mass) := by
    unfold maxwell
    infer_instance
  refine measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => maxwell T S.mass)
    (f := fun _ x => √(T / S.mass) * x) fun _ => ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, maxwell]
  congr 1
  refine NNReal.eq ?_
  have h0 : 0 ≤ T / S.mass := div_nonneg hT S.mass_pos.le
  rw [NNReal.coe_mk, Real.coe_toNNReal _ h0, Real.sq_sqrt h0]

/-- **The limit of small mass at a fixed temperature**: with initial velocities of the size
`√(T/m)` the positions converge to the motion for strong friction. -/
theorem tendsto_forcePosition_of_mass (hF : LipschitzWith K F) (hγ : 0 < γ) {w : ℝ → Fin d → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) (x₀ v₀ : Fin d → ℝ) {S : ℕ → Particle}
    (hSγ : ∀ k, (S k).friction = γ) (hSσ : ∀ k, (S k).noise = σ)
    (hSm : Tendsto (fun k => (S k).mass) atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => forcePosition (S k) F x₀ (√(T / (S k).mass) • v₀) w t) atTop
      (𝓝 (overdampedPosition γ σ F x₀ w t)) := by
  have hX := isOverdampedMotion_solution (γ := γ) (σ := σ) hF hw x₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, h⟩ := exists_norm_sub_le_of_mass_le hF hγ hw hw0 hX t (half_pos hε)
  have hmom : Tendsto (fun k => √(T * (S k).mass)) atTop (𝓝 0) := by
    simpa using (hSm.const_mul T).sqrt
  have hmom' : ∀ i, Tendsto (fun k => √(T * (S k).mass) * |v₀ i|) atTop (𝓝 0) := fun i => by
    simpa using hmom.mul_const |v₀ i|
  filter_upwards [hSm.eventually_le_const hη,
    eventually_all.2 fun i => (hmom' i).eventually_le_const hη] with k hk hv
  have hm := (S k).mass_pos
  have hr : (S k).mass * √(T / (S k).mass) = √(T * (S k).mass) := by
    have h1 : T * (S k).mass = (S k).mass ^ 2 * (T / (S k).mass) := by
      field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
  have hv0 : ∀ i, |(S k).mass
      * forceVelocity (S k) F x₀ (√(T / (S k).mass) • v₀) w 0 i| ≤ η := fun i => by
    rw [forceVelocity_zero (S k) hF hw hw0, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hr, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hv i
  have h1 := h (S k) _ _ (hSγ k) (hSσ k) hk hv0
    (isForceFieldMotion_solution (S k) hF hw hw0 x₀ (√(T / (S k).mass) • v₀))
    (forcePosition_zero (S k) hF hw hw0 _ _) t ⟨ht, le_rfl⟩
  rw [dist_eq_norm]
  exact h1.trans_lt (half_lt_self hε)

namespace VectorEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An ensemble with the noise of `E`, an independent initial position with the distribution `μ`
and independent Gaussian initial velocities of variance `r²`. -/
def withGaussianVelocity (E : VectorEnsemble P d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (r : ℝ) :
    VectorEnsemble ((μ.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)).prod P) d :=
  have : IsProbabilityMeasure P := E.isProbabilityMeasure
  { force := fun t ω => E.force t ω.2
    initialPosition := fun ω => ω.1.1
    initialVelocity := fun ω => r • ω.1.2
    isRandomForce := E.isRandomForce.comp_measurePreserving measurePreserving_snd
    aemeasurable_initialPosition := (measurable_fst.comp measurable_fst).aemeasurable
    aemeasurable_initialVelocity :=
      ((measurable_snd.comp measurable_fst).const_smul r).aemeasurable
    independent :=
      (indepFun_prod (X := id) (Y := fun ω s => E.force s ω) measurable_id
        (Measurable.of_eval E.isRandomForce.isVectorBrownian.measurable)).comp
        (measurable_fst.prodMk (measurable_snd.const_smul r)) measurable_id }

section withGaussianVelocity

variable (E : VectorEnsemble P d) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]

theorem withGaussianVelocity_position (r : ℝ) (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ)
    (t : ℝ) (ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω) :
    (E.withGaussianVelocity μ r).position S F t ω
      = forcePosition S F ω.1.1 (r • ω.1.2) (E.noisePath ω.2) t := rfl

/-- In equilibrium the positions have the Boltzmann distribution at all times. -/
theorem hasLaw_withGaussianVelocity_position (S : Particle) (hT : 0 < T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hint : Integrable (boltzmannWeight T U)) [IsProbabilityMeasure (positionGibbs T U)]
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw ((E.withGaussianVelocity (positionGibbs T U) √(T / S.mass)).position S F t)
      (positionGibbs T U)
      (((positionGibbs T U).prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)).prod P) := by
  have hP := E.isProbabilityMeasure
  have h0 := (((MeasurePreserving.id (positionGibbs T U)).prod
    (measurePreserving_smul_velocityGibbs (d := d) S hT.le)).comp
      (measurePreserving_fst (ν := P))).hasLaw
  have h1 := (E.withGaussianVelocity (positionGibbs T U) √(T / S.mass)).hasLaw_state_of_hasLaw_gibbs
    S hT hσ hU hF hFU hint h0 ht
  have h2 : MeasurePreserving Prod.fst (phaseSpaceGibbs S T U) (positionGibbs T U) :=
    measurePreserving_fst
  exact h2.hasLaw.comp h1

end withGaussianVelocity

/-- The position for strong friction is a measurable function of the initial position and of the
path of the noise up to this time. -/
theorem exists_measurable_overdampedPosition (E : VectorEnsemble P d) (γ σ : ℝ)
    (hF : LipschitzWith K F) (t : ℝ≥0) :
    ∃ Φ : (Fin d → ℝ) × (Iic t → Fin d → ℝ) → Fin d → ℝ, Measurable Φ ∧ ∀ (x : Fin d → ℝ) (ω : Ω),
      BrownianMotion.overdampedPosition γ σ F x (E.noisePath ω) t
        = Φ (x, fun s : Iic t => E.force s ω) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  obtain ⟨Φ, hΦ, h⟩ := E.isRandomForce.isVectorBrownian.exists_measurable_sdeSolution hK'
    ((σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) t
  exact ⟨Φ, hΦ, fun x ω => h (fun _ => x) ω⟩

/-- **For strong friction** too the Boltzmann distribution of the position is preserved: if
`σ² = 2γT` and `X_0` has the distribution `∝ e^{-U/T}`, then so has `X_t` for every `t ≥ 0`. -/
theorem hasLaw_overdampedPosition_of_hasLaw_gibbs (E : VectorEnsemble P d) {γ σ : ℝ}
    (hγ : 0 < γ) (hT : 0 < T) (hσ : σ ^ 2 = 2 * γ * T) (hU : ContDiff ℝ 1 U)
    (hF : LipschitzWith K F) (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hint : Integrable (boltzmannWeight T U))
    (h0 : HasLaw E.initialPosition (positionGibbs T U) P) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (E.overdampedPosition γ σ F t) (positionGibbs T U) P := by
  have hP := E.isProbabilityMeasure
  have hμ := isProbabilityMeasure_positionGibbs hint
  set μ := positionGibbs T U
  set Q := μ.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1) with hQ
  lift t to ℝ≥0 using ht
  obtain ⟨Φ, hΦ, hrep⟩ := E.exists_measurable_overdampedPosition γ σ hF t
  have hpath : Measurable fun ω (s : Iic t) => E.force s ω :=
    Measurable.of_eval fun s => E.isRandomForce.isVectorBrownian.measurable s
  -- the motion for strong friction, with the initial position on a space of its own
  have hY : HasLaw (fun ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω =>
      BrownianMotion.overdampedPosition γ σ F ω.1.1 (E.noisePath ω.2) t) μ (Q.prod P) := by
    let S : ℕ → Particle := fun k => ⟨1 / (k + 1), γ, σ, by positivity, hγ⟩
    have hYm : Measurable fun ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω =>
        BrownianMotion.overdampedPosition γ σ F ω.1.1 (E.noisePath ω.2) t := by
      simp only [hrep]
      exact hΦ.comp ((measurable_fst.comp measurable_fst).prodMk (hpath.comp measurable_snd))
    refine hasLaw_of_tendsto (fun k => E.hasLaw_withGaussianVelocity_position (S k) hT hσ hU hF
      hFU hint t.coe_nonneg) hYm.aemeasurable fun ω => ?_
    simp only [withGaussianVelocity_position]
    exact tendsto_forcePosition_of_mass (S := S) hF hγ (E.continuous_noisePath ω.2)
      (E.noisePath_zero ω.2) ω.1.1 ω.1.2 (fun _ => rfl) (fun _ => rfl)
      tendsto_one_div_add_atTop_nhds_zero_nat t.coe_nonneg
  -- the law depends only on the laws of the initial position and of the path
  have hjoint : P.map (fun ω => (E.initialPosition ω, fun s : Iic t => E.force s ω))
      = (Q.prod P).map (Prod.map Prod.fst fun ω (s : Iic t) => E.force s ω) := by
    have h1 : IndepFun E.initialPosition (fun ω (s : Iic t) => E.force s ω) P :=
      E.indepFun_initialPosition.comp measurable_id
        (Measurable.of_eval fun s : Iic t => measurable_pi_apply (s : ℝ≥0))
    rw [(indepFun_iff_map_prod_eq_prod_map_map h0.aemeasurable hpath.aemeasurable).1 h1, h0.map_eq,
      ← Measure.map_prod_map _ _ measurable_fst hpath, hQ, Measure.map_fst_prod, measure_univ,
      one_smul]
  refine ⟨E.aemeasurable_overdampedPosition γ σ hF t.coe_nonneg, ?_⟩
  have h1 : E.overdampedPosition γ σ F t
      = Φ ∘ fun ω => (E.initialPosition ω, fun s : Iic t => E.force s ω) :=
    funext fun ω => hrep (E.initialPosition ω) ω
  have h2 : (fun ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω =>
      BrownianMotion.overdampedPosition γ σ F ω.1.1 (E.noisePath ω.2) t)
        = Φ ∘ Prod.map Prod.fst fun ω (s : Iic t) => E.force s ω :=
    funext fun ω => hrep ω.1.1 ω.2
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
    (h0.aemeasurable.prodMk hpath.aemeasurable), hjoint,
    Measure.map_map hΦ (measurable_fst.prodMap hpath), ← h2]
  exact hY.map_eq

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
