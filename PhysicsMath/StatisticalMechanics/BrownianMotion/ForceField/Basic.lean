module

public import PhysicsMath.Mathematics.VectorBrownian
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Postulates
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Solution

/-!
# The Langevin equation in a force field: existence and uniqueness

A particle in the force field `F(x)` obeys the Langevin equation for each component, with the force
along its own path. In phase space `z = (x, v)` this is `z(t) = z(0) + ∫₀ᵗ b(z) + (0, σ W(t)/m)`
with `b(x, v) = (v, (F(x) - γ v)/m)`. For a Lipschitz force the noise can be followed path by path:
there is exactly one motion for each continuous path and each initial state, for all times, and it
depends measurably on the initial state and on the path up to time `t`. The limit of strong friction
is the equation `X(t) = X(0) + (1/γ) ∫₀ᵗ F(X) + (σ/γ) W(t)`.

## Physical assumptions
The Langevin equation and the isotropic random force (`Postulates.lean`). The force field is an
input that is assumed Lipschitz continuous.

Not covered: forces that are not Lipschitz continuous (such as the Coulomb force), forces that
depend on the time or on the velocity, and noise that depends on the state.

## Main definitions
- `IsForceFieldMotion S F w x v`: the motion in the force field `F` for one path `w`
- `forcePosition`, `forceVelocity`: the motion
- `IsOverdampedMotion γ σ F w x₀ X`, `overdampedPosition`: the motion for strong friction
- `VectorEnsemble.position`, `.velocity`, `.overdampedPosition`: the random motion

## Main results
- `isForceFieldMotion_solution`, `IsForceFieldMotion.eq_solution`: existence and uniqueness
- `exists_measurable_forceFieldState`: measurable dependence on the initial state and on the path
- `isVectorRandomForce_fin_one_iff`: in one dimension the postulate is the old one

## References
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {S : Particle}
  {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {w x v : ℝ → Fin d → ℝ} {x₀ v₀ : Fin d → ℝ}
  {γ σ : ℝ} {X : ℝ → Fin d → ℝ}

/-- **The motion of a Brownian particle in the force field `F`** for one path `w` of the random
force: each component obeys the Langevin equation with the force `F(x(t))` along the path. -/
def IsForceFieldMotion (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (w x v : ℝ → Fin d → ℝ) :
    Prop :=
  ∀ i, IsLangevinMotion S (fun t => F (x t) i) (fun t => w t i) (fun t => x t i) (fun t => v t i)

/-- The vector field `b(x, v) = (v, (F(x) - γ v)/m)` of the Langevin equation in phase space. -/
noncomputable def langevinDrift (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.2, S.mass⁻¹ • (F z.1 - S.friction • z.2))

/-- The random force acts on the velocity only: `u ↦ (0, σ u / m)`. -/
noncomputable def langevinNoise (S : Particle) (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
  (0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).prod ((S.noise / S.mass) • ContinuousLinearMap.id ℝ _)

@[simp]
theorem langevinNoise_apply (S : Particle) (u : Fin d → ℝ) :
    langevinNoise S d u = (0, (S.noise / S.mass) • u) :=
  rfl

theorem exists_lipschitzWith_langevinDrift (S : Particle) (hF : LipschitzWith K F) :
    ∃ K', LipschitzWith K' (langevinDrift S F) := by
  have h2 : LipschitzWith 1 (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) := LipschitzWith.prod_snd
  have h1 : LipschitzWith (K * 1) fun z : (Fin d → ℝ) × (Fin d → ℝ) => F z.1 :=
    hF.comp LipschitzWith.prod_fst
  exact ⟨_, h2.prodMk
    ((lipschitzWith_smul (S.mass⁻¹)).comp (h1.sub ((lipschitzWith_smul S.friction).comp h2)))⟩

/-- **The Langevin equation in phase space**: the componentwise equations are
`z(t) = z(0) + ∫₀ᵗ b(z) + (0, σ w(t)/m)` for the state `z = (x, v)`. -/
theorem isForceFieldMotion_iff (hF : Continuous F) :
    IsForceFieldMotion S F w x v ↔ ContinuousOn x (Ici 0) ∧
      IsDrivenSolution (langevinDrift S F) (fun t => langevinNoise S d (w t)) (x 0, v 0)
        (fun t => (x t, v t)) := by
  have hm := S.mass_pos.ne'
  -- The components of the integral in phase space.
  have hcomp : ContinuousOn x (Ici 0) → ContinuousOn v (Ici 0) → ∀ t, 0 ≤ t →
      (∫ s in 0..t, langevinDrift S F (x s, v s)).1 = (∫ s in 0..t, v s) ∧
      (∫ s in 0..t, langevinDrift S F (x s, v s)).2
        = (∫ s in 0..t, S.mass⁻¹ • (F (x s) - S.friction • v s)) ∧
      ∀ i, (∫ s in 0..t, v s) i = (∫ s in 0..t, v s i) ∧
        (∫ s in 0..t, S.mass⁻¹ • (F (x s) - S.friction • v s)) i
          = S.mass⁻¹ * ((∫ s in 0..t, F (x s) i) - S.friction * ∫ s in 0..t, v s i) := by
    intro hx hv t ht
    have hsub : uIcc 0 t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have hFx : ContinuousOn (fun s => F (x s)) (Ici 0) := hF.comp_continuousOn hx
    have hg : ContinuousOn (fun s => S.mass⁻¹ • (F (x s) - S.friction • v s)) (Ici 0) :=
      by fun_prop
    have i1 := (hv.mono hsub).intervalIntegrable (μ := volume)
    have i2 := (hg.mono hsub).intervalIntegrable (μ := volume)
    have hpair : IntervalIntegrable (fun s => langevinDrift S F (x s, v s)) volume 0 t :=
      ((hv.prodMk hg).mono hsub).intervalIntegrable
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · exact ((ContinuousLinearMap.fst ℝ _ _).intervalIntegral_comp_comm hpair).symm
    · exact ((ContinuousLinearMap.snd ℝ _ _).intervalIntegral_comp_comm hpair).symm
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
        i).intervalIntegral_comp_comm i1).symm
    · have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
        i).intervalIntegral_comp_comm i2
      simp only [ContinuousLinearMap.proj_apply] at h
      rw [← h]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · exact (((continuous_apply i).comp_continuousOn hFx).mono hsub).intervalIntegrable
      · exact ((continuousOn_const.mul
          ((continuous_apply i).comp_continuousOn hv)).mono hsub).intervalIntegrable
  constructor
  · intro h
    have hv : ContinuousOn v (Ici 0) :=
      continuousOn_pi.2 fun i => (h i).continuous_velocity
    have hx : ContinuousOn x (Ici 0) := by
      refine continuousOn_pi.2 fun i => ?_
      have hc : ContinuousOn (fun t => x 0 i + ∫ s in 0..t, v (max s 0) i) (Ici 0) := by
        have : Continuous fun s => v (max s 0) i :=
          (h i).continuous_velocity.comp_continuous (continuous_id.max continuous_const)
            fun s => le_max_right s 0
        exact (continuous_const.add (intervalIntegral.continuous_primitive
          (fun a b => this.intervalIntegrable a b) 0)).continuousOn
      refine hc.congr fun t ht => ?_
      rw [(h i).position t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (show (0 : ℝ) ≤ t from ht)] at hs
      simp only [max_eq_left hs.1]
    refine ⟨hx, hx.prodMk hv, fun t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hcomp hx hv t ht
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Prod.fst_add, langevinNoise_apply, Pi.add_apply, Pi.zero_apply, add_zero, h1,
        (h3 i).1]
      exact (h i).position t ht
    · simp only [Prod.snd_add, langevinNoise_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2,
        (h3 i).2]
      have := (h i).momentum t ht
      field_simp
      linear_combination this
  · rintro ⟨hx, h⟩ i
    have hv : ContinuousOn v (Ici 0) := continuous_snd.comp_continuousOn h.continuousOn
    refine ⟨(continuous_apply i).comp_continuousOn hv, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨-, h2, h3⟩ := hcomp hx hv t ht
      have := congrFun (congrArg Prod.snd (h.eq t ht)) i
      simp only [Prod.snd_add, langevinNoise_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2,
        (h3 i).2] at this
      rw [this]
      field_simp
      ring
    · obtain ⟨h1, -, h3⟩ := hcomp hx hv t ht
      have := congrFun (congrArg Prod.fst (h.eq t ht)) i
      simp only [Prod.fst_add, langevinNoise_apply, Pi.add_apply, Pi.zero_apply, add_zero, h1,
        (h3 i).1] at this
      exact this

/-! ### Existence and uniqueness -/

/-- The state `(x(t), v(t))` for the initial state `z₀` and the path `w` of the random force. -/
noncomputable def forceFieldState (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (w : ℝ → Fin d → ℝ) (t : ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  drivenSolution (langevinDrift S F) (fun s => langevinNoise S d (w s)) z₀ t

/-- The position of the motion in the force field `F`. -/
noncomputable def forcePosition (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (x₀ v₀ : Fin d → ℝ)
    (w : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  (forceFieldState S F (x₀, v₀) w t).1

/-- The velocity of the motion in the force field `F`. -/
noncomputable def forceVelocity (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (x₀ v₀ : Fin d → ℝ)
    (w : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  (forceFieldState S F (x₀, v₀) w t).2

theorem isDrivenSolution_forceFieldState (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsDrivenSolution (langevinDrift S F) (fun t => langevinNoise S d (w t)) z₀
      (forceFieldState S F z₀ w) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  exact isDrivenSolution_drivenSolution hK' ((langevinNoise S d).continuous.comp hw) z₀

theorem continuous_forceFieldState (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) : Continuous (forceFieldState S F z₀ w) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  exact continuous_drivenSolution hK' ((langevinNoise S d).continuous.comp hw) z₀

theorem forceFieldState_zero (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (hw0 : w 0 = 0) (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) : forceFieldState S F z₀ w 0 = z₀ := by
  rw [(isDrivenSolution_forceFieldState S hF hw z₀).eq 0 le_rfl]
  simp [hw0]

/-- **Existence**: for every continuous path of the noise with `w 0 = 0` and every initial state
there is a motion, for all times. -/
theorem isForceFieldMotion_solution (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (hw0 : w 0 = 0) (x₀ v₀ : Fin d → ℝ) :
    IsForceFieldMotion S F w (forcePosition S F x₀ v₀ w) (forceVelocity S F x₀ v₀ w) := by
  have h0 := forceFieldState_zero S hF hw hw0 (x₀, v₀)
  refine (isForceFieldMotion_iff hF.continuous).2
    ⟨(continuous_fst.comp (continuous_forceFieldState S hF hw _)).continuousOn, ?_⟩
  have h := isDrivenSolution_forceFieldState S hF hw (x₀, v₀)
  have he : (forcePosition S F x₀ v₀ w 0, forceVelocity S F x₀ v₀ w 0) = (x₀, v₀) := h0
  rw [he]
  exact h

theorem forcePosition_zero (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (hw0 : w 0 = 0) (x₀ v₀ : Fin d → ℝ) : forcePosition S F x₀ v₀ w 0 = x₀ :=
  congrArg Prod.fst (forceFieldState_zero S hF hw hw0 (x₀, v₀))

theorem forceVelocity_zero (S : Particle) (hF : LipschitzWith K F) (hw : Continuous w)
    (hw0 : w 0 = 0) (x₀ v₀ : Fin d → ℝ) : forceVelocity S F x₀ v₀ w 0 = v₀ :=
  congrArg Prod.snd (forceFieldState_zero S hF hw hw0 (x₀, v₀))

/-- **Uniqueness**: every motion is the one with its initial state. -/
theorem IsForceFieldMotion.eq_solution (h : IsForceFieldMotion S F w x v) (hF : LipschitzWith K F)
    (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    x t = forcePosition S F (x 0) (v 0) w t ∧ v t = forceVelocity S F (x 0) (v 0) w t := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  have h' := ((isForceFieldMotion_iff hF.continuous).1 h).2
  have := h'.eq_drivenSolution hK' ((langevinNoise S d).continuous.comp hw) ht
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The motion depends measurably** on the initial state and on the path of the noise up to the
time `t`: it does not look into the future. -/
theorem exists_measurable_forceFieldState (S : Particle) (hF : LipschitzWith K F) (t : ℝ≥0) :
    ∃ Φ : ((Fin d → ℝ) × (Fin d → ℝ)) × (Iic t → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ),
      Measurable Φ ∧ ∀ (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (w : ℝ → Fin d → ℝ), Continuous w →
        forceFieldState S F z₀ w t = Φ (z₀, fun s => w (s.1 : ℝ)) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  exact exists_measurable_drivenSolution hK' (langevinNoise S d) t

/-! ### Strong friction -/

/-- **The motion for strong friction** (Smoluchowski): `X(t) = x₀ + (1/γ) ∫₀ᵗ F(X) + (σ/γ) w(t)`.
The velocity has dropped out. -/
def IsOverdampedMotion (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (w : ℝ → Fin d → ℝ)
    (x₀ : Fin d → ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  IsDrivenSolution (fun x => γ⁻¹ • F x) (fun t => (σ / γ) • w t) x₀ X

/-- The position for strong friction. -/
noncomputable def overdampedPosition (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (x₀ : Fin d → ℝ)
    (w : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  drivenSolution (fun x => γ⁻¹ • F x) (fun s => (σ / γ) • w s) x₀ t

theorem exists_lipschitzWith_overdampedDrift (γ : ℝ) (hF : LipschitzWith K F) :
    ∃ K', LipschitzWith K' fun x => γ⁻¹ • F x :=
  ⟨_, (lipschitzWith_smul (γ⁻¹)).comp hF⟩

/-- **Existence** for strong friction. -/
theorem isOverdampedMotion_solution (hF : LipschitzWith K F) (hw : Continuous w)
    (x₀ : Fin d → ℝ) : IsOverdampedMotion γ σ F w x₀ (overdampedPosition γ σ F x₀ w) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  exact isDrivenSolution_drivenSolution hK' (by fun_prop) x₀

/-- **Uniqueness** for strong friction. -/
theorem IsOverdampedMotion.eq_solution (h : IsOverdampedMotion γ σ F w x₀ X)
    (hF : LipschitzWith K F) (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    X t = overdampedPosition γ σ F x₀ w t := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  exact IsDrivenSolution.eq_drivenSolution h hK' (by fun_prop) ht

/-! ### The random motion -/

theorem IsVectorRandomForce.isVectorBrownian {W : ℝ≥0 → Ω → Fin d → ℝ}
    (h : IsVectorRandomForce W P) : IsVectorBrownian W P where
  preBrownian i := (h.component i).brownian.toIsPreBrownianReal
  independent := h.independent
  measurable t := Measurable.of_eval fun i => (h.component i).measurable t
  continuous ω := continuous_pi fun i => (h.component i).continuous ω
  start ω := funext fun i => (h.component i).start ω

/-- **In one dimension** the vector random force is the random force on a line. -/
theorem isVectorRandomForce_fin_one_iff {W : ℝ≥0 → Ω → Fin 1 → ℝ} :
    IsVectorRandomForce W P ↔ IsRandomForce (fun t ω => W t ω 0) P := by
  refine ⟨fun h => h.component 0, fun h => ⟨fun i => ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]
    exact h
  · have : IsProbabilityMeasure P :=
      h.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
    exact iIndepFun.of_subsingleton

namespace VectorEnsemble

variable (E : VectorEnsemble P d)

include E in
theorem isProbabilityMeasure : IsProbabilityMeasure P :=
  E.isRandomForce.independent.isProbabilityMeasure

/-- The path of the random force for the outcome `ω`; negative times are not used. -/
def noisePath (ω : Ω) (s : ℝ) : Fin d → ℝ :=
  E.force s.toNNReal ω

theorem continuous_noisePath (ω : Ω) : Continuous (E.noisePath ω) :=
  (E.isRandomForce.isVectorBrownian.continuous ω).comp continuous_real_toNNReal

theorem noisePath_zero (ω : Ω) : E.noisePath ω 0 = 0 := by
  simp [noisePath, E.isRandomForce.isVectorBrownian.start]

/-- The random position at time `t`. -/
noncomputable def position (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (ω : Ω) :
    Fin d → ℝ :=
  forcePosition S F (E.initialPosition ω) (E.initialVelocity ω) (E.noisePath ω) t

/-- The random velocity at time `t`. -/
noncomputable def velocity (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (ω : Ω) :
    Fin d → ℝ :=
  forceVelocity S F (E.initialPosition ω) (E.initialVelocity ω) (E.noisePath ω) t

/-- The random position for strong friction at time `t`; the initial velocity plays no role. -/
noncomputable def overdampedPosition (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (ω : Ω) :
    Fin d → ℝ :=
  BrownianMotion.overdampedPosition γ σ F (E.initialPosition ω) (E.noisePath ω) t

/-- Every outcome of the ensemble solves the Langevin equation. -/
theorem isForceFieldMotion (S : Particle) (hF : LipschitzWith K F) (ω : Ω) :
    IsForceFieldMotion S F (E.noisePath ω) (fun t => E.position S F t ω)
      (fun t => E.velocity S F t ω) :=
  isForceFieldMotion_solution S hF (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _

/-- The component `i` of the ensemble is a one-dimensional ensemble. -/
def component (i : Fin d) : Ensemble P where
  force t ω := E.force t ω i
  initialPosition ω := E.initialPosition ω i
  initialVelocity ω := E.initialVelocity ω i
  isRandomForce := E.isRandomForce.component i
  aemeasurable_initialPosition :=
    (measurable_pi_apply i).comp_aemeasurable E.aemeasurable_initialPosition
  aemeasurable_initialVelocity :=
    (measurable_pi_apply i).comp_aemeasurable E.aemeasurable_initialVelocity
  independent := by
    have h := E.independent.comp
      (φ := fun z : (Fin d → ℝ) × (Fin d → ℝ) => (z.1 i, z.2 i))
      (ψ := fun (p : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) => p t i) (by fun_prop)
      (Measurable.of_eval fun t => (measurable_pi_apply i).comp (measurable_pi_apply t))
    exact h

end VectorEnsemble

/-- A one-dimensional ensemble is an ensemble in `d = 1` dimensions. -/
def Ensemble.toVector (E : Ensemble P) : VectorEnsemble P 1 where
  force t ω _ := E.force t ω
  initialPosition ω _ := E.initialPosition ω
  initialVelocity ω _ := E.initialVelocity ω
  isRandomForce := isVectorRandomForce_fin_one_iff.2 E.isRandomForce
  aemeasurable_initialPosition := by
    have := E.aemeasurable_initialPosition
    fun_prop
  aemeasurable_initialVelocity := by
    have := E.aemeasurable_initialVelocity
    fun_prop
  independent := by
    have h := E.independent.comp
      (φ := fun z : ℝ × ℝ => ((fun _ : Fin 1 => z.1), (fun _ : Fin 1 => z.2)))
      (ψ := fun (p : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Fin 1) => p t) (by fun_prop)
      (Measurable.of_eval fun t => Measurable.of_eval fun _ => measurable_pi_apply t)
    exact h

end PhysicsMath.StatisticalMechanics.BrownianMotion
