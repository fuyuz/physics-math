module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Relaxation.Moments

/-!
# Exponential relaxation to equilibrium in a uniformly convex potential

A Brownian particle with strong friction, in a uniformly convex potential (`F = -∇U`,
`(∇U(x) - ∇U(y))·(x - y) ≥ λ|x - y|²`), with noise of the strength `σ² = 2γT`. It forgets where it
started. Compare it with a particle that feels the same noise and starts in equilibrium, with the
Boltzmann distribution `π ∝ e^{-U/T}`: the two approach each other like `e^{-λt/γ}`, and the second
one stays in equilibrium. Hence for every function `φ` that is Lipschitz continuous for the
Euclidean length, `|E φ(X_t) - ∫φ dπ| ≤ Lip(φ) e^{-λt/γ} E|X₀ - Y|`, where `Y` has the
distribution `π` and is independent of `X₀`. The distribution of `X_t` converges weakly to `π` for
every initial distribution, so `π` is the only stationary distribution.

## Physical assumptions
The equation of motion for strong friction and the isotropic random force
(`ForceField/Postulates.lean`), the fluctuation–dissipation relation `σ² = 2γT` with `T > 0`, and
`F = -∇U` with `U` of class `C¹`, uniformly convex (`λ > 0`), and `F` Lipschitz continuous (this is
used for the existence of the motion).

Not covered: inertia (relaxation of the Langevin equation with small friction), potentials that are
not uniformly convex (with several wells the relaxation is slowed down by the escape over the
barriers, see `EscapeRates/`), forces that are not Lipschitz continuous, and convergence in relative
entropy or in variation.

## Main results
- `VectorEnsemble.abs_integral_sub_gibbs_le_of_coupling`: the bound for any coupling
- `VectorEnsemble.abs_integral_sub_gibbs_le`: exponential relaxation
- `VectorEnsemble.tendsto_integral_overdampedPosition`: weak convergence to `π`
- `VectorEnsemble.eq_positionGibbs_of_stationary`: `π` is the only stationary distribution

## References
- D. Bakry, M. Émery, *Diffusions hypercontractives*, Lecture Notes in Mathematics **1123**, 177
  (1985)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open scoped NNReal Topology BoundedContinuousFunction
open WithLp (toLp ofLp)

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

namespace VectorEnsemble

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {K L : ℝ≥0} {T γ σ lam t : ℝ}
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {φ : (Fin d → ℝ) → ℝ}

/-- A function that is Lipschitz continuous for the Euclidean length changes by at most
`L |x - y|`. -/
private theorem abs_sub_le_of_lipschitz
    (hφ : LipschitzWith L fun x : EuclideanSpace ℝ (Fin d) => φ (ofLp x))
    (x y : Fin d → ℝ) : |φ x - φ y| ≤ L * ‖toLp 2 (x - y)‖ := by
  have h := hφ.dist_le_mul (toLp 2 x) (toLp 2 y)
  rwa [Real.dist_eq, dist_eq_norm] at h

private theorem exists_norm_toLp_le : ∃ C : ℝ, ∀ x : Fin d → ℝ, ‖toLp 2 x‖ ≤ C * ‖x‖ := by
  set e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm
  exact ⟨_, fun x => e.toContinuousLinearMap.le_opNorm x⟩

/-- A function that grows at most linearly is integrable if `‖X‖` is. -/
private theorem integrable_comp_of_lipschitz {μ : Measure Ω} [IsFiniteMeasure μ]
    (hφ : LipschitzWith L fun x : EuclideanSpace ℝ (Fin d) => φ (ofLp x))
    {X : Ω → Fin d → ℝ} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω => ‖X ω‖) μ) : Integrable (fun ω => φ (X ω)) μ := by
  have hφc : Continuous φ := hφ.continuous.comp (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := exists_norm_toLp_le (d := d)
  refine Integrable.mono' ((integrable_const |φ 0|).add (hint.const_mul (L * C)))
    (hφc.measurable.comp_aemeasurable hX).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h1 := abs_sub_le_of_lipschitz hφ (X ω) 0
  rw [sub_zero] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hC (X ω)) L.2)
  have h3 := abs_sub_abs_le_abs_sub (φ (X ω)) (φ 0)
  rw [Real.norm_eq_abs, Pi.add_apply]
  linear_combination h2 + h3

/-- The motion that starts at `Z` and the motion of the ensemble feel the same noise, hence
approach each other. -/
private theorem norm_overdampedPosition_sub_le (E : VectorEnsemble P d) (hγ : 0 < γ)
    (hF : LipschitzWith K F) (hc : IsUniformlyConvexForce lam F) (ht : 0 ≤ t) (z : Fin d → ℝ)
    (ω : Ω) :
    ‖toLp 2 (BrownianMotion.overdampedPosition γ σ F z (E.noisePath ω) t
        - E.overdampedPosition γ σ F t ω)‖
      ≤ Real.exp (-(lam / γ) * t) * ‖toLp 2 (z - E.initialPosition ω)‖ :=
  (isOverdampedMotion_solution hF (E.continuous_noisePath ω) z).norm_toLp_sub_le
    (isOverdampedMotion_solution hF (E.continuous_noisePath ω) (E.initialPosition ω))
    hF.continuous hc hγ ht

/-- The comparison with an ensemble `E` in equilibrium, for random initial positions `Z`. -/
private theorem abs_integral_sub_le_aux (E : VectorEnsemble P d) (hγ : 0 < γ) (hT : 0 < T)
    (hσ : σ ^ 2 = 2 * γ * T) (hlam : 0 < lam) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (h0 : HasLaw E.initialPosition (positionGibbs T U) P) {Z X : Ω → Fin d → ℝ}
    (hX : ∀ ω, X ω = BrownianMotion.overdampedPosition γ σ F (Z ω) (E.noisePath ω) t)
    (hXm : AEMeasurable X P)
    (hint : Integrable (fun ω => ‖toLp 2 (Z ω - E.initialPosition ω)‖) P)
    (hφ : LipschitzWith L fun x : EuclideanSpace ℝ (Fin d) => φ (ofLp x)) (ht : 0 ≤ t) :
    Integrable (fun ω => φ (X ω)) P ∧
      |∫ ω, φ (X ω) ∂P - ∫ x, φ x ∂positionGibbs T U|
        ≤ L * Real.exp (-(lam / γ) * t) * ∫ ω, ‖toLp 2 (Z ω - E.initialPosition ω)‖ ∂P := by
  have hP := E.isProbabilityMeasure
  have hZ := integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc
  have hπ := isProbabilityMeasure_positionGibbs hZ
  have hY := E.hasLaw_overdampedPosition_of_hasLaw_gibbs (F := F) hγ hT hσ hU hF hFU hZ h0 ht
  have hφπ : Integrable φ (positionGibbs T U) :=
    integrable_comp_of_lipschitz hφ (X := id) aemeasurable_id
      (by simpa using integrable_norm_pow_positionGibbs hT hlam hU hFU hc 1)
  have hφc : Continuous φ := hφ.continuous.comp (PiLp.continuous_toLp 2 _)
  have hφY : Integrable (fun ω => φ (E.overdampedPosition γ σ F t ω)) P := by
    have h : Integrable φ (P.map (E.overdampedPosition γ σ F t)) := by rwa [hY.map_eq]
    exact h.comp_aemeasurable hY.aemeasurable
  have hle : ∀ ω, ‖φ (X ω) - φ (E.overdampedPosition γ σ F t ω)‖
      ≤ L * Real.exp (-(lam / γ) * t) * ‖toLp 2 (Z ω - E.initialPosition ω)‖ := by
    intro ω
    rw [Real.norm_eq_abs, mul_assoc, hX ω]
    exact (abs_sub_le_of_lipschitz hφ _ _).trans (mul_le_mul_of_nonneg_left
      (E.norm_overdampedPosition_sub_le hγ hF hc ht (Z ω) ω) L.2)
  have hdiff : Integrable (fun ω => φ (X ω) - φ (E.overdampedPosition γ σ F t ω)) P :=
    Integrable.mono' (hint.const_mul _)
      ((hφc.measurable.comp_aemeasurable hXm).aestronglyMeasurable.sub hφY.aestronglyMeasurable)
      (ae_of_all _ hle)
  have hφX : Integrable (fun ω => φ (X ω)) P :=
    (hdiff.add hφY).congr (ae_of_all _ fun ω => by simp)
  refine ⟨hφX, ?_⟩
  have hπY : ∫ ω, φ (E.overdampedPosition γ σ F t ω) ∂P = ∫ x, φ x ∂positionGibbs T U :=
    hY.integral_comp hφc.aestronglyMeasurable
  rw [← hπY, ← integral_sub hφX hφY, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ hle)

/-- **The bound for any coupling**: let `E'` feel the same noise as `E` and start in equilibrium.
Then `|E φ(X_t) - ∫φ dπ| ≤ Lip(φ) e^{-λt/γ} E|X₀ - Y₀|`. How `Y₀` depends on `X₀` is
arbitrary. -/
theorem abs_integral_sub_gibbs_le_of_coupling (E E' : VectorEnsemble P d)
    (hforce : E'.force = E.force) (hγ : 0 < γ) (hT : 0 < T) (hσ : σ ^ 2 = 2 * γ * T)
    (hlam : 0 < lam) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (h0 : HasLaw E'.initialPosition (positionGibbs T U) P)
    (hint : Integrable (fun ω => ‖toLp 2 (E.initialPosition ω - E'.initialPosition ω)‖) P)
    (hφ : LipschitzWith L fun x : EuclideanSpace ℝ (Fin d) => φ (ofLp x)) (ht : 0 ≤ t) :
    Integrable (fun ω => φ (E.overdampedPosition γ σ F t ω)) P ∧
      |∫ ω, φ (E.overdampedPosition γ σ F t ω) ∂P - ∫ x, φ x ∂positionGibbs T U|
        ≤ L * Real.exp (-(lam / γ) * t)
          * ∫ ω, ‖toLp 2 (E.initialPosition ω - E'.initialPosition ω)‖ ∂P := by
  have hnoise : E'.noisePath = E.noisePath := by
    unfold noisePath
    rw [hforce]
  exact E'.abs_integral_sub_le_aux hγ hT hσ hlam hU hF hFU hc h0
    (X := E.overdampedPosition γ σ F t) (fun ω => by rw [hnoise]; rfl)
    (E.aemeasurable_overdampedPosition γ σ hF ht) hint hφ ht

/-- **Exponential relaxation to equilibrium**: if the initial position has a finite mean distance
from the origin, then for every `φ` that is Lipschitz continuous for the Euclidean length
`|E φ(X_t) - ∫φ dπ| ≤ Lip(φ) e^{-λt/γ} ∫ E|X₀ - y| dπ(y)`. The expectation on the right is that of
`|X₀ - Y|` for a position `Y` in equilibrium that is independent of `X₀`. -/
theorem abs_integral_sub_gibbs_le (E : VectorEnsemble P d) (hγ : 0 < γ) (hT : 0 < T)
    (hσ : σ ^ 2 = 2 * γ * T) (hlam : 0 < lam) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (hX₀ : Integrable (fun ω => ‖E.initialPosition ω‖) P)
    (hφ : LipschitzWith L fun x : EuclideanSpace ℝ (Fin d) => φ (ofLp x)) (ht : 0 ≤ t) :
    Integrable (fun ω => φ (E.overdampedPosition γ σ F t ω)) P ∧
      |∫ ω, φ (E.overdampedPosition γ σ F t ω) ∂P - ∫ x, φ x ∂positionGibbs T U|
        ≤ L * Real.exp (-(lam / γ) * t)
          * ∫ y, ∫ ω, ‖toLp 2 (E.initialPosition ω - y)‖ ∂P ∂positionGibbs T U := by
  have hP := E.isProbabilityMeasure
  have hπ := isProbabilityMeasure_positionGibbs
    (integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc)
  set π := positionGibbs T U with hπdef
  set ν := Measure.pi fun _ : Fin d => gaussianReal 0 1
  set E' := E.withGaussianVelocity π 0
  have hsnd : MeasurePreserving Prod.snd ((π.prod ν).prod P) P := measurePreserving_snd
  have hfst : MeasurePreserving (fun ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => ω.1.1)
      ((π.prod ν).prod P) π :=
    (measurePreserving_fst (μ := π) (ν := ν)).comp (measurePreserving_fst (ν := P))
  have hXm := E.aemeasurable_overdampedPosition γ σ hF ht
  -- the distance of the initial positions on the product space
  obtain ⟨C, hC⟩ := exists_norm_toLp_le (d := d)
  have hπ1 : Integrable (fun y : Fin d → ℝ => ‖y‖) π := by
    simpa using integrable_norm_pow_positionGibbs hT hlam hU hFU hc 1
  have hint : Integrable (fun ω : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω =>
      ‖toLp 2 (E.initialPosition ω.2 - ω.1.1)‖) ((π.prod ν).prod P) := by
    refine Integrable.mono' (((hsnd.integrable_comp_of_integrable hX₀).add
      (hfst.integrable_comp_of_integrable hπ1)).const_mul |C|) ?_ (ae_of_all _ fun ω => ?_)
    · have h1 := E.aemeasurable_initialPosition.comp_quasiMeasurePreserving
        hsnd.quasiMeasurePreserving
      exact (((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (h1.sub hfst.measurable.aemeasurable)).norm).aestronglyMeasurable
    · rw [norm_norm]
      refine (hC _).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg C)
  have h := E'.abs_integral_sub_le_aux hγ hT hσ hlam hU hF hFU hc hfst.hasLaw
    (Z := fun ω => E.initialPosition ω.2)
    (X := fun ω => E.overdampedPosition γ σ F t ω.2) (fun _ => rfl)
    (hXm.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving) hint hφ ht
  have hmap : ∀ f : (Fin d → ℝ) → ℝ, Continuous f →
      ∫ ω, f (E.overdampedPosition γ σ F t ω.2) ∂(π.prod ν).prod P
        = ∫ ω, f (E.overdampedPosition γ σ F t ω) ∂P := fun f hf =>
    (hsnd.hasLaw.integral_comp
      (f := fun ω => f (E.overdampedPosition γ σ F t ω))
      (hf.measurable.comp_aemeasurable hXm).aestronglyMeasurable)
  have hφc : Continuous φ := hφ.continuous.comp (PiLp.continuous_toLp 2 _)
  refine ⟨?_, ?_⟩
  · refine (hsnd.integrable_comp
      (hφc.measurable.comp_aemeasurable hXm).aestronglyMeasurable).1 h.1
  have hfub : ∫ ω, ‖toLp 2 (E.initialPosition ω.2 - ω.1.1)‖ ∂(π.prod ν).prod P
      = ∫ y, ∫ ω, ‖toLp 2 (E.initialPosition ω - y)‖ ∂P ∂π := by
    rw [integral_prod _ hint]
    exact integral_fun_fst (μ := π) (ν := ν)
      (fun y => ∫ ω, ‖toLp 2 (E.initialPosition ω - y)‖ ∂P) |>.trans (by simp)
  rw [← hmap φ hφc, ← hfub]
  exact h.2

/-- **The particle forgets its initial position**: for every initial distribution the distribution
of `X_t` converges weakly to the Boltzmann distribution. -/
theorem tendsto_integral_overdampedPosition (E : VectorEnsemble P d) (hγ : 0 < γ) (hT : 0 < T)
    (hσ : σ ^ 2 = 2 * γ * T) (hlam : 0 < lam) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (f : (Fin d → ℝ) →ᵇ ℝ) :
    Tendsto (fun t => ∫ ω, f (E.overdampedPosition γ σ F t ω) ∂P) atTop
      (𝓝 (∫ x, f x ∂positionGibbs T U)) := by
  have hP := E.isProbabilityMeasure
  have hZ := integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc
  have hπ := isProbabilityMeasure_positionGibbs hZ
  set π := positionGibbs T U with hπdef
  have hXm : ∀ t : ℝ, AEMeasurable (E.overdampedPosition γ σ F (max t 0)) P := fun t =>
    E.aemeasurable_overdampedPosition γ σ hF (le_max_right _ _)
  let μs : ℝ → ProbabilityMeasure (Fin d → ℝ) := fun t =>
    ⟨P.map (E.overdampedPosition γ σ F (max t 0)),
      (Measure.isProbabilityMeasure_map_iff (hXm t)).2 inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 ⟨π, hπ⟩) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g ⟨M, hM⟩ ⟨Lg, hg⟩ => ?_
    have hgE : ∀ x y, |g x - g y| ≤ Lg * ‖toLp 2 (x - y)‖ := by
      intro x y
      rw [← Real.dist_eq]
      refine (hg.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left ?_ Lg.2)
      rw [dist_eq_norm]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        PiLp.norm_apply_le (toLp 2 (x - y)) i
    -- the equilibrium motion with the same noise, on a larger space
    set ν := Measure.pi fun _ : Fin d => gaussianReal 0 1
    set E' := E.withGaussianVelocity π 0
    let Q := (π.prod ν).prod P
    have h0 : HasLaw E'.initialPosition π Q :=
      ((measurePreserving_fst (μ := π) (ν := ν)).comp (measurePreserving_fst (ν := P))).hasLaw
    have hsnd : MeasurePreserving Prod.snd Q P := measurePreserving_snd
    have hgb : ∀ x, ‖g x‖ ≤ ‖g 0‖ + M := by
      intro x
      have h1 := hM x 0
      rw [dist_eq_norm] at h1
      linarith [norm_le_insert' (g x) (g 0)]
    have hgX : ∀ t : ℝ, Integrable
        (fun ω => g (E.overdampedPosition γ σ F (max t 0) ω.2)) Q := fun t =>
      Integrable.of_bound (hg.continuous.measurable.comp_aemeasurable
        ((hXm t).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving)).aestronglyMeasurable
        _ (ae_of_all _ fun _ => hgb _)
    have hY : ∀ t : ℝ, HasLaw (E'.overdampedPosition γ σ F (max t 0)) π Q := fun t =>
      E'.hasLaw_overdampedPosition_of_hasLaw_gibbs (F := F) hγ hT hσ hU hF hFU hZ h0
        (le_max_right _ _)
    have hgY : ∀ t : ℝ, Integrable (fun ω => g (E'.overdampedPosition γ σ F (max t 0) ω)) Q :=
      fun t => Integrable.of_bound (hg.continuous.measurable.comp_aemeasurable
        (hY t).aemeasurable).aestronglyMeasurable _ (ae_of_all _ fun _ => hgb _)
    have hdiff : Tendsto (fun t => ∫ ω, g (E.overdampedPosition γ σ F (max t 0) ω.2)
        - g (E'.overdampedPosition γ σ F (max t 0) ω) ∂Q) atTop (𝓝 (∫ _, (0 : ℝ) ∂Q)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (Eventually.of_forall fun t => ((hgX t).sub (hgY t)).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ fun ω => ?_) (integrable_const M)
        (ae_of_all _ fun ω => ?_)
      · rw [← dist_eq_norm]
        exact hM _ _
      · have hexp : Tendsto (fun t : ℝ => (Lg : ℝ) * (Real.exp (-(lam / γ) * max t 0)
            * ‖toLp 2 (E.initialPosition ω.2 - ω.1.1)‖)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => -(lam / γ) * max t 0) atTop atBot :=
            (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id).const_mul_atTop_of_neg
              (neg_neg_of_pos (div_pos hlam hγ))
          simpa using ((Real.tendsto_exp_atBot.comp h1).mul_const
            ‖toLp 2 (E.initialPosition ω.2 - ω.1.1)‖).const_mul (Lg : ℝ)
        refine squeeze_zero_norm (fun t => ?_) hexp
        exact (hgE _ _).trans (mul_le_mul_of_nonneg_left
          (E'.norm_overdampedPosition_sub_le hγ hF hc (le_max_right t 0)
            (E.initialPosition ω.2) ω) Lg.2)
    rw [integral_zero] at hdiff
    have h := hdiff.add_const (∫ x, g x ∂π)
    rw [zero_add] at h
    refine h.congr fun t => ?_
    have h1 : ∫ ω, g (E'.overdampedPosition γ σ F (max t 0) ω) ∂Q = ∫ x, g x ∂π :=
      (hY t).integral_comp hg.continuous.aestronglyMeasurable
    have h2 : ∫ ω, g (E.overdampedPosition γ σ F (max t 0) ω.2) ∂Q
        = ∫ x, g x ∂P.map (E.overdampedPosition γ σ F (max t 0)) := by
      rw [integral_map (hXm t) hg.continuous.aestronglyMeasurable]
      exact hsnd.hasLaw.integral_comp
        (f := fun ω => g (E.overdampedPosition γ σ F (max t 0) ω))
        (hg.continuous.measurable.comp_aemeasurable (hXm t)).aestronglyMeasurable
    rw [integral_sub (hgX t) (hgY t), h1, h2, sub_add_cancel]
    rfl
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change ∫ x, f x ∂P.map (E.overdampedPosition γ σ F (max t 0)) = _
  rw [max_eq_left ht]
  exact integral_map (E.aemeasurable_overdampedPosition γ σ hF ht)
    f.continuous.aestronglyMeasurable

/-- **The Boltzmann distribution is the only stationary distribution**: if the position has the
same distribution `μ` at all times, then `μ ∝ e^{-U/T}`. No moments of `μ` are assumed. -/
theorem eq_positionGibbs_of_stationary (E : VectorEnsemble P d) (hγ : 0 < γ) (hT : 0 < T)
    (hσ : σ ^ 2 = 2 * γ * T) (hlam : 0 < lam) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    {μ : Measure (Fin d → ℝ)}
    (hstat : ∀ t, 0 ≤ t → HasLaw (E.overdampedPosition γ σ F t) μ P) :
    μ = positionGibbs T U := by
  have hP := E.isProbabilityMeasure
  have hπ := isProbabilityMeasure_positionGibbs
    (integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc)
  have hμ : IsProbabilityMeasure μ := by
    rw [← (hstat 0 le_rfl).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hstat 0 le_rfl).aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (E.tendsto_integral_overdampedPosition hγ hT hσ hlam hU hF hFU hc f)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((hstat t ht).integral_comp f.continuous.aestronglyMeasurable).symm

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
