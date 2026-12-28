module

public import PhysicsMath.Mathematics.WeakFokkerPlanck
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FokkerPlanck
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Basic

/-!
# The Fokker–Planck equation, derived from the Langevin equation

For an ensemble of Brownian particles in a Lipschitz force field the law of the state solves a
Fokker–Planck equation.

- With the velocity (Klein, Kramers), for the law `μ_t` of `(x, v)`:
  `∂ₜμ = -v·∇ₓμ - ∇ᵥ·(μ (F - γv)/m) + (σ²/2m²) Δᵥμ`.
- For strong friction (Smoluchowski), for the law `μ_t` of the position:
  `∂ₜμ = -∇·(μ F/γ) + D Δμ` with `D = σ²/(2γ²)`.

Both hold in the weak sense: `d/dt ∫ φ dμ_t = ∫ 𝓛φ dμ_t` for every `φ` that is `C²` with compact
support. No moments of the initial data are needed. If `μ_t` has a density `p(t, x)` that is `C¹` in
`t` and `C²` in `x`, the equation holds pointwise. In one dimension this is the equation of
`BrownianMotion/FokkerPlanck.lean`, with `F = -V'` and `D = σ²/(2γ²)`.

The strong-friction equation belongs to the overdamped motion, which is the limit of the Langevin
equation for small mass (`StrongFriction.lean`).

## Physical assumptions
The Langevin equation and the isotropic random force (`Postulates.lean`), with a Lipschitz force
field. For the pointwise equations the force field is assumed `C¹`.

Not covered: the existence and regularity of densities, uniqueness of solutions of the equations,
noise that depends on the state, and forces that are not Lipschitz continuous.

## Main definitions
- `kramersGenerator`, `smoluchowskiGenerator`: the operators `𝓛`

## Main results
- `VectorEnsemble.isWeakSolution_kramers`, `.isWeakSolution_smoluchowski`: the weak equations
- `VectorEnsemble.integral_comp_state`, `.integral_comp_overdampedPosition`: their integrated forms
- `VectorEnsemble.hasDerivAt_density_kramers`, `.hasDerivAt_density_smoluchowski`: pointwise
- `VectorEnsemble.hasDerivAt_density_one_dim`: the equation of `FokkerPlanck.lean`

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
- H. Risken, *The Fokker–Planck Equation*, Springer (1989), Ch. 10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {S : Particle}
  {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {γ σ : ℝ}

/-- The directions of the noise in phase space, `(0, σ eⱼ / m)`. -/
noncomputable def kramersNoise (S : Particle) (d : ℕ) (j : Fin d) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (0, (S.noise / S.mass) • Pi.single j 1)

/-- The operator of the Klein–Kramers equation,
`𝓛φ = v·∇ₓφ + (F - γv)/m · ∇ᵥφ + (σ²/2m²) Δᵥφ`. -/
noncomputable def kramersGenerator (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
  secondOrderOperator (langevinDrift S F) (kramersNoise S d) φ

/-- The directions of the noise for strong friction, `σ eⱼ / γ`. -/
noncomputable def smoluchowskiNoise (γ σ : ℝ) (d : ℕ) (j : Fin d) : Fin d → ℝ :=
  (σ / γ) • Pi.single j 1

/-- The operator of the Smoluchowski equation, `𝓛φ = (F/γ)·∇φ + D Δφ` with `D = σ²/(2γ²)`. -/
noncomputable def smoluchowskiGenerator (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  secondOrderOperator (fun x => γ⁻¹ • F x) (smoluchowskiNoise γ σ d) φ

/-- The explicit form of the Smoluchowski operator. -/
theorem smoluchowskiGenerator_eq (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    smoluchowskiGenerator γ σ F φ x = γ⁻¹ * fderiv ℝ φ x (F x)
      + σ ^ 2 / (2 * γ ^ 2)
        * ∑ j, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1) := by
  simp only [smoluchowskiGenerator, secondOrderOperator, smoluchowskiNoise, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The explicit form of the Klein–Kramers operator. -/
theorem kramersGenerator_eq (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    kramersGenerator S F φ z = fderiv ℝ φ z (z.2, 0)
      + fderiv ℝ φ z (0, S.mass⁻¹ • (F z.1 - S.friction • z.2))
      + S.noise ^ 2 / (2 * S.mass ^ 2)
        * ∑ j, fderiv ℝ (fderiv ℝ φ) z (0, Pi.single j 1) (0, Pi.single j 1) := by
  have h1 : langevinDrift S F z = (z.2, 0) + (0, S.mass⁻¹ • (F z.1 - S.friction • z.2)) := by
    simp [langevinDrift]
  have h2 : ∀ j, kramersNoise S d j = (S.noise / S.mass) • (0, Pi.single j 1) := by
    intro j
    simp [kramersNoise]
  simp only [kramersGenerator, secondOrderOperator, h2, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [h1, map_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

namespace VectorEnsemble

variable (E : VectorEnsemble P d)

/-- The state `(x(t), v(t))` as a solution of the equation with additive noise. -/
theorem state_eq_sdeSolution (S : Particle) (F : (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) :
    (fun ω => (E.position S F t ω, E.velocity S F t ω))
      = sdeSolution (langevinDrift S F) (langevinNoise S d) E.force
        (fun ω => (E.initialPosition ω, E.initialVelocity ω)) t :=
  rfl

/-- The position for strong friction as a solution of the equation with additive noise. -/
theorem overdampedPosition_eq_sdeSolution (γ σ : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) :
    E.overdampedPosition γ σ F t = sdeSolution (fun x => γ⁻¹ • F x)
      ((σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) E.force E.initialPosition t :=
  rfl

theorem aemeasurable_initialState :
    AEMeasurable (fun ω => (E.initialPosition ω, E.initialVelocity ω)) P :=
  E.aemeasurable_initialPosition.prodMk E.aemeasurable_initialVelocity

theorem indepFun_initialPosition :
    IndepFun E.initialPosition (fun ω t => E.force t ω) P :=
  E.independent.comp measurable_fst measurable_id

theorem aemeasurable_state (S : Particle) (hF : LipschitzWith K F) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun ω => (E.position S F t ω, E.velocity S F t ω)) P := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  exact E.isRandomForce.isVectorBrownian.aemeasurable_sdeSolution hK' E.aemeasurable_initialState ht

theorem aemeasurable_overdampedPosition (γ σ : ℝ) (hF : LipschitzWith K F) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (E.overdampedPosition γ σ F t) P := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  exact E.isRandomForce.isVectorBrownian.aemeasurable_sdeSolution
    (L := (σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) hK' E.aemeasurable_initialPosition ht

/-- **The weak Klein–Kramers equation**, integrated:
`E φ(x_t, v_t) = E φ(x_0, v_0) + ∫₀ᵗ E (𝓛φ)(x_s, v_s) ds`. -/
theorem integral_comp_state (S : Particle) (hF : LipschitzWith K F)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ω, φ (E.position S F t ω, E.velocity S F t ω) ∂P
      = (∫ ω, φ (E.initialPosition ω, E.initialVelocity ω) ∂P)
        + ∫ s in 0..t, ∫ ω, kramersGenerator S F φ (E.position S F s ω, E.velocity S F s ω) ∂P := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  have h := E.isRandomForce.isVectorBrownian.integral_comp_sdeSolution (L := langevinNoise S d) hK'
    E.aemeasurable_initialState E.independent hφ hφc ht
  exact h

/-- **The weak Smoluchowski equation**, integrated:
`E φ(X_t) = E φ(X_0) + ∫₀ᵗ E (𝓛φ)(X_s) ds`. -/
theorem integral_comp_overdampedPosition (γ σ : ℝ) (hF : LipschitzWith K F)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, φ (E.overdampedPosition γ σ F t ω) ∂P
      = (∫ ω, φ (E.initialPosition ω) ∂P)
        + ∫ s in 0..t, ∫ ω, smoluchowskiGenerator γ σ F φ (E.overdampedPosition γ σ F s ω) ∂P := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  have h := E.isRandomForce.isVectorBrownian.integral_comp_sdeSolution
    (L := (σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) hK' E.aemeasurable_initialPosition
    E.indepFun_initialPosition hφ hφc ht
  exact h

/-- **The Klein–Kramers equation** for the law of position and velocity, in the weak sense. -/
theorem isWeakSolution_kramers (S : Particle) (hF : LipschitzWith K F) :
    IsWeakSolution (langevinDrift S F) (kramersNoise S d)
      (fun t => P.map fun ω => (E.position S F t ω, E.velocity S F t ω)) := by
  intro φ hφ hφc t ht
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
  have hd := E.isRandomForce.isVectorBrownian.hasDerivAt_integral_comp_sdeSolution
    (L := langevinNoise S d) hK' E.aemeasurable_initialState E.independent hφ hφc ht
  have hmap : ∀ s, 0 ≤ s → ∀ f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, Continuous f →
      ∫ z, f z ∂(P.map fun ω => (E.position S F s ω, E.velocity S F s ω))
        = ∫ ω, f (E.position S F s ω, E.velocity S F s ω) ∂P := fun s hs f hf =>
    integral_map (E.aemeasurable_state S hF hs) hf.aestronglyMeasurable
  have hc : Continuous (kramersGenerator S F φ) := by
    have h := continuous_noiseGenerator (L := langevinNoise S d) hK'.continuous hφ
    exact h
  change HasDerivAt _ (∫ y, kramersGenerator S F φ y
    ∂(P.map fun ω => (E.position S F t ω, E.velocity S F t ω))) t
  rw [hmap t ht.le _ hc]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hmap s hs.le _ hφ.continuous

/-- **The Smoluchowski equation** for the law of the position, in the weak sense. -/
theorem isWeakSolution_smoluchowski (γ σ : ℝ) (hF : LipschitzWith K F) :
    IsWeakSolution (fun x => γ⁻¹ • F x) (smoluchowskiNoise γ σ d)
      (fun t => P.map (E.overdampedPosition γ σ F t)) := by
  intro φ hφ hφc t ht
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_overdampedDrift γ hF
  have hd := E.isRandomForce.isVectorBrownian.hasDerivAt_integral_comp_sdeSolution
    (L := (σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) hK' E.aemeasurable_initialPosition
    E.indepFun_initialPosition hφ hφc ht
  have hmap : ∀ s, 0 ≤ s → ∀ f : (Fin d → ℝ) → ℝ, Continuous f →
      ∫ x, f x ∂(P.map (E.overdampedPosition γ σ F s))
        = ∫ ω, f (E.overdampedPosition γ σ F s ω) ∂P := fun s hs f hf =>
    integral_map (E.aemeasurable_overdampedPosition γ σ hF hs) hf.aestronglyMeasurable
  have hc : Continuous (smoluchowskiGenerator γ σ F φ) := by
    have h := continuous_noiseGenerator (L := (σ / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))
      hK'.continuous hφ
    exact h
  change HasDerivAt _ (∫ y, smoluchowskiGenerator γ σ F φ y
    ∂(P.map (E.overdampedPosition γ σ F t))) t
  rw [hmap t ht.le _ hc]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hmap s hs.le _ hφ.continuous

/-! ### Regular densities -/

/-- The divergence of the Langevin field in phase space is `-dγ/m`: friction contracts the
volume. -/
theorem trace_fderiv_langevinDrift (S : Particle) (hF : Differentiable ℝ F)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    LinearMap.trace ℝ _ (fderiv ℝ (langevinDrift S F) z).toLinearMap
      = -(d * (S.friction / S.mass)) := by
  set A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fderiv ℝ F z.1 with hA
  have hd : HasFDerivAt (langevinDrift S F)
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
        (S.mass⁻¹ • (A.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
          - S.friction • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))) z := by
    have h1 : HasFDerivAt (fun z : (Fin d → ℝ) × (Fin d → ℝ) => F z.1)
        (A.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))) z :=
      (hF z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
      ((h1.sub ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul S.friction)).const_smul S.mass⁻¹)
  have hsplit : ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
        (S.mass⁻¹ • (A.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
          - S.friction • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))).toLinearMap
      = (LinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ)) ∘ₗ (LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))
        + S.mass⁻¹ • ((LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)
            ∘ₗ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
          ∘ₗ LinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
        - (S.friction / S.mass) • (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)
          ∘ₗ LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) := by
    refine LinearMap.ext fun w => Prod.ext ?_ ?_
    · simp
    · simp [smul_sub, smul_smul, div_eq_inv_mul]
  have h1 : LinearMap.trace ℝ ((Fin d → ℝ) × (Fin d → ℝ))
      ((LinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ))
        ∘ₗ (LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have : LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)
        ∘ₗ LinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ) = 0 :=
      LinearMap.ext fun _ => by simp
    rw [this, map_zero]
  have h2 : LinearMap.trace ℝ ((Fin d → ℝ) × (Fin d → ℝ))
      ((LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ) ∘ₗ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        ∘ₗ LinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have : LinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)
        ∘ₗ (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)
          ∘ₗ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = 0 :=
      LinearMap.ext fun _ => by simp
    rw [this, map_zero]
  have h3 : LinearMap.trace ℝ ((Fin d → ℝ) × (Fin d → ℝ))
      (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)
        ∘ₗ LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) = d := by
    rw [LinearMap.trace_comp_comm']
    have : LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)
        ∘ₗ LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ) = LinearMap.id :=
      LinearMap.ext fun _ => by simp
    rw [this, LinearMap.trace_id, Module.finrank_fin_fun]
  rw [hd.fderiv]
  refine (congrArg _ hsplit).trans ?_
  rw [map_sub, map_add, map_smul, map_smul, h1, h2, h3]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_sub]
  ring

theorem contDiff_langevinDrift (S : Particle) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (langevinDrift S F) := by
  unfold langevinDrift
  exact contDiff_snd.prodMk (((hF.comp contDiff_fst).sub
    (contDiff_snd.const_smul S.friction)).const_smul S.mass⁻¹)

/-- **The Klein–Kramers equation, pointwise.** If the law of `(x, v)` has a density `p(t, x, v)`
that is `C¹` in `t` and `C²` in `(x, v)`, and the force field is `C¹`, then
`∂ₜp = -v·∇ₓp - ∑ᵢ ∂_{vᵢ}(p (Fᵢ - γvᵢ)/m) + (σ²/2m²) Δᵥp`. -/
theorem hasDerivAt_density_kramers (S : Particle) (hF : LipschitzWith K F) (hF1 : ContDiff ℝ 1 F)
    {p p' : ℝ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hdens : ∀ t, 0 < t → P.map (fun ω => (E.position S F t ω, E.velocity S F t ω))
      = volume.withDensity fun z => ENNReal.ofReal (p t z))
    (hp0 : ∀ t, 0 < t → ∀ z, 0 ≤ p t z) (hp2 : ∀ t, 0 < t → ContDiff ℝ 2 (p t))
    (hpt : ∀ t, 0 < t → ∀ z, HasDerivAt (fun s => p s z) (p' t z) t)
    (hp' : ContinuousOn (Function.uncurry p') (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasDerivAt (fun s => p s z) (-fderiv ℝ (p t) z (z.2, 0)
      - (∑ i, fderiv ℝ (fun z => p t z * ((F z.1 i - S.friction * z.2 i) / S.mass)) z
          (0, Pi.single i 1))
      + S.noise ^ 2 / (2 * S.mass ^ 2)
        * ∑ j, fderiv ℝ (fderiv ℝ (p t)) z (0, Pi.single j 1) (0, Pi.single j 1)) t := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h := (E.isWeakSolution_kramers S hF).hasDerivAt_density volume
    (contDiff_langevinDrift S hF1) hdens hp0 hp2 hpt hp' ht z
  refine h.congr_deriv ?_
  have hm := S.mass_pos.ne'
  have hFd : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hpd : Differentiable ℝ (p t) := (hp2 t ht).differentiable two_ne_zero
  -- the divergence of the force term
  have hterm : ∀ i, fderiv ℝ (fun z => p t z * ((F z.1 i - S.friction * z.2 i) / S.mass)) z
        (0, Pi.single i 1)
      = fderiv ℝ (p t) z (0, Pi.single i 1) * ((F z.1 i - S.friction * z.2 i) / S.mass)
        - p t z * (S.friction / S.mass) := by
    intro i
    have h1 : HasFDerivAt (fun z : (Fin d → ℝ) × (Fin d → ℝ) => F z.1 i)
        ((ContinuousLinearMap.proj i).comp ((fderiv ℝ F z.1).comp
          (ContinuousLinearMap.fst ℝ _ _))) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp z
        ((hFd z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
    have h2 : HasFDerivAt (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp z
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    have h3 := (hpd z).hasFDerivAt.mul ((h1.sub (h2.const_mul S.friction)).mul_const S.mass⁻¹)
    simp only [div_eq_mul_inv]
    rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) => p t z * ((F z.1 i - S.friction * z.2 i)
        * S.mass⁻¹)) = p t * fun y => ((fun z : (Fin d → ℝ) × (Fin d → ℝ) => F z.1 i)
          - fun y : (Fin d → ℝ) × (Fin d → ℝ) => S.friction * y.2 i) y * S.mass⁻¹ from rfl,
            h3.fderiv]
    simp
    ring
  have hsum : ∑ i, fderiv ℝ (p t) z (0, Pi.single i 1) * ((F z.1 i - S.friction * z.2 i) / S.mass)
      = fderiv ℝ (p t) z (0, S.mass⁻¹ • (F z.1 - S.friction • z.2)) := by
    have h1 : ((0 : Fin d → ℝ), S.mass⁻¹ • (F z.1 - S.friction • z.2))
        = ∑ i, ((F z.1 i - S.friction * z.2 i) / S.mass)
          • ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum, Prod.smul_snd]
        conv_lhs => rw [pi_eq_sum_univ' (S.mass⁻¹ • (F z.1 - S.friction • z.2))]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [div_eq_inv_mul]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hdrift : fderiv ℝ (p t) z (langevinDrift S F z) = fderiv ℝ (p t) z (z.2, 0)
      + fderiv ℝ (p t) z (0, S.mass⁻¹ • (F z.1 - S.friction • z.2)) := by
    rw [← map_add]
    congr 1
    simp [langevinDrift]
  have hnoise : ∀ j, kramersNoise S d j = (S.noise / S.mass) • (0, Pi.single j 1) := by
    intro j
    simp [kramersNoise]
  have hsecond : 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ (p t)) z (kramersNoise S d j) (kramersNoise S d j)
      = S.noise ^ 2 / (2 * S.mass ^ 2)
        * ∑ j, fderiv ℝ (fderiv ℝ (p t)) z (0, Pi.single j 1) (0, Pi.single j 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hnoise, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [secondOrderAdjoint, hsecond, hdrift, trace_fderiv_langevinDrift S hFd]
  simp only [hterm, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Smoluchowski equation, pointwise.** If the law of the position has a density `p(t, x)`
that is `C¹` in `t` and `C²` in `x`, and the force field is `C¹`, then
`∂ₜp = -∇·(pF/γ) + D Δp` with `D = σ²/(2γ²)`. -/
theorem hasDerivAt_density_smoluchowski (γ σ : ℝ) (hF : LipschitzWith K F) (hF1 : ContDiff ℝ 1 F)
    {p p' : ℝ → (Fin d → ℝ) → ℝ}
    (hdens : ∀ t, 0 < t → P.map (E.overdampedPosition γ σ F t)
      = volume.withDensity fun x => ENNReal.ofReal (p t x))
    (hp0 : ∀ t, 0 < t → ∀ x, 0 ≤ p t x) (hp2 : ∀ t, 0 < t → ContDiff ℝ 2 (p t))
    (hpt : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => p s x) (p' t x) t)
    (hp' : ContinuousOn (Function.uncurry p') (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) :
    HasDerivAt (fun s => p s x)
      (-(γ⁻¹ * ∑ i, fderiv ℝ (fun y => p t y * F y i) x (Pi.single i 1))
        + σ ^ 2 / (2 * γ ^ 2)
          * ∑ j, fderiv ℝ (fderiv ℝ (p t)) x (Pi.single j 1) (Pi.single j 1)) t := by
  have h := (E.isWeakSolution_smoluchowski γ σ hF).hasDerivAt_density volume
    (show ContDiff ℝ 1 fun x => γ⁻¹ • F x from hF1.const_smul γ⁻¹) hdens hp0 hp2 hpt hp' ht x
  refine h.congr_deriv ?_
  have hFd : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hpd : Differentiable ℝ (p t) := (hp2 t ht).differentiable two_ne_zero
  set A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ := fderiv ℝ F x with hA
  have hterm : ∀ i, fderiv ℝ (fun y => p t y * F y i) x (Pi.single i 1)
      = fderiv ℝ (p t) x (Pi.single i 1) * F x i + p t x * A (Pi.single i 1) i := by
    intro i
    have h1 : HasFDerivAt (fun y => F y i) ((ContinuousLinearMap.proj i).comp A) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp x
        (hFd x).hasFDerivAt
    have h2 := (hpd x).hasFDerivAt.mul h1
    rw [show (fun y => p t y * F y i) = p t * fun y => F y i from rfl, h2.fderiv]
    simp [mul_comm, add_comm]
  have hsum : ∑ i, fderiv ℝ (p t) x (Pi.single i 1) * F x i = fderiv ℝ (p t) x (F x) := by
    conv_rhs => rw [pi_eq_sum_univ' (F x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have htrace : LinearMap.trace ℝ _ (fderiv ℝ (fun x => γ⁻¹ • F x) x).toLinearMap
      = γ⁻¹ * ∑ i, A (Pi.single i 1) i := by
    have h1 : fderiv ℝ (fun x => γ⁻¹ • F x) x = γ⁻¹ • A :=
      ((hFd x).hasFDerivAt.const_smul γ⁻¹).fderiv
    rw [h1, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d)), Matrix.trace]
    congr 1
  have hsecond : 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ (p t)) x (smoluchowskiNoise γ σ d j)
        (smoluchowskiNoise γ σ d j)
      = σ ^ 2 / (2 * γ ^ 2)
        * ∑ j, fderiv ℝ (fderiv ℝ (p t)) x (Pi.single j 1) (Pi.single j 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smoluchowskiNoise, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [secondOrderAdjoint, hsecond, htrace]
  simp only [hterm, Finset.sum_add_distrib, hsum, ← Finset.mul_sum, map_smul, smul_eq_mul]
  ring

/-- **The link with the one-dimensional equation** of `BrownianMotion/FokkerPlanck.lean`: in `d = 1`
with the force `F = -V'`, a regular density of the position solves `∂ₜp = -∂ₓJ` with the current
`J = -(p V'/γ + D ∂ₓp)` and `D = σ²/(2γ²)`. -/
theorem hasDerivAt_density_one_dim (E : VectorEnsemble P 1) (γ σ : ℝ) {V : ℝ → ℝ}
    {F : (Fin 1 → ℝ) → Fin 1 → ℝ} (hFV : ∀ x i, F x i = -deriv V (x 0)) (hF : LipschitzWith K F)
    (hV : ContDiff ℝ 2 V) {p p' : ℝ → (Fin 1 → ℝ) → ℝ}
    (hdens : ∀ t, 0 < t → P.map (E.overdampedPosition γ σ F t)
      = volume.withDensity fun x => ENNReal.ofReal (p t x))
    (hp0 : ∀ t, 0 < t → ∀ x, 0 ≤ p t x) (hp2 : ∀ t, 0 < t → ContDiff ℝ 2 (p t))
    (hpt : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => p s x) (p' t x) t)
    (hp' : ContinuousOn (Function.uncurry p') (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => p s fun _ => y)
      (-deriv (probabilityCurrent γ (σ ^ 2 / (2 * γ ^ 2)) V fun y => p t fun _ => y) y) t := by
  have hF1 : ContDiff ℝ 1 F := by
    have hV' : ContDiff ℝ 1 (deriv V) :=
      (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) V by simpa [one_add_one_eq_two])).2.2
    refine contDiff_pi.2 fun i => ?_
    simp only [hFV]
    exact (hV'.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff).neg
  refine (E.hasDerivAt_density_smoluchowski γ σ hF hF1 hdens hp0 hp2 hpt hp' ht
    fun _ => y).congr_deriv ?_
  set ι : ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ with hι
  have hsingle : (Pi.single 0 1 : Fin 1 → ℝ) = ι 1 := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [hι]
  -- derivatives along the line
  have hline : ∀ (f : (Fin 1 → ℝ) → ℝ), Differentiable ℝ f → ∀ z,
      HasDerivAt (fun y => f fun _ => y) (fderiv ℝ f (fun _ => z) (ι 1)) z := by
    intro f hf z
    have h1 : HasDerivAt (fun y => ι y) (ι 1) z := by
      simpa using ι.hasFDerivAt.hasDerivAt
    exact (hf _).hasFDerivAt.comp_hasDerivAt z h1
  have hp1 : ContDiff ℝ 1 (fderiv ℝ (p t)) := (hp2 t ht).fderiv_right (by norm_num)
  have hpd : Differentiable ℝ (p t) := (hp2 t ht).differentiable two_ne_zero
  set q : ℝ → ℝ := fun y => p t fun _ => y with hq
  set q' : ℝ → ℝ := fun z => fderiv ℝ (p t) (fun _ => z) (ι 1) with hq'
  have h1 : deriv q = q' := funext fun z => (hline _ hpd z).deriv
  have h2 : HasDerivAt q' (fderiv ℝ (fderiv ℝ (p t)) (fun _ => y) (ι 1) (ι 1)) y := by
    have hd : Differentiable ℝ fun x => fderiv ℝ (p t) x (ι 1) :=
      (hp1.differentiable one_ne_zero).clm_apply (differentiable_const _)
    refine (hline _ hd y).congr_deriv ?_
    rw [fderiv_clm_apply (hp1.differentiable one_ne_zero _) (differentiableAt_const _)]
    simp
  have hVd' : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have h3 : HasDerivAt (fun y => q y * -deriv V y)
      (fderiv ℝ (fun x => p t x * F x 0) (fun _ => y) (ι 1)) y := by
    have hd : Differentiable ℝ fun x => p t x * F x 0 :=
      hpd.mul ((differentiable_apply 0).comp (hF1.differentiable one_ne_zero))
    have := hline _ hd y
    simp only [hFV] at this ⊢
    exact this
  have h4 : HasDerivAt (probabilityCurrent γ (σ ^ 2 / (2 * γ ^ 2)) V q)
      (-(-(fderiv ℝ (fun x => p t x * F x 0) (fun _ => y) (ι 1)) / γ
        + σ ^ 2 / (2 * γ ^ 2) * fderiv ℝ (fderiv ℝ (p t)) (fun _ => y) (ι 1) (ι 1))) y := by
    have h5 := ((h3.neg.div_const γ).add (h2.const_mul (σ ^ 2 / (2 * γ ^ 2)))).neg
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp only [probabilityCurrent, h1, Pi.neg_apply, Pi.add_apply]
    ring
  rw [h4.deriv]
  simp only [Fin.sum_univ_one, hsingle]
  ring

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
