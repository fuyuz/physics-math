module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.InvarianceStrongFriction

/-!
# The overdamped harmonic oscillator

A Brownian particle with strong friction in the force field `F = -kx`, the Ornstein–Uhlenbeck
process of the position. Each component is Gaussian with mean `e^{-kt/γ} a` and variance
`σ²/(2γk) (1 - e^{-2kt/γ})`, so it relaxes in the time `γ/k`. With `σ² = 2γT` the Boltzmann
distribution is the Gaussian of variance `T/k`, and equipartition `⟨x_i²⟩ = T/k` holds.

## Physical assumptions
The Langevin equation in the limit of strong friction and the isotropic random force
(`Postulates.lean`), with the potential `U = k|x|²/2`, `k > 0`.

## Main results
- `VectorEnsemble.overdampedPosition_harmonic_apply`: the solution
- `VectorEnsemble.hasLaw_overdampedPosition_harmonic`: the Gaussian law
- `positionGibbs_harmonic`: the Boltzmann distribution is Gaussian
- `VectorEnsemble.integral_sq_overdampedPosition_harmonic`: equipartition

## References
- G. E. Uhlenbeck, L. S. Ornstein, *On the theory of the Brownian motion*, Phys. Rev. **36**, 823
  (1930)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set PhysicsMath.Mathematics
open scoped NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {T k γ σ t : ℝ}

/-- The potential `U = k|x|²/2` of an isotropic harmonic oscillator, in Cartesian components. (For
vectors in a Hilbert space see `harmonicPotential` in `OnsagerMachlup`.) -/
noncomputable def springPotential (k : ℝ) (x : Fin d → ℝ) : ℝ :=
  k / 2 * ∑ i, x i ^ 2

theorem contDiff_springPotential (k : ℝ) : ContDiff ℝ 1 (springPotential (d := d) k) :=
  contDiff_const.mul (ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff).pow 2)

/-- The force of the harmonic potential is `-kx`. -/
theorem neg_fderiv_springPotential (k : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    (-k • x) i = -fderiv ℝ (springPotential k) x (Pi.single i 1) := by
  have h2 : ∀ j ∈ Finset.univ, HasFDerivAt (fun x : Fin d → ℝ => x j ^ 2)
      ((2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
    intro j _
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt
      (x := x)).pow 2
    simpa using this
  have h3 := (HasFDerivAt.fun_sum h2).const_mul (k / 2)
  rw [show springPotential k = fun y : Fin d → ℝ => k / 2 * ∑ j, y j ^ 2 from rfl, h3.fderiv]
  simp [Pi.single_apply]
  ring

/-- **The Boltzmann distribution of the harmonic oscillator** is Gaussian with independent
components of variance `T/k`, and `e^{-U/T}` is integrable. -/
theorem positionGibbs_harmonic (hT : 0 < T) (hk : 0 < k) :
    Integrable (boltzmannWeight T (springPotential (d := d) k))
      ∧ positionGibbs T (springPotential (d := d) k)
        = Measure.pi fun _ => gaussianReal 0 (T / k).toNNReal := by
  have hv : (T / k).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (div_pos hT hk)).ne'
  have hvr : (((T / k).toNNReal : ℝ≥0) : ℝ) = T / k := Real.coe_toNNReal _ (div_pos hT hk).le
  set N := (√(2 * π * (T / k)))⁻¹ with hN
  have hN0 : 0 < N := by
    have := div_pos hT hk
    positivity
  have hprod : ∀ x : Fin d → ℝ, ∏ i, gaussianPDFReal 0 (T / k).toNNReal (x i)
      = N ^ d * boltzmannWeight T (springPotential k) x := by
    intro x
    simp only [gaussianPDFReal, hvr, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← hN, boltzmannWeight, springPotential]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hk.ne'
    have := hT.ne'
    field_simp
  have hint : Integrable (boltzmannWeight T (springPotential (d := d) k)) := by
    have h : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 (T / k).toNNReal (x i)) :=
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
    simp only [hprod] at h
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (pow_ne_zero d hN0.ne')) _).1 h
  refine ⟨hint, ?_⟩
  have h1 : ∫ x : Fin d → ℝ, N ^ d * boltzmannWeight T (springPotential k) x = 1 := by
    simp only [← hprod]
    rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun _ : Fin d =>
      gaussianPDFReal 0 (T / k).toNNReal)]
    simp [integral_gaussianPDFReal_eq_one 0 hv]
  rw [integral_const_mul] at h1
  rw [pi_gaussianReal_eq_withDensity hv, positionGibbs, Measure.tilted]
  congr 1
  funext x
  rw [hprod]
  congr 1
  change boltzmannWeight T (springPotential k) x / ∫ y, boltzmannWeight T (springPotential k) y
    = _
  rw [eq_inv_of_mul_eq_one_left h1, div_eq_inv_mul]

namespace VectorEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (E : VectorEnsemble P d)

/-- **The solution**: `X_i(t) = e^{-kt/γ} X_i(0) + (σ/γ) ∫₀ᵗ e^{-k(t-s)/γ} dWᵢ(s)`. -/
theorem overdampedPosition_harmonic_apply (γ σ k : ℝ) (ht : 0 ≤ t) (ω : Ω) (i : Fin d) :
    E.overdampedPosition γ σ (fun x => -k • x) t ω i
      = exp (-(k / γ) * t) * E.initialPosition ω i
        + σ / γ * noiseIntegral (k / γ) (Mathematics.path (E.component i).force ω) t := by
  set κ := k / γ with hκ
  set Y : ℝ → Fin d → ℝ := fun s i => exp (-κ * s) * E.initialPosition ω i
    + σ / γ * dampedSolution κ (fun r => E.noisePath ω r i) s with hY
  have hw : ∀ i, Continuous fun r => E.noisePath ω r i := fun i =>
    (continuous_apply i).comp (E.continuous_noisePath ω)
  have hF : LipschitzWith _ fun x : Fin d → ℝ => -k • x := lipschitzWith_smul (-k)
  have hYc : Continuous Y := continuous_pi fun i =>
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).add
      (continuous_const.mul (continuous_dampedSolution (hw i) κ))
  have hsol : IsOverdampedMotion γ σ (fun x => -k • x) (E.noisePath ω) (E.initialPosition ω) Y := by
    refine ⟨hYc.continuousOn, fun s _ => ?_⟩
    have hint : IntervalIntegrable (fun r => γ⁻¹ • -k • Y r) volume 0 s :=
      (Continuous.intervalIntegrable ((hYc.const_smul (-k)).const_smul γ⁻¹) _ _)
    funext j
    have hexp : κ * ∫ r in 0..s, exp (-κ * r) = 1 - exp (-κ * s) := by
      have h : ∀ r, HasDerivAt (fun r => -exp (-κ * r)) (κ * exp (-κ * r)) r := fun r => by
        have := (((hasDerivAt_id r).const_mul (-κ)).exp).fun_neg
        refine this.congr_deriv ?_
        simp only [id]
        ring
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => h r) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_zero, exp_zero]
      ring
    have hcomp : (∫ r in 0..s, γ⁻¹ • -k • Y r) j = -κ * ∫ r in 0..s, Y r j := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
        |>.intervalIntegral_comp_comm hint
      simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← h, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hκ, div_eq_inv_mul]
      ring
    have hsplit : ∫ r in 0..s, Y r j = E.initialPosition ω j * (∫ r in 0..s, exp (-κ * r))
        + σ / γ * ∫ r in 0..s, dampedSolution κ (fun r => E.noisePath ω r j) r := by
      simp only [hY]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable
          (continuous_const.fun_mul (continuous_dampedSolution (hw j) κ)) _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mul_comm]
    rw [Pi.add_apply, Pi.add_apply, hcomp, hsplit, Pi.smul_apply, smul_eq_mul]
    have h1 := dampedSolution_isSolution (hw j) κ s
    simp only [hY]
    linear_combination σ / γ * h1 + E.initialPosition ω j * hexp
  have h := hsol.eq_solution hF (E.continuous_noisePath ω) ht
  change BrownianMotion.overdampedPosition γ σ (fun x => -k • x) (E.initialPosition ω)
    (E.noisePath ω) t i = _
  rw [← h, noiseIntegral_eq]
  rfl

/-- **The Gaussian law**: for a particle that starts at `a`, each component of the position has the
mean `e^{-kt/γ} aᵢ` and the variance `σ²/(2γk) (1 - e^{-2kt/γ})`. -/
theorem hasLaw_overdampedPosition_harmonic (hγ : 0 < γ) (hk : 0 < k) (ht : 0 ≤ t)
    {a : Fin d → ℝ} (ha : E.initialPosition =ᵐ[P] fun _ => a) (i : Fin d) :
    HasLaw (fun ω => E.overdampedPosition γ σ (fun x => -k • x) t ω i)
      (gaussianReal (exp (-(k / γ) * t) * a i)
        (σ ^ 2 / (2 * γ * k) * (1 - exp (-(2 * (k / γ)) * t))).toNNReal) P := by
  have h := (E.component i).hasLaw_noiseIntegral (div_pos hk hγ).ne' ht
  have h1 := gaussianReal_const_add (gaussianReal_const_mul h (σ / γ)) (exp (-(k / γ) * t) * a i)
  have h0 : 0 ≤ (1 - exp (-(2 * (k / γ)) * t)) / (2 * (k / γ)) := by
    have hκ := div_pos hk hγ
    refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) (by positivity)
    nlinarith
  rw [mul_zero, zero_add] at h1
  have hvar : (NNReal.mk ((σ / γ) ^ 2) (sq_nonneg _))
        * ((1 - exp (-(2 * (k / γ)) * t)) / (2 * (k / γ))).toNNReal
      = (σ ^ 2 / (2 * γ * k) * (1 - exp (-(2 * (k / γ)) * t))).toNNReal := by
    refine NNReal.eq ?_
    have h2 : σ ^ 2 / (2 * γ * k) * (1 - exp (-(2 * (k / γ)) * t))
        = (σ / γ) ^ 2 * ((1 - exp (-(2 * (k / γ)) * t)) / (2 * (k / γ))) := by
      have := hγ.ne'
      have := hk.ne'
      field_simp
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h0, h2,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) h0), NNReal.coe_mk]
  rw [hvar] at h1
  refine h1.congr ?_
  filter_upwards [ha] with ω hω
  rw [E.overdampedPosition_harmonic_apply γ σ k ht, hω]

/-- **Equipartition**: with `σ² = 2γT`, a particle whose position starts in equilibrium has
`⟨x_i(t)²⟩ = T/k` for all `t ≥ 0`. -/
theorem integral_sq_overdampedPosition_harmonic (hγ : 0 < γ) (hk : 0 < k) (hT : 0 < T)
    (hσ : σ ^ 2 = 2 * γ * T)
    (h0 : HasLaw E.initialPosition (positionGibbs T (springPotential k)) P) (ht : 0 ≤ t)
    (i : Fin d) :
    ∫ ω, E.overdampedPosition γ σ (fun x => -k • x) t ω i ^ 2 ∂P = T / k := by
  obtain ⟨hint, heq⟩ := positionGibbs_harmonic (d := d) hT hk
  have h := E.hasLaw_overdampedPosition_of_hasLaw_gibbs (F := fun x => -k • x) hγ hT hσ
    (contDiff_springPotential k) (lipschitzWith_smul (-k)) (neg_fderiv_springPotential k)
    hint h0 ht
  rw [heq] at h
  have hi : HasLaw (fun ω => E.overdampedPosition γ σ (fun x => -k • x) t ω i)
      (gaussianReal 0 (T / k).toNNReal) P :=
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (T / k).toNNReal) i).hasLaw.comp h
  exact (moments_of_hasLaw_gaussian (div_pos hT hk).le hi).2.2

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
