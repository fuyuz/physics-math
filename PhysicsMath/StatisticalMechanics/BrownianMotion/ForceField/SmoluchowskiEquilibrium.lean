module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.Mathematics.WeaklyHarmonic
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.FokkerPlanck

/-!
# The equilibrium distribution of the positions

At strong friction the positions diffuse. The Boltzmann weight `e^(-U/T)` is stationary for this
diffusion exactly if `σ² = 2γT`.

## Physical assumptions
Those of `FokkerPlanck.lean`; the force is `-∇U` and the temperature `T` (with `k_B = 1`) is
positive.

## Main results
- `integral_smoluchowskiGenerator_boltzmann`
- `integral_smoluchowskiGenerator_boltzmann_eq_zero_iff`

## References
- H. Risken, *The Fokker–Planck Equation*, 2nd ed., §6.1
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {T γ σ : ℝ}

/-- The Boltzmann weight of the positions, `e^{-U(x)/T}`, not normalised. -/
noncomputable def boltzmannWeight (T : ℝ) (U : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-U x / T)

/-- The Boltzmann weight in phase space, `e^{-(m|v|²/2 + U(x))/T}`, not normalised. -/
noncomputable def phaseSpaceWeight (S : Particle) (T : ℝ) (U : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  Real.exp (-(S.mass * (∑ i, z.2 i ^ 2) / 2 + U z.1) / T)

theorem contDiff_boltzmannWeight (T : ℝ) (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (boltzmannWeight T U) :=
  (hU.neg.div_const T).exp

theorem fderiv_boltzmannWeight (T : ℝ) (hU : ContDiff ℝ 1 U) (x u : Fin d → ℝ) :
    fderiv ℝ (boltzmannWeight T U) x u = -(boltzmannWeight T U x * fderiv ℝ U x u / T) := by
  have h : HasFDerivAt (fun x => -U x / T) (T⁻¹ • -fderiv ℝ U x) x := by
    simp only [div_eq_inv_mul]
    exact ((hU.differentiable one_ne_zero x).hasFDerivAt.neg).const_mul T⁻¹
  rw [show boltzmannWeight T U = fun x => Real.exp (-U x / T) from rfl, h.exp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul]
  ring

/-- **The weak Smoluchowski operator on the Boltzmann weight**:
`∫ 𝓛φ e^{-U/T} = (D/T - 1/γ) ∫ (∇φ·∇U) e^{-U/T}` with `D = σ²/(2γ²)`. -/
theorem integral_smoluchowskiGenerator_boltzmann (hU : ContDiff ℝ 1 U)
    (hF : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, smoluchowskiGenerator γ σ F φ x * boltzmannWeight T U x
      = (σ ^ 2 / (2 * γ ^ 2) / T - γ⁻¹)
        * ∫ x, (∑ j, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1))
          * boltzmannWeight T U x := by
  set ρ := boltzmannWeight T U with hρ
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_boltzmannWeight T hU
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hDU : ∀ u : Fin d → ℝ, Continuous fun x => fderiv ℝ U x u := fun u =>
    (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdir : ∀ u : Fin d → ℝ, ContDiff ℝ 1 fun x => fderiv ℝ φ x u := fun u =>
    hDφ.clm_apply contDiff_const
  have hdirc : ∀ u : Fin d → ℝ, HasCompactSupport fun x => fderiv ℝ φ x u := fun u =>
    hφc.fderiv_apply ℝ u
  have hH : ∀ (x u : Fin d → ℝ),
      fderiv ℝ (fun x => fderiv ℝ φ x u) x u = fderiv ℝ (fderiv ℝ φ) x u u := by
    intro x u
    rw [fderiv_clm_apply (hDφ.differentiable one_ne_zero x) (differentiableAt_const u)]
    simp
  -- the two integrands
  have i1 : ∀ j : Fin d, Integrable fun x =>
      fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1) * ρ x := fun j =>
    (((hdir _).continuous.mul (hDU _)).mul
      hρ1.continuous).integrable_of_hasCompactSupport ((hdirc _).mul_right.mul_right)
  have i2 : ∀ j : Fin d, Integrable fun x =>
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1) * ρ x := by
    intro j
    refine (Continuous.mul ?_ hρ1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right ?_)
    · exact ((hDφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
        continuous_const
    · have h := (hdirc (Pi.single j 1)).fderiv_apply ℝ (Pi.single j 1)
      simpa only [hH] using h
  -- integration by parts
  have hibp : ∀ j : Fin d, ∫ x, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1) * ρ x
      = T⁻¹ * ∫ x, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1) * ρ x := by
    intro j
    have h := integral_fderiv_mul_eq_neg volume (hdir (Pi.single j 1)) (hdirc _) hρ1
      (Pi.single j 1)
    simp only [hH] at h
    rw [h, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hρ, fderiv_boltzmannWeight T hU]
    ring
  have hforce : ∀ x, fderiv ℝ φ x (F x)
      = -∑ j, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' (F x)]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hF]
    ring
  have hsplit : ∀ x, smoluchowskiGenerator γ σ F φ x * ρ x
      = -γ⁻¹ * ∑ j, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1) * ρ x
        + σ ^ 2 / (2 * γ ^ 2)
          * ∑ j, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1) * ρ x := by
    intro x
    rw [smoluchowskiGenerator_eq, hforce, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hsum : ∫ x, (∑ j, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1)) * ρ x
      = ∑ j, ∫ x, fderiv ℝ φ x (Pi.single j 1) * fderiv ℝ U x (Pi.single j 1) * ρ x := by
    rw [← integral_finsetSum _ fun j _ => i1 j]
    simp only [Finset.sum_mul]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add
    ((integrable_finsetSum _ fun j _ => i1 j).const_mul _)
    ((integrable_finsetSum _ fun j _ => i2 j).const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun j _ => i1 j,
    integral_finsetSum _ fun j _ => i2 j, hsum]
  simp only [hibp, ← Finset.mul_sum]
  ring

/-- **The Einstein relation from equilibrium** (strong friction): for `d ≥ 1` and
`∫ e^{-U/T} < ∞` the Boltzmann distribution is a stationary solution of the Smoluchowski equation
if and only if `σ² = 2γT`. -/
theorem integral_smoluchowskiGenerator_boltzmann_eq_zero_iff [NeZero d] (hU : ContDiff ℝ 1 U)
    (hF : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hT : T ≠ 0) (hγ : γ ≠ 0)
    (hint : Integrable (boltzmannWeight T U)) :
    (∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, smoluchowskiGenerator γ σ F φ x * boltzmannWeight T U x = 0)
      ↔ σ ^ 2 = 2 * γ * T := by
  have hcoef : σ ^ 2 / (2 * γ ^ 2) / T - γ⁻¹ = 0 ↔ σ ^ 2 = 2 * γ * T := by
    have h : σ ^ 2 / (2 * γ ^ 2) / T - γ⁻¹ = (σ ^ 2 - 2 * γ * T) / (2 * γ ^ 2 * T) := by
      field_simp
    rw [h, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hγ)) hT),
      Or.inl⟩
  refine ⟨fun h => ?_, fun h φ hφ hφc => ?_⟩
  · by_contra hne
    have hc : σ ^ 2 / (2 * γ ^ 2) / T - γ⁻¹ ≠ 0 := fun hc => hne (hcoef.1 hc)
    -- the weight would be weakly harmonic
    have h0 : ∫ x, boltzmannWeight T U x = 0 := by
      refine integral_eq_zero_of_weakly_harmonic hint fun φ hφ hφc => ?_
      have h1 := h φ hφ hφc
      rw [integral_smoluchowskiGenerator_boltzmann hU hF hφ hφc] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hc
      -- the operator with `F = 0` and `σ²/(2γ²) = 1`
      have h3 := integral_smoluchowskiGenerator_boltzmann (γ := γ) (σ := 0) (T := T) hU hF hφ hφc
      rw [h2, mul_zero] at h3
      have h4 := integral_smoluchowskiGenerator_boltzmann (γ := γ) (σ := γ) (T := T) hU hF hφ hφc
      rw [h2, mul_zero] at h4
      have hρ1 := contDiff_boltzmannWeight (d := d) T hU
      have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
      have hint' : ∀ s : ℝ, Integrable fun x =>
          smoluchowskiGenerator γ s F φ x * boltzmannWeight T U x := by
        intro s
        have hFc : Continuous F := by
          refine continuous_pi fun i => ?_
          simp only [hF]
          exact ((hU.continuous_fderiv one_ne_zero).clm_apply continuous_const).neg
        have hc1 : Continuous (smoluchowskiGenerator γ s F φ) := by
          have h := continuous_noiseGenerator (L := (s / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))
            (show Continuous fun x => γ⁻¹ • F x from hFc.const_smul γ⁻¹) hφ
          exact h
        have hs1 : HasCompactSupport (smoluchowskiGenerator γ s F φ) := by
          have h := hasCompactSupport_noiseGenerator
            (L := (s / γ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) (b := fun x => γ⁻¹ • F x) hφc
          exact h
        exact (hc1.mul hρ1.continuous).integrable_of_hasCompactSupport hs1.mul_right
      have h5 := integral_sub (hint' γ) (hint' 0)
      rw [h3, h4, sub_zero] at h5
      have h6 : ∀ x, smoluchowskiGenerator γ γ F φ x * boltzmannWeight T U x
            - smoluchowskiGenerator γ 0 F φ x * boltzmannWeight T U x
          = 2⁻¹ * ((∑ j, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1))
            * boltzmannWeight T U x) := by
        intro x
        rw [smoluchowskiGenerator_eq, smoluchowskiGenerator_eq]
        field_simp
        ring
      rw [integral_congr_ae (ae_of_all _ h6), integral_const_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left (by norm_num)
    exact (integral_exp_pos hint).ne' h0
  · rw [integral_smoluchowskiGenerator_boltzmann hU hF hφ hφc, hcoef.2 h, zero_mul]

end PhysicsMath.StatisticalMechanics.BrownianMotion
