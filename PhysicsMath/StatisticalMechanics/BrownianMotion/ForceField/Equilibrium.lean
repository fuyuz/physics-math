module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.Mathematics.WeaklyHarmonic
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.FokkerPlanck

/-!
# The Boltzmann distribution and the Einstein relation

For a force `F = -∇U` with a potential `U`, the Boltzmann distribution at temperature `T` is a
stationary solution of the Fokker–Planck equations exactly if the noise has the strength fixed by
the fluctuation–dissipation relation `σ² = 2γT` (Boltzmann's constant is `1`).

- Smoluchowski: `e^{-U/T}` is stationary iff `D = σ²/(2γ²) = T/γ`, for `d ≥ 1` and `∫ e^{-U/T} < ∞`.
  Some condition on `U` is needed: for `U = 0` the uniform density `1` is stationary for every `D`.
  Integrability excludes this. By Liouville's theorem for positive harmonic functions "`U` is not
  constant" would do as well; that version is not proved here.
- Klein–Kramers: `e^{-(m|v|²/2 + U)/T}` is stationary iff `σ² = 2γT`, for `d ≥ 1`. Integrability is
  not needed.

For `d = 0` there is nothing to move and both distributions are stationary for every `σ`.

Stationary means stationary in the weak sense, `∫ 𝓛φ ρ = 0` for every `φ` that is `C²` with compact
support.

## Physical assumptions
None beyond the equations derived in `FokkerPlanck.lean`. The force is `F = -∇U` with `U` of class
`C¹`, Lipschitz continuity of `F` is not needed here.

Not covered: uniqueness of stationary distributions and convergence to equilibrium. For strong
friction and a uniformly convex potential both are proved in `BrownianMotion/Relaxation/`; for the
escape over a barrier see `EscapeRates/Kramers.lean`.

## Main results
- `integral_smoluchowskiGenerator_boltzmann_eq_zero_iff`
- `integral_kramersGenerator_boltzmann_eq_zero_iff`

## References
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in
  ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. **17**, 549 (1905)
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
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

/-! ### Position and velocity -/

theorem contDiff_phaseSpaceWeight (S : Particle) (T : ℝ) (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (phaseSpaceWeight S T U) := by
  have h : ContDiff ℝ 1 fun z : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i, z.2 i ^ 2 :=
    ContDiff.sum fun i _ => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).contDiff).pow 2
  exact ((((h.const_smul S.mass).div_const 2).add (hU.comp contDiff_fst)).neg.div_const T).exp

/-- The velocity derivative of the Boltzmann weight, `∂_{vᵢ} ρ = -m vᵢ ρ / T`. -/
theorem fderiv_phaseSpaceWeight_velocity (S : Particle) (T : ℝ) (hU : ContDiff ℝ 1 U)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (phaseSpaceWeight S T U) z (0, Pi.single i 1)
      = -(S.mass * z.2 i / T) * phaseSpaceWeight S T U z := by
  have h1 := ((contDiff_phaseSpaceWeight (d := d) S T hU).differentiable one_ne_zero
    z).hasFDerivAt.hasLineDerivAt (0, Pi.single i 1)
  have h2 : HasDerivAt (fun t : ℝ => phaseSpaceWeight S T U (z + t • (0, Pi.single i 1)))
      (-(S.mass * z.2 i / T) * phaseSpaceWeight S T U z) 0 := by
    have hv : ∀ j : Fin d, HasDerivAt (fun t : ℝ => (z.2 j + t * (Pi.single i 1 : Fin d → ℝ) j) ^ 2)
        (2 * z.2 j * (Pi.single i 1 : Fin d → ℝ) j) 0 := by
      intro j
      have := (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : Fin d → ℝ) j)).const_add
        (z.2 j)).pow 2
      refine this.congr_deriv ?_
      simp
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hv j
    have hval : ∑ j, 2 * z.2 j * (Pi.single i 1 : Fin d → ℝ) j = 2 * z.2 i := by
      simp [Pi.single_apply]
    rw [hval] at hsum
    have h := ((((hsum.const_mul S.mass).div_const 2).add_const (U z.1)).neg.div_const T).exp
    have heq : (fun t : ℝ => phaseSpaceWeight S T U (z + t • (0, Pi.single i 1)))
        = fun t : ℝ => Real.exp
          (-(S.mass * (∑ j, (z.2 j + t * (Pi.single i 1 : Fin d → ℝ) j) ^ 2) / 2 + U z.1) / T) := by
      funext t
      simp [phaseSpaceWeight]
    rw [heq]
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, zero_mul, add_zero, phaseSpaceWeight]
    ring
  exact h1.unique h2

/-- The derivative of `z ↦ Dφ_z u` in the direction `u`. -/
private theorem fderiv_fderiv_apply_self {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (z u : (Fin d → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (fun z => fderiv ℝ φ z u) z u = fderiv ℝ (fderiv ℝ φ) z u u := by
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hDφ.differentiable one_ne_zero z) (differentiableAt_const u)]
  simp

/-- Transport: integration by parts in `x`. -/
private theorem integral_position_boltzmann (S : Particle) (hU : ContDiff ℝ 1 U)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (i : Fin d) :
    ∫ z, fderiv ℝ φ z (Pi.single i 1, 0) * z.2 i * phaseSpaceWeight S T U z
      = T⁻¹ * ∫ z, φ z
        * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * phaseSpaceWeight S T U z) := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set ρ := phaseSpaceWeight S T U with hρ
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_phaseSpaceWeight S T hU
  have hρc : Continuous ρ := hρ1.continuous
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  set ex : Fin d → (Fin d → ℝ) × (Fin d → ℝ) := fun i => (Pi.single i 1, 0) with hex
  change ∫ z, fderiv ℝ φ z (ex i) * z.2 i * ρ z
    = T⁻¹ * ∫ z, φ z * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z)
  set g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z => z.2 i * ρ z with hg
  have hg1 : ContDiff ℝ 1 g :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).contDiff).mul hρ1
  have hgd : ∀ z, fderiv ℝ g z (ex i)
      = -(T⁻¹ * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z)) := by
    intro z
    have h1 := (hg1.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt (ex i)
    have h2 : HasDerivAt (fun t : ℝ => g (z + t • ex i))
        (-(T⁻¹ * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z))) 0 := by
      have hUl : HasDerivAt (fun t : ℝ => U (z.1 + t • Pi.single i 1))
          (fderiv ℝ U z.1 (Pi.single i 1)) 0 :=
        (hU.differentiable one_ne_zero z.1).hasFDerivAt.hasLineDerivAt (Pi.single i 1)
      have h := (((hUl.const_add (S.mass * (∑ j, z.2 j ^ 2) / 2)).neg.div_const T).exp).const_mul
        (z.2 i)
      have heq : (fun t : ℝ => g (z + t • ex i))
          = fun t : ℝ => z.2 i * Real.exp
            (-(S.mass * (∑ j, z.2 j ^ 2) / 2 + U (z.1 + t • Pi.single i 1)) / T) := by
        funext t
        simp [hg, hρ, hex, phaseSpaceWeight]
      rw [heq]
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, zero_smul, add_zero, hρ, phaseSpaceWeight]
      ring
    exact h1.unique h2
  have h := integral_fderiv_mul_eq_neg volume hφ1 hφc hg1 (ex i)
  simp only [hgd] at h
  rw [show (fun z => fderiv ℝ φ z (ex i) * z.2 i * ρ z)
      = fun z => fderiv ℝ φ z (ex i) * g z from funext fun z => mul_assoc _ _ _, h,
    ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  ring

/-- Force: integration by parts in `v`. -/
private theorem integral_velocity_force_boltzmann (S : Particle) (hU : ContDiff ℝ 1 U)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (i : Fin d) :
    ∫ z, fderiv ℝ φ z (0, Pi.single i 1) * fderiv ℝ U z.1 (Pi.single i 1)
        * phaseSpaceWeight S T U z
      = S.mass / T * ∫ z, φ z
        * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * phaseSpaceWeight S T U z) := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set ρ := phaseSpaceWeight S T U with hρ
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_phaseSpaceWeight S T hU
  have hρc : Continuous ρ := hρ1.continuous
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  set ev : Fin d → (Fin d → ℝ) × (Fin d → ℝ) := fun i => (0, Pi.single i 1) with hev
  change ∫ z, fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1) * ρ z
    = S.mass / T * ∫ z, φ z * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z)
  have hdir : ContDiff ℝ 1 fun z => fderiv ℝ φ z (ev i) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdirc : HasCompactSupport fun z => fderiv ℝ φ z (ev i) := hφc.fderiv_apply ℝ _
  have hDU : Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => fderiv ℝ U z.1 (Pi.single i 1) :=
    ((hU.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const
  have hv : Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i :=
    (continuous_apply i).comp continuous_snd
  set g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z => fderiv ℝ U z.1 (Pi.single i 1) * ρ z with hg
  set g' : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z =>
    -(S.mass / T * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z)) with hg'
  have hgl : ∀ z, HasLineDerivAt ℝ g (g' z) z (ev i) := by
    intro z
    have h := (((hρ1.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt
      (ev i)).const_mul (fderiv ℝ U z.1 (Pi.single i 1)))
    have heq : (fun t : ℝ => g (z + t • ev i))
        = fun t : ℝ => fderiv ℝ U z.1 (Pi.single i 1) * ρ (z + t • ev i) := by
      funext t
      simp [hg, hev]
    unfold HasLineDerivAt
    rw [heq]
    refine h.congr_deriv ?_
    rw [hρ, fderiv_phaseSpaceWeight_velocity S T hU]
    simp only [hg']
    ring
  have hφl : ∀ z, HasLineDerivAt ℝ φ (fderiv ℝ φ z (ev i)) z (ev i) := fun z =>
    (hφ1.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt (ev i)
  have hgc : Continuous g := hDU.mul hρc
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := φ) (f' := fun z => fderiv ℝ φ z (ev i))
    (g := g) (g' := g') (v := ev i)
    ((hdir.continuous.mul hgc).integrable_of_hasCompactSupport hdirc.mul_right)
    ((hφ.continuous.mul
      ((continuous_const.mul ((hv.mul hDU).mul hρc)).neg)).integrable_of_hasCompactSupport
        hφc.mul_right)
    ((hφ.continuous.mul hgc).integrable_of_hasCompactSupport hφc.mul_right)
    (fun z _ => hφl z) (fun z _ => hgl z)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [show (fun z => fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1) * ρ z)
      = fun z => fderiv ℝ φ z (ev i) * g z from funext fun z => mul_assoc _ _ _,
    ← neg_eq_iff_eq_neg.2 h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hg']
  ring

/-- Noise: integration by parts in `v`. -/
private theorem integral_velocity_noise_boltzmann (S : Particle) (hU : ContDiff ℝ 1 U)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (i : Fin d) :
    ∫ z, fderiv ℝ (fderiv ℝ φ) z (0, Pi.single i 1) (0, Pi.single i 1)
        * phaseSpaceWeight S T U z
      = S.mass / T * ∫ z, fderiv ℝ φ z (0, Pi.single i 1) * z.2 i * phaseSpaceWeight S T U z := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set ρ := phaseSpaceWeight S T U with hρ
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_phaseSpaceWeight S T hU
  set ev : Fin d → (Fin d → ℝ) × (Fin d → ℝ) := fun i => (0, Pi.single i 1) with hev
  change ∫ z, fderiv ℝ (fderiv ℝ φ) z (ev i) (ev i) * ρ z
    = S.mass / T * ∫ z, fderiv ℝ φ z (ev i) * z.2 i * ρ z
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := integral_fderiv_mul_eq_neg volume (hDφ.clm_apply (contDiff_const (c := ev i)))
    (hφc.fderiv_apply ℝ (ev i)) hρ1 (ev i)
  simp only [fderiv_fderiv_apply_self hφ] at h
  rw [h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hρ, hev, fderiv_phaseSpaceWeight_velocity S T hU]
  ring

/-- **The weak Klein–Kramers operator on the Boltzmann weight**:
`∫ 𝓛φ ρ = (σ² - 2γT)/(2mT) ∫ (v·∇ᵥφ) ρ`. -/
theorem integral_kramersGenerator_boltzmann (S : Particle) (hT : T ≠ 0) (hU : ContDiff ℝ 1 U)
    (hF : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, kramersGenerator S F φ z * phaseSpaceWeight S T U z
      = (S.noise ^ 2 - 2 * S.friction * T) / (2 * S.mass * T)
        * ∫ z, (∑ i, fderiv ℝ φ z (0, Pi.single i 1) * z.2 i) * phaseSpaceWeight S T U z := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set ρ := phaseSpaceWeight S T U with hρ
  have hm := S.mass_pos.ne'
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_phaseSpaceWeight S T hU
  have hρc : Continuous ρ := hρ1.continuous
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hdir : ∀ u : (Fin d → ℝ) × (Fin d → ℝ), ContDiff ℝ 1 fun z => fderiv ℝ φ z u := fun u =>
    hDφ.clm_apply contDiff_const
  have hdirc : ∀ u : (Fin d → ℝ) × (Fin d → ℝ), HasCompactSupport fun z => fderiv ℝ φ z u :=
    fun u => hφc.fderiv_apply ℝ u
  have hDU : ∀ i : Fin d, Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      fderiv ℝ U z.1 (Pi.single i 1) := fun i =>
    ((hU.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const
  have hv : ∀ i : Fin d, Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  set ex : Fin d → (Fin d → ℝ) × (Fin d → ℝ) := fun i => (Pi.single i 1, 0) with hex
  set ev : Fin d → (Fin d → ℝ) × (Fin d → ℝ) := fun i => (0, Pi.single i 1) with hev
  have hx : ∀ i, Continuous fun z => fderiv ℝ φ z (ex i) := fun i => (hdir _).continuous
  have hvd : ∀ i, Continuous fun z => fderiv ℝ φ z (ev i) := fun i => (hdir _).continuous
  -- the integrands
  have i1 : ∀ i, Integrable fun z => fderiv ℝ φ z (ex i) * z.2 i * ρ z := fun i =>
    (((hx i).mul (hv i)).mul hρc).integrable_of_hasCompactSupport (hdirc _).mul_right.mul_right
  have i2 : ∀ i, Integrable fun z => fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1) * ρ z :=
    fun i => (((hvd i).mul (hDU i)).mul hρc).integrable_of_hasCompactSupport
      (hdirc _).mul_right.mul_right
  have i3 : ∀ i, Integrable fun z => fderiv ℝ φ z (ev i) * z.2 i * ρ z := fun i =>
    (((hvd i).mul (hv i)).mul hρc).integrable_of_hasCompactSupport (hdirc _).mul_right.mul_right
  have i4 : ∀ i, Integrable fun z => fderiv ℝ (fderiv ℝ φ) z (ev i) (ev i) * ρ z := by
    intro i
    refine (Continuous.mul ?_ hρc).integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    · exact ((hDφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
        continuous_const
    · have h := (hdirc (ev i)).fderiv_apply ℝ (ev i)
      simpa only [fderiv_fderiv_apply_self hφ] using h
  have i5 : ∀ i, Integrable fun z => φ z * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z) :=
    fun i => (hφ.continuous.mul (((hv i).mul (hDU i)).mul hρc)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hA : ∀ i, ∫ z, fderiv ℝ φ z (ex i) * z.2 i * ρ z
      = T⁻¹ * ∫ z, φ z * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z) :=
    integral_position_boltzmann S hU hφ hφc
  have hB : ∀ i, ∫ z, fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1) * ρ z
      = S.mass / T * ∫ z, φ z * (z.2 i * fderiv ℝ U z.1 (Pi.single i 1) * ρ z) :=
    integral_velocity_force_boltzmann S hU hφ hφc
  have hC : ∀ i, ∫ z, fderiv ℝ (fderiv ℝ φ) z (ev i) (ev i) * ρ z
      = S.mass / T * ∫ z, fderiv ℝ φ z (ev i) * z.2 i * ρ z :=
    integral_velocity_noise_boltzmann S hU hφ hφc
  have hfirst : ∀ z, fderiv ℝ φ z (z.2, 0) = ∑ i, fderiv ℝ φ z (ex i) * z.2 i := by
    intro z
    have h : (z.2, (0 : Fin d → ℝ)) = ∑ i, z.2 i • ex i := by
      refine Prod.ext ?_ ?_
      · simp only [hex, Prod.fst_sum, Prod.smul_fst]
        exact pi_eq_sum_univ' z.2
      · simp [hex, Prod.snd_sum]
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hsecond : ∀ z, fderiv ℝ φ z (0, S.mass⁻¹ • (F z.1 - S.friction • z.2))
      = -S.mass⁻¹ * ∑ i, fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1)
        - S.friction / S.mass * ∑ i, fderiv ℝ φ z (ev i) * z.2 i := by
    intro z
    have h : ((0 : Fin d → ℝ), S.mass⁻¹ • (F z.1 - S.friction • z.2))
        = ∑ i, (S.mass⁻¹ * (F z.1 i - S.friction * z.2 i)) • ev i := by
      refine Prod.ext ?_ ?_
      · simp [hev, Prod.fst_sum]
      · simp only [hev, Prod.snd_sum, Prod.smul_snd]
        exact pi_eq_sum_univ' (S.mass⁻¹ • (F z.1 - S.friction • z.2))
    rw [h, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hF]
    ring
  have hsplit : ∀ z, kramersGenerator S F φ z * ρ z
      = (∑ i, fderiv ℝ φ z (ex i) * z.2 i * ρ z)
        + -S.mass⁻¹ * ∑ i, fderiv ℝ φ z (ev i) * fderiv ℝ U z.1 (Pi.single i 1) * ρ z
        + -(S.friction / S.mass) * ∑ i, fderiv ℝ φ z (ev i) * z.2 i * ρ z
        + S.noise ^ 2 / (2 * S.mass ^ 2)
          * ∑ i, fderiv ℝ (fderiv ℝ φ) z (ev i) (ev i) * ρ z := by
    intro z
    rw [kramersGenerator_eq, hfirst, hsecond]
    simp only [← Finset.sum_mul, hev]
    ring
  have hsum : ∫ z, (∑ i, fderiv ℝ φ z (ev i) * z.2 i) * ρ z
      = ∑ i, ∫ z, fderiv ℝ φ z (ev i) * z.2 i * ρ z := by
    rw [← integral_finsetSum _ fun i _ => i3 i]
    simp only [Finset.sum_mul]
  have j1 := integrable_finsetSum Finset.univ fun i _ => i1 i
  have j2 := (integrable_finsetSum Finset.univ fun i _ => i2 i).const_mul (-S.mass⁻¹)
  have j3 := (integrable_finsetSum Finset.univ fun i _ => i3 i).const_mul (-(S.friction / S.mass))
  have j4 := (integrable_finsetSum Finset.univ fun i _ => i4 i).const_mul
    (S.noise ^ 2 / (2 * S.mass ^ 2))
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add ((j1.fun_add j2).fun_add j3) j4,
    integral_add (j1.fun_add j2) j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ => i1 i,
    integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i3 i,
    integral_finsetSum _ fun i _ => i4 i, hsum]
  simp only [hA, hB, hC, ← Finset.mul_sum]
  field_simp
  ring

/-- **The Einstein relation from equilibrium** (with the velocity): for `d ≥ 1` the Boltzmann
distribution is a stationary solution of the Klein–Kramers equation if and only if `σ² = 2γT`. -/
theorem integral_kramersGenerator_boltzmann_eq_zero_iff [NeZero d] (S : Particle) (hT : T ≠ 0)
    (hU : ContDiff ℝ 1 U) (hF : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) :
    (∀ φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ z, kramersGenerator S F φ z * phaseSpaceWeight S T U z = 0)
      ↔ S.noise ^ 2 = 2 * S.friction * T := by
  have : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hm := S.mass_pos.ne'
  have hcoef : (S.noise ^ 2 - 2 * S.friction * T) / (2 * S.mass * T) = 0
      ↔ S.noise ^ 2 = 2 * S.friction * T := by
    rw [div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero hm) hT), Or.inl⟩
  refine ⟨fun h => ?_, fun h φ hφ hφc => ?_⟩
  swap
  · rw [integral_kramersGenerator_boltzmann S hT hU hF hφ hφc, hcoef.2 h, zero_mul]
  by_contra hne
  have hc : (S.noise ^ 2 - 2 * S.friction * T) / (2 * S.mass * T) ≠ 0 := fun hc =>
    hne (hcoef.1 hc)
  -- a test function supported where `d - m|v|²/T > 0`
  set r : ℝ := min 1 (|T| / (2 * S.mass)) with hr
  have hr0 : 0 < r := lt_min one_pos (div_pos (abs_pos.2 hT) (mul_pos two_pos S.mass_pos))
  set χ : ContDiffBump (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
    ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩ with hχ
  set ρ := phaseSpaceWeight S T U with hρ
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_phaseSpaceWeight S T hU
  have hχ2 : ContDiff ℝ 2 χ := χ.contDiff
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  have h0 := h χ hχ2 χ.hasCompactSupport
  rw [integral_kramersGenerator_boltzmann S hT hU hF hχ2 χ.hasCompactSupport] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_left hc
  set w : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z => d - S.mass * (∑ i, z.2 i ^ 2) / T with hw
  have hwc : Continuous w := by
    refine continuous_const.sub ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => ?_)).div_const
      _)
    exact ((continuous_apply i).comp continuous_snd).pow 2
  have hvρ : ∀ i : Fin d, ContDiff ℝ 1 fun z => z.2 i * ρ z := fun i =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).contDiff).mul hρ1
  have hder : ∀ (i : Fin d) z, fderiv ℝ (fun z => z.2 i * ρ z) z (0, Pi.single i 1)
      = (1 - S.mass * z.2 i ^ 2 / T) * ρ z := by
    intro i z
    have h2 : HasFDerivAt (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).hasFDerivAt
    have h3 := h2.mul (hρ1.differentiable one_ne_zero z).hasFDerivAt
    rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i * ρ z)
      = (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i) * ρ from rfl, h3.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, mul_one]
    rw [hρ, fderiv_phaseSpaceWeight_velocity S T hU]
    ring
  have hint : ∀ i : Fin d, Integrable fun z => χ z * ((1 - S.mass * z.2 i ^ 2 / T) * ρ z) := by
    intro i
    refine (hχ2.continuous.mul (Continuous.mul ?_ hρ1.continuous)).integrable_of_hasCompactSupport
      χ.hasCompactSupport.mul_right
    exact continuous_const.sub ((continuous_const.mul
      (((continuous_apply i).comp continuous_snd).pow 2)).div_const _)
  have hibp : ∀ i : Fin d, ∫ z, fderiv ℝ χ z (0, Pi.single i 1) * z.2 i * ρ z
      = -∫ z, χ z * ((1 - S.mass * z.2 i ^ 2 / T) * ρ z) := by
    intro i
    have h2 := integral_fderiv_mul_eq_neg volume hχ1 χ.hasCompactSupport (hvρ i)
      (0, Pi.single i 1)
    simp only [hder] at h2
    rw [← h2]
    simp only [mul_assoc]
  have h2 : ∫ z, χ z * (w z * ρ z) = 0 := by
    have h3 : ∫ z, (∑ i, fderiv ℝ χ z (0, Pi.single i 1) * z.2 i) * ρ z
        = -∫ z, χ z * (w z * ρ z) := by
      have i3 : ∀ i : Fin d, Integrable fun z => fderiv ℝ χ z (0, Pi.single i 1) * z.2 i * ρ z := by
        intro i
        refine ((((hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((continuous_apply i).comp continuous_snd)).mul
          hρ1.continuous).integrable_of_hasCompactSupport ?_
        exact (χ.hasCompactSupport.fderiv_apply ℝ _).mul_right.mul_right
      simp only [Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => i3 i]
      simp only [hibp, Finset.sum_neg_distrib]
      rw [← integral_finsetSum _ fun i _ => hint i]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hw, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    rw [h3, neg_eq_zero] at h1
    exact h1
  have hpos : ∀ z, z ∈ Metric.ball (0 : (Fin d → ℝ) × (Fin d → ℝ)) r → 0 < w z := by
    intro z hz
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    have hz2 : ‖z.2‖ ≤ r := (norm_snd_le z).trans (le_of_lt (mem_ball_zero_iff.1 hz))
    have hsum : ∑ i, z.2 i ^ 2 ≤ d * r ^ 2 := by
      have : ∀ i, z.2 i ^ 2 ≤ r ^ 2 := fun i => by
        refine sq_le_sq.2 ?_
        rw [abs_of_pos hr0, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm z.2 i).trans hz2
      refine (Finset.sum_le_sum fun i _ => this i).trans_eq ?_
      simp
    have hr2 : S.mass * r ^ 2 ≤ |T| / 2 := by
      have h4 : r ^ 2 ≤ |T| / (2 * S.mass) := by
        calc r ^ 2 ≤ r := by
              rw [sq]
              exact mul_le_of_le_one_left hr0.le (min_le_left _ _)
          _ ≤ _ := min_le_right _ _
      refine (mul_le_mul_of_nonneg_left h4 S.mass_pos.le).trans_eq ?_
      field_simp
    have h5 : |S.mass * (∑ i, z.2 i ^ 2) / T| ≤ d / 2 := by
      have hs0 : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_div, abs_of_nonneg (mul_nonneg S.mass_pos.le hs0), div_le_iff₀ (abs_pos.2 hT)]
      calc S.mass * ∑ i, z.2 i ^ 2 ≤ S.mass * (d * r ^ 2) :=
            mul_le_mul_of_nonneg_left hsum S.mass_pos.le
        _ = d * (S.mass * r ^ 2) := by ring
        _ ≤ d * (|T| / 2) := mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg _)
        _ = d / 2 * |T| := by ring
    have h6 := (le_abs_self _).trans h5
    simp only [hw]
    linarith
  have hnonneg : ∀ z, 0 ≤ χ z * (w z * ρ z) := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : (Fin d → ℝ) × (Fin d → ℝ)) r
    · exact mul_nonneg χ.nonneg (mul_nonneg (hpos z hz).le (Real.exp_pos _).le)
    · have : χ z = 0 := by
        refine χ.zero_of_le_dist ?_
        simpa [hχ, Metric.mem_ball, not_lt] using hz
      simp [this]
  have h3 : 0 < ∫ z, χ z * (w z * ρ z) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (hχ2.continuous.mul (hwc.mul hρ1.continuous))
      ((hχ2.continuous.mul (hwc.mul hρ1.continuous)).integrable_of_hasCompactSupport
        χ.hasCompactSupport.mul_right) hnonneg ?_
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    rw [hχ0, one_mul]
    exact (mul_pos (hpos 0 (Metric.mem_ball_self hr0)) (Real.exp_pos _)).ne'
  exact h3.ne' h2

end PhysicsMath.StatisticalMechanics.BrownianMotion
