module

public import PhysicsMath.Mathematics.VolterraLimit
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion
public import PhysicsMath.StatisticalMechanics.HeatBaths.Equilibrium

/-!
# Langevin's equation in the limit of a large bath

For a sequence of baths whose friction memories satisfy `∫₀ᵗ Γ n → γ` for every `t > 0`, with
`∫₀ᵗ Γ n` bounded on bounded time intervals uniformly in `n`, the response functions tend to
`e^{-γ|t|/M}`. Hence the joint distributions of the velocities of the free particle in
equilibrium tend to the Gaussian ones with the correlations `(T/M) e^{-γ|t - s|/M}`. These are
the correlations of Langevin's equation with the friction `γ` and the noise `σ² = 2γT`: the
relation between noise and friction, which equilibrium imposes on that equation, comes out here.

## Physical assumptions
The equations of motion `IsBathMotion` without external force, and the canonical distribution at
time `0`. The behaviour of the memory in the limit is a hypothesis on the sequence of baths;
`LargeBath.lean` gives a sequence that satisfies it.

## Main results
- `tendsto_response`: **`R n t → e^{-γ|t|/M}`**
- `tendsto_charFun_velocity`: convergence of the joint distributions of the velocity
- `velocityCorrelation_eq_limit`: the limit is the correlation of Langevin's equation

## Not covered
Nonzero forces on the particle, and the convergence of whole paths.

## References
- G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*, J.
  Math. Phys. **6**, 504 (1965)
- R. Zwanzig, *Nonlinear generalized Langevin equations*, J. Stat. Phys. **9**, 215 (1973)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.HeatBaths

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {B : ∀ n, OscillatorBath (ι n)} {M γ T : ℝ}

/-- **The response of a particle in a large bath** tends to the exponential of Langevin's
equation. -/
theorem tendsto_response (hM : 0 < M)
    (hlim : ∀ t, 0 < t → Tendsto (fun n => ∫ s in 0..t, memory (B n) s) atTop (𝓝 γ))
    (hbound : ∀ t₁, ∃ C, ∀ n, ∀ t ∈ Icc 0 t₁, |∫ s in 0..t, memory (B n) s| ≤ C) (t : ℝ) :
    Tendsto (fun n => response (B n) M t) atTop (𝓝 (exp (-(γ / M) * |t|))) := by
  simp only [← frictionIntegral_eq_integral] at hlim hbound
  -- the integrated equation of `R` is a Volterra equation with the kernel `-G/M`
  set k : ℕ → ℝ → ℝ →L[ℝ] ℝ := fun n s =>
    (-(M⁻¹ * frictionIntegral (B n) s)) • ContinuousLinearMap.id ℝ ℝ with hk
  set k₀ : ℝ →L[ℝ] ℝ := (-(M⁻¹ * γ)) • ContinuousLinearMap.id ℝ ℝ with hk₀
  set ρ : ℝ → ℝ := fun s => exp (-(γ / M) * s) with hρ
  have hρeq : ∀ s, ρ s = 1 + ∫ r in 0..s, (0 + k₀) (ρ r) := by
    intro s
    have hd : ∀ r, HasDerivAt ρ ((0 + k₀) (ρ r)) r := fun r => by
      refine (((hasDerivAt_id r).const_mul (-(γ / M))).exp).congr_deriv ?_
      simp only [hρ, hk₀, id, zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      ring
    have hc : Continuous fun r => (0 + k₀) (ρ r) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd r) (hc.intervalIntegrable _ _)]
    simp [hρ]
  obtain ⟨C, hC⟩ := hbound |t|
  have hkc : ∀ n, Continuous (k n) := fun n =>
    ((continuous_frictionIntegral (B n)).const_mul M⁻¹).neg.smul continuous_const
  have h := tendstoUniformlyOn_of_volterra (l := atTop) (A := 0) (G₀ := k₀) (G := k)
    (β := fun n => response (B n) M) (c := ρ) (b := 1) (T := |t|) (C := M⁻¹ * C) (Cβ := 1) hkc
    (fun n => continuous_response _ _) (by fun_prop)
    (Eventually.of_forall fun n s _ => by
      rw [response_eq_sub_integral (B n) hM s]
      simp only [hk, _root_.zero_apply, intervalIntegral.integral_zero, add_zero,
        _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul,
        intervalIntegral.integral_neg, mul_assoc, intervalIntegral.integral_const_mul,
        sub_eq_add_neg])
    (fun s _ => hρeq s)
    (fun s hs => ((hlim s hs.1).const_mul M⁻¹).neg.smul_const _)
    (Eventually.of_forall fun n s hs => by
      simp only [hk, norm_smul, norm_neg, norm_mul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 hM.le), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC n s hs) (inv_nonneg.2 hM.le))
    (Eventually.of_forall fun n s _ => abs_response_le _ _ s)
  refine (h.tendsto_at ⟨abs_nonneg t, le_rfl⟩).congr fun n => ?_
  rcases abs_choice t with h | h <;> rw [h]
  exact response_neg _ _ _

/-- **The joint distributions of the velocity converge**: for finitely many times `τ i`, the
characteristic function of every linear combination `∑ i, l i v n (τ i)` tends to that of the
centred Gaussian with the variance `∑ i j, l i l j (T/M) e^{-γ|τ i - τ j|/M}`. -/
theorem tendsto_charFun_velocity (hM : 0 < M) (hT : 0 ≤ T)
    (hlim : ∀ t, 0 < t → Tendsto (fun n => ∫ s in 0..t, memory (B n) s) atTop (𝓝 γ))
    (hbound : ∀ t₁, ∃ C, ∀ n, ∀ t ∈ Icc 0 t₁, |∫ s in 0..t, memory (B n) s| ≤ C)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {x v : ∀ n, Ω n → ℝ → ℝ} {q p : ∀ n, Ω n → ι n → ℝ → ℝ}
    (hsol : ∀ n ω, IsBathMotion (B n) M 0 (x n ω) (v n ω) (q n ω) (p n ω))
    (h₀ : ∀ n, HasLaw (fun ω => (phase (B n) M (x n ω) (v n ω) (q n ω) (p n ω) 0).ofLp)
      (equilibriumLaw (ι n) T) (P n))
    {κ : Type*} [Fintype κ] (l τ : κ → ℝ) (ξ : ℝ) :
    Tendsto (fun n => charFun ((P n).map fun ω => ∑ i, l i * v n ω (τ i)) ξ) atTop
      (𝓝 (charFun (gaussianReal 0
        (∑ i, ∑ j, l i * l j * (T / M * exp (-(γ / M) * |τ i - τ j|))).toNNReal) ξ)) := by
  simp only [fun n => (hasLaw_sum_velocity (B n) hM hT (hsol n) (h₀ n) l τ).map_eq,
    charFun_gaussianReal]
  have hV : Tendsto (fun n => (∑ i, ∑ j,
        l i * l j * (T / M * response (B n) M (τ i - τ j))).toNNReal) atTop
      (𝓝 (∑ i, ∑ j, l i * l j * (T / M * exp (-(γ / M) * |τ i - τ j|))).toNNReal) := by
    refine tendsto_real_toNNReal (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
    exact ((tendsto_response hM hlim hbound _).const_mul _).const_mul _
  have hc : Continuous fun w : ℝ≥0 =>
      Complex.exp (ξ * ((0 : ℝ) : ℂ) * Complex.I - (w : ℝ) * ξ ^ 2 / 2) := by
    fun_prop
  exact (hc.tendsto _).comp hV

/-- **The limit is Langevin's equation** with the friction `γ` and the noise `σ² = 2γT`: for its
solutions that start with the Maxwell distribution, `⟨v(0) v(t)⟩` is the limit found above. -/
theorem velocityCorrelation_eq_limit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (E : Ensemble P) (hM : 0 < M) (hγ : 0 < γ) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T M) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, E.velocity ⟨M, γ, √(2 * γ * T), hM, hγ⟩ 0 0 ω
        * E.velocity ⟨M, γ, √(2 * γ * T), hM, hγ⟩ 0 t ω ∂P
      = T / M * exp (-(γ / M) * |t|) := by
  rw [E.integral_velocity_mul_velocity _ hT h₀ ht, velocityCorrelation, Particle.rate,
    abs_of_nonneg ht]

end PhysicsMath.StatisticalMechanics.HeatBaths
