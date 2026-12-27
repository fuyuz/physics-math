module

public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGasThermodynamics
public import PhysicsMath.StatisticalMechanics.KineticTheory.RelaxationTime

/-!
# A gas in equilibrium

The global Maxwell distribution, the same at every point and time, solves the Boltzmann equation and
the relaxation-time model without external force. So the postulates are consistent, together with
the regularity and decay that the theorems use. Its `-H` is the entropy of the classical ideal gas
of
`IdealGases`, up to a constant per particle.

## Physical assumptions
`SolvesBoltzmann`, `SolvesRelaxationTime` (`Postulates.lean`), shown to be satisfiable.

## Main results
- `solvesBoltzmann_globalMaxwellian`, `solvesRelaxationTime_globalMaxwellian`
- `hasGaussianDecay_globalMaxwellian`, `hasGaussianLowerBound_globalMaxwellian`
- `integral_maxwellian_mul_log`: `∫ M log M = n (log (n (2πθ)^{-3/2}) - 3/2)`
- `tendsto_entropy_per_particle_maxwellian`: the Sackur–Tetrode entropy per particle is
  `-∫ M log M / n + 1 + 3 log (m/h)`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §42
-/

@[expose] public section

open MeasureTheory Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The same Maxwell distribution at every point and time. -/
noncomputable def globalMaxwellian (n : ℝ) (u : Velocity) (θ : ℝ) : PhaseDensity :=
  fun _ => maxwellian n u θ

variable {n θ : ℝ} {u : Velocity}

theorem isLocalMaxwellian_globalMaxwellian (hn : 0 < n) (hθ : 0 < θ) (u : Velocity) :
    IsLocalMaxwellian (globalMaxwellian n u θ) (fun _ => n) (fun _ => u) (fun _ => θ) :=
  ⟨fun _ => hn, fun _ => hθ, fun _ => rfl⟩

theorem hasGaussianDecay_globalMaxwellian (n : ℝ) (u : Velocity) (hθ : 0 < θ) :
    HasGaussianDecay (globalMaxwellian n u θ) :=
  hasGaussianDecay_maxwellian contDiff_const contDiff_const contDiff_const fun _ => hθ

theorem hasGaussianLowerBound_globalMaxwellian (hn : 0 < n) (hθ : 0 < θ) (u : Velocity) :
    HasGaussianLowerBound (globalMaxwellian n u θ) := by
  intro y₀
  have hs : 0 < √(2 * π * θ) ^ 3 := pow_pos (sqrt_pos.2 (by positivity)) 3
  refine ⟨n / √(2 * π * θ) ^ 3 * exp (-radiusSq u / θ), θ⁻¹,
    mul_pos (div_pos hn hs) (exp_pos _), (inv_pos.2 hθ).le,
    Eventually.of_forall fun _ v => ?_⟩
  have h : radiusSq (v - u) ≤ 2 * radiusSq v + 2 * radiusSq u := by
    simp only [radiusSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (v i + u i)]
  rw [globalMaxwellian, maxwellian, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (div_pos hn hs).le
  have h1 := div_le_div_of_nonneg_right h (show 0 ≤ 2 * θ by positivity)
  have h2 : (2 * radiusSq v + 2 * radiusSq u) / (2 * θ)
      = θ⁻¹ * radiusSq v + radiusSq u / θ := by
    field_simp
  rw [neg_div, neg_div, neg_mul]
  linarith

private theorem transportTerm_globalMaxwellian (n : ℝ) (u : Velocity) (θ : ℝ) (y : Event)
    (v : Velocity) : transportTerm 0 (globalMaxwellian n u θ) y v = 0 := by
  simp [transportTerm, globalMaxwellian]

/-- **The equilibrium solves the Boltzmann equation**, for every collision kernel. -/
theorem solvesBoltzmann_globalMaxwellian (B : Velocity → Velocity → ℝ) (hn : 0 < n)
    (hθ : 0 < θ) (u : Velocity) : SolvesBoltzmann B 0 (globalMaxwellian n u θ) where
  nonneg _ v := (maxwellian_pos hn hθ u v).le
  eq y v := by
    rw [transportTerm_globalMaxwellian]
    exact (collisionOperator_maxwellian B n u θ v).symm

/-- The equilibrium solves the relaxation-time model, for every relaxation time `τ > 0`. -/
theorem solvesRelaxationTime_globalMaxwellian {τ : ScalarField} (hτ : ∀ y, 0 < τ y)
    (hn : 0 < n) (hθ : 0 < θ) (u : Velocity) :
    SolvesRelaxationTime τ 0 (globalMaxwellian n u θ) where
  time_pos := hτ
  nonneg _ v := (maxwellian_pos hn hθ u v).le
  eq y v := by
    have h : localMaxwellian (globalMaxwellian n u θ) y = globalMaxwellian n u θ y :=
      localMaxwellian_maxwellian (f := globalMaxwellian n u θ) (y := y) rfl hθ hn.ne'
    rw [transportTerm_globalMaxwellian]
    change 0 = (localMaxwellian (globalMaxwellian n u θ) y v
      - globalMaxwellian n u θ y v) / τ y
    rw [h, sub_self, zero_div]

/-! ### Entropy -/

/-- `∫ M log M = n (log (n (2πθ)^{-3/2}) - 3/2)`. -/
theorem integral_maxwellian_mul_log (hn : 0 < n) (hθ : 0 < θ) (u : Velocity) :
    ∫ v, maxwellian n u θ v * log (maxwellian n u θ v)
      = n * (log (n / √(2 * π * θ) ^ 3) - 3 / 2) := by
  have hs : 0 < √(2 * π * θ) ^ 3 := pow_pos (sqrt_pos.2 (by positivity)) 3
  have hlog : ∀ v, maxwellian n u θ v * log (maxwellian n u θ v)
      = log (n / √(2 * π * θ) ^ 3) * maxwellian n u θ v
        - (2 * θ)⁻¹ * (radiusSq (v - u) * maxwellian n u θ v) := by
    intro v
    have h : log (maxwellian n u θ v)
        = log (n / √(2 * π * θ) ^ 3) - radiusSq (v - u) / (2 * θ) := by
      rw [maxwellian, log_mul (div_pos hn hs).ne' (exp_pos _).ne', log_exp]
      ring
    rw [h]
    ring
  have h1 : Integrable fun v => maxwellian n u θ v := by
    simpa using integrable_mul_maxwellian hθ n u (isPolyBounded_const 1) continuous_const
  have h2 : Integrable fun v => radiusSq (v - u) * maxwellian n u θ v :=
    integrable_mul_maxwellian hθ n u (isPolyBounded_radiusSq_sub u)
      (by unfold radiusSq; fun_prop)
  have h3 : ∫ v, radiusSq (v - u) * maxwellian n u θ v = 3 * n * θ := by
    have hf : (globalMaxwellian n u θ) 0 = maxwellian n u θ := rfl
    have h := thermalVariance_maxwellian (y := 0) hf hθ hn.ne'
    rw [thermalVariance, meanVelocity_maxwellian hf hθ hn.ne', numberDensity_maxwellian hf hθ,
      hf] at h
    field_simp at h
    linarith
  simp only [hlog]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_maxwellian hθ, h3]
  have := hθ.ne'
  field_simp

/-- **The entropy of kinetic theory and of the ideal gas agree**: in the thermodynamic limit the
entropy per particle of the classical ideal gas of particles of mass `m`, at temperature `T = m θ`
and number density `n`, is `-∫ M log M dv / n + 1 + 3 log (m/h)`, where `h` is the unit of phase
space. -/
theorem tendsto_entropy_per_particle_maxwellian {m h : ℝ} (hm : 0 < m) (hh : 0 < h) (hn : 0 < n)
    (hθ : 0 < θ) (u : Velocity) :
    Tendsto (fun N : ℕ => gasEntropy N m h (m * θ) (N * n⁻¹) / N) atTop
      (𝓝 (-(∫ v, maxwellian n u θ v * log (maxwellian n u θ v)) / n
        + 1 + 3 * log (m / h))) := by
  have key := tendsto_entropy_per_particle hm hh (mul_pos hm hθ) (inv_pos.2 hn)
  have e : log (n⁻¹ / thermalWavelength m h (m * θ)⁻¹ ^ 3) + 5 / 2
      = -(∫ v, maxwellian n u θ v * log (maxwellian n u θ v)) / n + 1 + 3 * log (m / h) := by
    have h2 : 0 < 2 * π * θ := by positivity
    have hs : 0 < √(2 * π * θ) := sqrt_pos.2 h2
    have hl : thermalWavelength m h (m * θ)⁻¹ = h / (m * √(2 * π * θ)) := by
      rw [thermalWavelength, div_inv_eq_mul,
        show 2 * π * m * (m * θ) = m ^ 2 * (2 * π * θ) by ring, sqrt_mul (sq_nonneg m),
        sqrt_sq hm.le]
    have e1 : n⁻¹ / (h / (m * √(2 * π * θ))) ^ 3
        = (m / h) ^ 3 * (n / √(2 * π * θ) ^ 3)⁻¹ := by
      field_simp
    rw [integral_maxwellian_mul_log hn hθ, hl, e1,
      log_mul (pow_ne_zero _ (div_pos hm hh).ne') (inv_ne_zero (div_pos hn (pow_pos hs 3)).ne'),
      log_pow, log_inv]
    push_cast
    field_simp
    ring
  rwa [e] at key

end PhysicsMath.StatisticalMechanics.KineticTheory
