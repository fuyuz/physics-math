module

public import PhysicsMath.QuantumMechanics.OpenSystems.Populations

/-!
# A two-level system: emission, absorption and dephasing

The levels are `b 0` (ground state) and `b 1` (excited state) with the energies `E 0`, `E 1`. The
jumps `|0⟩⟨1|` with the rate `γ↓ = |c 1 0|²` are the emission of energy, the jumps `|1⟩⟨0|` with
the rate `γ↑ = |c 0 1|²` its absorption, and the jumps `|i⟩⟨i|` with `c i i` only dephase. The
solution is explicit. The excited population relaxes at the rate `γ↑ + γ↓ = 1/T₁`, the coherence
decays at the rate `1/T₂ = (γ↑ + γ↓ + |c 0 0|² + |c 1 1|²)/2`. The classical equations of a
magnetization with these two times are in `QuantumMechanics/MagneticResonance/Bloch.lean`.

## Main results
- `twoLevel_population`: relaxation of the excited state
- `twoLevel_coherence`: the coherence
- `twoLevel_relaxationRate_le`: `T₂ ≤ 2 T₁` for these jumps (for every evolution that commutes
  with rotations see `RotationBound.lean`)
- `spontaneousEmission`: exponential decay of the excited state
- `thermal_population`: with `γ↑ = e^{-βω} γ↓`, relaxation to the Gibbs populations

## References
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.4
- F. Bloch, *Nuclear induction*, Phys. Rev. 70, 460 (1946), for the times `T₁` and `T₂`
-/

@[expose] public section

open Set InnerProductSpace
open scoped NNReal InnerProductSpace

namespace PhysicsMath.QuantumMechanics.OpenSystems

open MixedStates MixedStates.DensityOperator Mathematics
  StatisticalMechanics.StochasticThermodynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}
variable (b : OrthonormalBasis (Fin 2) ℂ H) (E : Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℂ)

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The two populations add up to `1`. -/
theorem population_zero_add_one (ρ : DensityOperator H) :
    population b ρ 0 + population b ρ 1 = 1 := by
  have h := congrArg Complex.re ρ.tr_op
  rwa [tr, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] at h

/-- **The excited population** relaxes to `γ↑ / (γ↑ + γ↓)` at the rate `γ↑ + γ↓`. -/
theorem twoLevel_population (h : IsGenerator f (levelGenerator b E c)) (ρ : DensityOperator H)
    (t : ℝ≥0) :
    population b (f t ρ) 1
      = levelRates c 0 1 / (levelRates c 0 1 + levelRates c 1 0)
        + (population b ρ 1 - levelRates c 0 1 / (levelRates c 0 1 + levelRates c 1 0))
          * Real.exp (-((levelRates c 0 1 + levelRates c 1 0) * t)) := by
  set up := levelRates c 0 1 with hup
  set down := levelRates c 1 0 with hdown
  set p : ℝ → ℝ := fun s => population b (f s.toNNReal ρ) 1 with hp
  have hq : up = (up + down) * (up / (up + down)) := by
    by_cases h0 : up + down = 0
    · have h1 : (0 : ℝ) ≤ up := sq_nonneg _
      have h2 : (0 : ℝ) ≤ down := sq_nonneg _
      rw [h0, zero_mul]
      linarith
    · rw [mul_div_cancel₀ _ h0]
  have hode : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt p (up - (up + down) * p s) (Ici 0) s := by
    intro s hs
    refine (solvesMasterEquation_populations b E c h ρ s hs 1).congr_deriv ?_
    have h1 := population_zero_add_one b (f s.toNNReal ρ)
    have h2 : population b (f s.toNNReal ρ) 0 = 1 - p s := by
      simp only [hp]
      linarith
    simp only [masterRHS, flux, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ite_true, ite_false,
      h2, sub_self, add_zero]
    simp only [← hup, ← hdown, hp]
    ring
  have h0 : p 0 = population b ρ 1 := by
    have : f 0 ρ = ρ := DensityOperator.ext (by rw [h, NNReal.coe_zero, expMap_zero])
    simp only [hp, Real.toNNReal_zero, this]
  have h1 := eq_of_hasDerivWithinAt_affine hq hode t.coe_nonneg
  rw [h0] at h1
  simpa only [hp, Real.toNNReal_coe] using h1

/-- **The coherence** rotates with the frequency `E 1 - E 0` and decays. -/
theorem twoLevel_coherence (h : IsGenerator f (levelGenerator b E c)) (ρ : DensityOperator H)
    (t : ℝ≥0) :
    ⟪b 1, (f t ρ).op (b 0)⟫_ℂ
      = Complex.exp (t * (-Complex.I * (E 1 - E 0)
          - (levelRates c 0 0 + levelRates c 0 1 + levelRates c 1 0 + levelRates c 1 1 : ℝ) / 2))
        * ⟪b 1, ρ.op (b 0)⟫_ℂ := by
  rw [h.coherence b E c ρ one_ne_zero]
  congr 3
  simp only [escapeRate, Fin.sum_univ_two]
  push_cast
  ring

/-- **`T₂ ≤ 2 T₁`** for these jumps: the coherence decays at least half as fast as the
populations relax. -/
theorem twoLevel_relaxationRate_le :
    (levelRates c 0 1 + levelRates c 1 0) / 2
      ≤ (levelRates c 0 0 + levelRates c 0 1 + levelRates c 1 0 + levelRates c 1 1) / 2 := by
  have h0 : 0 ≤ levelRates c 0 0 := sq_nonneg _
  have h1 : 0 ≤ levelRates c 1 1 := sq_nonneg _
  linarith

/-- **Spontaneous emission**: without absorption the excited population decays exponentially. -/
theorem spontaneousEmission (h : IsGenerator f (levelGenerator b E c))
    (hup : levelRates c 0 1 = 0) (ρ : DensityOperator H) (t : ℝ≥0) :
    population b (f t ρ) 1
      = population b ρ 1 * Real.exp (-(levelRates c 1 0 * t)) := by
  have h1 := twoLevel_population b E c h ρ t
  simpa only [hup, zero_div, zero_add, sub_zero] using h1

/-- **A thermal bath**: if the rates of absorption and emission have the ratio `e^{-βω}`, the
excited population relaxes to its value `e^{-βω} / (1 + e^{-βω})` in the Gibbs state. -/
theorem thermal_population (h : IsGenerator f (levelGenerator b E c)) {β ω : ℝ}
    (hr : levelRates c 0 1 = Real.exp (-(β * ω)) * levelRates c 1 0)
    (ρ : DensityOperator H) (t : ℝ≥0) :
    let q := Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω)))
    population b (f t ρ) 1
      = q + (population b ρ 1 - q)
        * Real.exp (-((1 + Real.exp (-(β * ω))) * levelRates c 1 0 * t)) := by
  intro q
  have h1 := twoLevel_population b E c h ρ t
  have h2 : levelRates c 0 1 + levelRates c 1 0
      = (1 + Real.exp (-(β * ω))) * levelRates c 1 0 := by
    rw [hr]
    ring
  by_cases hdown : levelRates c 1 0 = 0
  · -- without any jumps both sides are constant
    simp only [hr, hdown, mul_zero, add_zero, zero_div, sub_zero, zero_mul, neg_zero,
      Real.exp_zero, mul_one, zero_add] at h1 ⊢
    rw [h1, add_sub_cancel]
  have h3 : levelRates c 0 1 / (levelRates c 0 1 + levelRates c 1 0) = q := by
    rw [h2, hr, mul_div_mul_right _ _ hdown]
  rw [h3, h2] at h1
  exact h1

end PhysicsMath.QuantumMechanics.OpenSystems
