module

public import PhysicsMath.ParticlePhysics.VacuumPolarization.Renormalized

/-!
# The chain of loops and the renormalization of the charge

The loop repeats along the line of the photon: the full propagator `D` obeys Dyson's equation
`D = D₀ + D₀ (iΠ) D` with the free propagator `D₀^{μν} = -i η^{μν}/q²` and the self-energy
`Π_{μν}` with `Π^{μν} = (q² η^{μν} - q^μ q^ν) Π(q²)`. It has exactly one solution, and between
conserved currents it is the free propagator divided by `1 - Π(q²)`: the photon gets no mass.

The function `Π` is proportional to the bare `α₀`, and the regulators disappear into the measured
charge `1/α = 1/α₀ - Π(0)/α₀`:

`α₀/(1 - Π_{α₀}(q²)) = α/(1 - (Π_α(q²) - Π_α(0)))`.

For a fixed bare `α₀ > 0` the measured `α` tends to zero as the masses of the regulators tend to
infinity. This holds for the sum of these loops only, not for quantum electrodynamics as a whole.

## Physical assumptions
The sum of the chain of loops (Dyson's equation) and the loop of `Tensor.lean` are inputs that
describe the interaction; no postulate is added.

## Main definitions
- `freePropagator q`, `selfEnergyLow q P`

## Main results
- `existsUnique_dysonEquation`, `dysonEquation_between_currents`
- `eventually_renormalizedPolarization_ne_one`: no new pole at small `q²`
- `charge_renormalization`
- `tendsto_measuredCoupling_zero`

## References
- F. J. Dyson, *The S Matrix in Quantum Electrodynamics*, Phys. Rev. 75, 1736 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski
open scoped Real Topology

/-! ### The chain of loops -/

/-- The free propagator `D₀^{μν} = -i η^{μν}/q²` of the photon, in Feynman's gauge. -/
noncomputable def freePropagator (q : FourVector) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν => -I * metric μ ν / minkowski q q

/-- The self-energy with lower indices, `Π_{μν} = η_μμ η_νν (q² η^{μν} - q^μ q^ν) P`, where `P`
is the value of the polarization function. -/
def selfEnergyLow (q : FourVector) (P : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν => ((metricSign μ * metricSign ν * transverseTensor q μ ν : ℝ) : ℂ) * P

/-- The projector `q^μ q_ν / q²`. -/
private noncomputable def longitudinal (q : FourVector) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν => ((q μ * (metricSign ν * q ν) / minkowski q q : ℝ) : ℂ)

private theorem sum_sign_mul (q : FourVector) :
    ∑ α, metricSign α * q α * q α = minkowski q q := by
  rw [minkowski_apply, Fin.sum_univ_four]
  simp [metricSign]
  ring

private theorem longitudinal_mul_self {q : FourVector} (hq : minkowski q q ≠ 0) :
    longitudinal q * longitudinal q = longitudinal q := by
  ext μ ν
  have h : ∀ α : Fin 4, q μ * (metricSign α * q α) / minkowski q q
      * (q α * (metricSign ν * q ν) / minkowski q q)
      = (metricSign α * q α * q α)
        * (q μ * (metricSign ν * q ν) / minkowski q q ^ 2) := fun α => by
    field_simp
  simp only [longitudinal, Matrix.mul_apply, Matrix.of_apply, ← ofReal_mul, ← ofReal_sum, h,
    ← Finset.sum_mul, sum_sign_mul]
  congr 1
  field_simp

private theorem freePropagator_mul_selfEnergy {q : FourVector} (hq : minkowski q q ≠ 0)
    (P : ℂ) : freePropagator q * (I • selfEnergyLow q P) = P • (1 - longitudinal q) := by
  ext μ ν
  have h1 : ∀ α, -I * metric μ α / minkowski q q
      * (I * (((metricSign α * metricSign ν * transverseTensor q α ν : ℝ) : ℂ) * P))
      = if α = μ then ((metricSign μ * (metricSign μ * metricSign ν * transverseTensor q μ ν)
          / minkowski q q : ℝ) : ℂ) * P else 0 := by
    intro α
    by_cases h : α = μ
    · subst h
      rw [ite_eq_left rfl, metric, ite_eq_left rfl]
      push_cast
      field_simp
      rw [I_sq]
      ring
    · rw [ite_eq_right h, metric, ite_eq_right (Ne.symm h)]
      simp
  have h2 : metricSign μ * (metricSign μ * metricSign ν * transverseTensor q μ ν)
      / minkowski q q = (if μ = ν then 1 else 0)
        - q μ * (metricSign ν * q ν) / minkowski q q := by
    have hμ := metricSign_mul_self μ
    have hν := metricSign_mul_self ν
    rw [← mul_assoc, ← mul_assoc, hμ, one_mul, transverseTensor, metric]
    split_ifs with h
    · subst h
      field_simp
      linear_combination minkowski q q * hμ
    · field_simp
      ring
  simp only [freePropagator, selfEnergyLow, longitudinal, Matrix.mul_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h2,
    Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

/-- The inverse of `1 - D₀ (iΠ)`. -/
private theorem inverse_dyson {q : FourVector} (hq : minkowski q q ≠ 0) {P : ℂ} (hP : P ≠ 1) :
    (1 - P • (1 - longitudinal q)) * ((1 - P)⁻¹ • (1 - longitudinal q) + longitudinal q) = 1 ∧
      ((1 - P)⁻¹ • (1 - longitudinal q) + longitudinal q) * (1 - P • (1 - longitudinal q))
        = 1 := by
  have h0 : (1 : ℂ) - P ≠ 0 := sub_ne_zero.2 hP.symm
  set L := longitudinal q with hL
  have hLL : L * L = L := longitudinal_mul_self hq
  have hMM : (1 - L) * (1 - L) = 1 - L := by
    simp [sub_mul, mul_sub, hLL]
  have hML : (1 - L) * L = 0 := by rw [sub_mul, one_mul, hLL, sub_self]
  have hLM : L * (1 - L) = 0 := by rw [mul_sub, mul_one, hLL, sub_self]
  have eA : 1 - P • (1 - L) = (1 - P) • (1 - L) + L := by
    rw [sub_smul, one_smul]
    abel
  rw [eA]
  constructor
  all_goals
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM, hML, hLM, hLL,
      smul_zero, add_zero, zero_add]
  · rw [inv_mul_cancel₀ h0, one_smul, sub_add_cancel]
  · rw [mul_inv_cancel₀ h0, one_smul, sub_add_cancel]

private theorem dyson_iff {q : FourVector} (hq : minkowski q q ≠ 0) {P : ℂ} (hP : P ≠ 1)
    (D : Matrix (Fin 4) (Fin 4) ℂ) :
    D = freePropagator q + freePropagator q * (I • selfEnergyLow q P) * D ↔
      D = ((1 - P)⁻¹ • (1 - longitudinal q) + longitudinal q) * freePropagator q := by
  obtain ⟨hAB, hBA⟩ := inverse_dyson hq hP
  rw [freePropagator_mul_selfEnergy hq]
  set A := 1 - P • (1 - longitudinal q) with hA
  set B := (1 - P)⁻¹ • (1 - longitudinal q) + longitudinal q
  have h : D = freePropagator q + P • (1 - longitudinal q) * D ↔ A * D = freePropagator q := by
    rw [hA, sub_mul, one_mul, sub_eq_iff_eq_add]
  rw [h]
  constructor
  · intro h1
    rw [← h1, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  · intro h1
    rw [h1, ← Matrix.mul_assoc, hAB, Matrix.one_mul]

/-- **Dyson's equation for the full propagator has exactly one solution**, for `q² ≠ 0` and
`Π(q²) ≠ 1`. -/
theorem existsUnique_dysonEquation {q : FourVector} (hq : minkowski q q ≠ 0) {P : ℂ}
    (hP : P ≠ 1) : ∃! D : Matrix (Fin 4) (Fin 4) ℂ,
      D = freePropagator q + freePropagator q * (I • selfEnergyLow q P) * D :=
  ⟨_, (dyson_iff hq hP _).2 rfl, fun _ h => (dyson_iff hq hP _).1 h⟩

/-- **Between conserved currents the full propagator is the free one divided by `1 - Π(q²)`**:
for the solution `D` of Dyson's equation and a current with `q_μ J^μ = 0`,
`J_μ D^{μν} J'_ν = J_μ D₀^{μν} J'_ν / (1 - Π(q²))`. -/
theorem dysonEquation_between_currents {q : FourVector} (hq : minkowski q q ≠ 0) {P : ℂ}
    (hP : P ≠ 1) {D : Matrix (Fin 4) (Fin 4) ℂ}
    (hD : D = freePropagator q + freePropagator q * (I • selfEnergyLow q P) * D)
    {J J' : Fin 4 → ℂ} (hJ : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * J μ = 0) :
    (fun μ => (metricSign μ : ℂ) * J μ) ⬝ᵥ D *ᵥ (fun ν => (metricSign ν : ℂ) * J' ν)
      = (1 - P)⁻¹ * ((fun μ => (metricSign μ : ℂ) * J μ)
        ⬝ᵥ freePropagator q *ᵥ (fun ν => (metricSign ν : ℂ) * J' ν)) := by
  set Jl : Fin 4 → ℂ := fun μ => (metricSign μ : ℂ) * J μ with hJl
  have hL : Jl ᵥ* longitudinal q = 0 := by
    funext ν
    have h : ∀ μ : Fin 4, Jl μ * ((q μ * (metricSign ν * q ν) / minkowski q q : ℝ) : ℂ)
        = (((metricSign μ * q μ : ℝ) : ℂ) * J μ)
          * ((metricSign ν * q ν / minkowski q q : ℝ) : ℂ) := fun μ => by
      rw [hJl]
      push_cast
      ring
    simp only [vecMul, dotProduct, longitudinal, Matrix.of_apply, h, ← Finset.sum_mul, hJ,
      zero_mul, Pi.zero_apply]
  have hB : Jl ᵥ* ((1 - P)⁻¹ • (1 - longitudinal q) + longitudinal q) = (1 - P)⁻¹ • Jl := by
    rw [vecMul_add, vecMul_smul, vecMul_sub, vecMul_one, hL, sub_zero, add_zero]
  rw [(dyson_iff hq hP D).1 hD, ← mulVec_mulVec, dotProduct_mulVec, hB, smul_dotProduct,
    smul_eq_mul]

/-- **The photon gets no mass**: near `q² = 0` the renormalized function is not `1`, so the chain
of loops adds no pole there, and the pole of the free propagator stays at `q² = 0`. -/
theorem eventually_renormalizedPolarization_ne_one (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    ∀ᶠ q2 in 𝓝 (0 : ℝ), renormalizedPolarization α m q2 ≠ 1 := by
  have h0 : Tendsto (renormalizedPolarization α m) (𝓝 0) (𝓝 0) := by
    have hbig : Tendsto (renormalizedPolarization α m) (𝓝 0)
        (𝓝 (2 * α / π * ∫ x in (0 : ℝ)..1, (0 : ℝ))) := by
      refine Tendsto.const_mul _ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_)
      · exact Eventually.of_forall fun q2 => (by
          have : Measurable fun x : ℝ =>
              x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2) := by
            fun_prop
          exact this.aestronglyMeasurable)
      · have hm2 : 0 < m ^ 2 := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hm2] with q2 hq2
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hq2
        refine ae_of_all _ fun x hx => ?_
        rw [uIoc_of_le zero_le_one] at hx
        have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (sub_nonneg.2 hx.2)
        have h4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        set y := x * (1 - x) * q2 / m ^ 2 with hy
        have hy2 : |y| ≤ 1 / 4 := by
          rw [hy, abs_div, abs_mul, abs_of_nonneg h1, abs_of_pos hm2, div_le_iff₀ hm2]
          exact mul_le_mul h4 hq2.le (abs_nonneg _) (by norm_num)
        have h5 : 0 < 1 - y := by linarith [le_abs_self y]
        have hlog : |Real.log (1 - y)| ≤ 1 := by
          have hup := Real.log_le_sub_one_of_pos h5
          have hlo := Real.one_sub_inv_le_log_of_pos h5
          have h6 : (1 - y)⁻¹ ≤ 2 := by
            refine inv_le_of_inv_le₀ two_pos ?_
            linarith [le_abs_self y]
          exact abs_le.2 ⟨by linarith, by linarith [neg_abs_le y]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hlog
      · refine ae_of_all _ fun x _ => ?_
        have h : ContinuousAt (fun q2 : ℝ =>
            x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2)) 0 := by
          refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) ?_)
          simp
        simpa using h.tendsto
    simpa using hbig
  exact h0.eventually_ne zero_ne_one

/-! ### The renormalization of the charge -/

variable {ι : Type*} [Fintype ι] (c m : ι → ℝ)

/-- The polarization function is proportional to the coupling. -/
theorem regulatedPolarization_eq_mul (α q2 : ℝ) :
    regulatedPolarization α c m q2 = α * regulatedPolarization 1 c m q2 := by
  simp only [regulatedPolarization, speciesPolarization, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The regulators disappear into the measured charge**: with `α = α₀/(1 - Π_{α₀}(0))`,
equivalently `1/α = 1/α₀ - Π_{α₀}(0)/α₀`, one has exactly
`α₀/(1 - Π_{α₀}(q²)) = α/(1 - (Π_α(q²) - Π_α(0)))`. -/
theorem charge_renormalization {α₀ q2 : ℝ}
    (h0 : 1 - regulatedPolarization α₀ c m 0 ≠ 0) :
    let α := α₀ / (1 - regulatedPolarization α₀ c m 0)
    1 / α = 1 / α₀ - regulatedPolarization α₀ c m 0 / α₀ ∧
      α₀ / (1 - regulatedPolarization α₀ c m q2)
        = α / (1 - (regulatedPolarization α c m q2 - regulatedPolarization α c m 0)) := by
  intro α
  constructor
  · simp only [α, one_div_div, sub_div]
  · set P0 := regulatedPolarization 1 c m 0 with hP0
    set P := regulatedPolarization 1 c m q2 with hP
    have e0 : regulatedPolarization α₀ c m 0 = α₀ * P0 := regulatedPolarization_eq_mul c m _ _
    have e1 : regulatedPolarization α₀ c m q2 = α₀ * P := regulatedPolarization_eq_mul c m _ _
    have e2 : 1 - (regulatedPolarization α c m q2 - regulatedPolarization α c m 0)
        = (1 - α₀ * P) / (1 - α₀ * P0) := by
      rw [e0] at h0
      rw [regulatedPolarization_eq_mul c m α q2, regulatedPolarization_eq_mul c m α 0, ← hP,
        ← hP0]
      simp only [α, e0]
      field_simp
      ring
    rw [e2, e1]
    rw [e0] at h0
    simp only [α, e0]
    rw [div_div_div_cancel_right₀ h0]

/-- **For a fixed bare coupling the measured one tends to zero** as the masses of the regulators,
`m₁² = a Λ²`, `m₂² = b Λ²`, tend to infinity. This holds for the sum of these loops only. -/
theorem tendsto_measuredCoupling_zero {me a b α₀ : ℝ} (hme : me ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hα : 0 < α₀) :
    Tendsto (fun Λ : ℝ => α₀ / (1 - (speciesPolarization α₀ me 0 + regulatedPolarization α₀
        ![(b * Λ ^ 2 - me ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2),
          (me ^ 2 - a * Λ ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2)] ![√a * Λ, √b * Λ] 0))) atTop
      (𝓝 0) := by
  have h := tendsto_regulatedPolarization_zero_add_log hme ha hb hab α₀
  have hlog : Tendsto (fun Λ : ℝ => α₀ / (3 * π) * Real.log (Λ ^ 2 / me ^ 2)) atTop atTop := by
    have hme2 : 0 < me ^ 2 := by positivity
    exact (Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const
      hme2)).const_mul_atTop (div_pos hα (by positivity))
  refine Tendsto.const_div_atTop ?_ α₀
  -- `1 - Π(0) = (1 - (Π(0) + (α/3π) log)) + (α/3π) log`
  refine ((h.const_sub 1).add_atTop hlog).congr fun Λ => ?_
  ring

end PhysicsMath.ParticlePhysics.VacuumPolarization
