module

public import PhysicsMath.Mathematics.LegendrePolynomials
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.SphereZonal
public import PhysicsMath.QuantumMechanics.PotentialScattering.EffectiveRange

/-!
# Sums of partial waves, and two identical particles

The scattering amplitude with finitely many partial waves,

`f(θ) = (1/k) ∑_{l < L} (2l + 1) e^{iδ_l} sin δ_l P_l(cos θ)`,

has the total cross section `σ = (4π/k²) ∑ (2l + 1) sin² δ_l`, fulfils the optical theorem
`σ = (4π/k) Im f(0)`, and each partial wave contributes at most `4π(2l + 1)/k²`.

Two identical particles that scatter only in the s-wave: bosons have the cross section
`8π sin² δ₀/k²`, which tends to `8πa²`, and fermions in the same spin state do not scatter.

## Physical assumptions
- The form of the amplitude as a sum of partial waves with real phases `δ_l`. It is not derived
  here from the Schrödinger equation.
- For identical particles: the amplitude is `f(θ) + f(π - θ)` for bosons and `f(θ) - f(π - θ)`
  for fermions in the same spin state, and each pair is counted once, which gives the factor `1/2`.
These describe the system; no postulate is added.

## Main definitions
- `partialWaveAmplitude k δ L x`, with `x = cos θ`
- `identicalCrossSection ε F`

## Main results
- `integral_sphere_partialWaveAmplitude`, `optical_theorem_partialWaves`
- `partialWave_crossSection_le`
- `identicalCrossSection_sWave_boson`, `identicalCrossSection_sWave_fermion`
- `tendsto_identicalCrossSection_boson`

## Not covered
The completeness of the partial waves: that the amplitude of a spherical potential is the sum of
its partial waves.

## References
- H. Faxén, J. Holtsmark, *Beitrag zur Theorie des Durchganges langsamer Elektronen durch Gase*,
  Z. Phys. **45**, 307 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §123 and §137
-/

@[expose] public section

open MeasureTheory Set Filter Complex Polynomial
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

/-- The coefficient of `P_l` in the amplitude, `(2l + 1) e^{iδ_l} sin δ_l`. -/
noncomputable def partialWaveCoeff (δ : ℕ → ℝ) (l : ℕ) : ℂ :=
  (2 * l + 1 : ℝ) * exp (I * δ l) * (Real.sin (δ l) : ℂ)

/-- **The amplitude with the partial waves `l < L`** at `x = cos θ`. -/
noncomputable def partialWaveAmplitude (k : ℝ) (δ : ℕ → ℝ) (L : ℕ) (x : ℝ) : ℂ :=
  (1 / k : ℝ) * ∑ l ∈ Finset.range L, partialWaveCoeff δ l * (((legendrePoly l).eval x : ℝ) : ℂ)

private theorem continuous_partialWaveAmplitude (k : ℝ) (δ : ℕ → ℝ) (L : ℕ) :
    Continuous (partialWaveAmplitude k δ L) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_ofReal.comp (Polynomial.continuous _)))

private theorem norm_sq_partialWaveCoeff (δ : ℕ → ℝ) (l : ℕ) :
    ‖partialWaveCoeff δ l‖ ^ 2 = (2 * l + 1) ^ 2 * Real.sin (δ l) ^ 2 := by
  rw [partialWaveCoeff, norm_mul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l + 1), Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

private theorem integral_normSq_amplitude (k : ℝ) (δ : ℕ → ℝ) (L : ℕ) :
    ∫ x in (-1 : ℝ)..1, ‖partialWaveAmplitude k δ L x‖ ^ 2
      = 2 / k ^ 2 * ∑ l ∈ Finset.range L, (2 * l + 1) * Real.sin (δ l) ^ 2 := by
  set P : ℕ → ℝ → ℝ := fun l x => (legendrePoly l).eval x with hP
  set c := partialWaveCoeff δ with hc
  have hPc : ∀ l, Continuous (P l) := fun l => Polynomial.continuous _
  apply ofReal_injective
  have e : ∀ x, ((‖partialWaveAmplitude k δ L x‖ ^ 2 : ℝ) : ℂ)
      = ((1 / k ^ 2 : ℝ) : ℂ) * ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range L,
          c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ) := by
    intro x
    rw [ofReal_pow, ← mul_conj', partialWaveAmplitude, map_mul, map_sum, conj_ofReal,
      mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    · push_cast
      ring
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, conj_ofReal, ofReal_mul]
    ring
  have hi : ∀ l m, IntervalIntegrable
      (fun x => c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ)) volume (-1) 1 := fun l m =>
    (continuous_const.mul
      (continuous_ofReal.comp ((hPc l).mul (hPc m)))).intervalIntegrable _ _
  have term : ∀ l m, ∫ x in (-1 : ℝ)..1, c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ)
      = c l * conj (c m) * ((if l = m then (2 : ℝ) / (2 * l + 1) else 0 : ℝ) : ℂ) := by
    intro l m
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_legendrePoly_mul]
  rw [← intervalIntegral.integral_ofReal]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun l _ => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.range L) fun m _ => hi l m]
  have inner_sum : ∀ l ∈ Finset.range L,
      ∫ x in (-1 : ℝ)..1, ∑ m ∈ Finset.range L, c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ)
        = ((2 * ((2 * l + 1) * Real.sin (δ l) ^ 2) : ℝ) : ℂ) := by
    intro l hl
    rw [intervalIntegral.integral_finsetSum fun m _ => hi l m]
    simp only [term, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      ite_eq_left hl]
    rw [mul_conj', ← ofReal_pow, hc, norm_sq_partialWaveCoeff, ← ofReal_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl inner_sum, ← ofReal_sum, ← ofReal_mul, ← Finset.mul_sum]
  congr 1
  ring

/-- **The total cross section** of the partial waves: `σ = (4π/k²) ∑ (2l + 1) sin² δ_l`. -/
theorem integral_sphere_partialWaveAmplitude (k : ℝ) (δ : ℕ → ℝ) (L : ℕ) {a : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) :
    ∫ m, ‖partialWaveAmplitude k δ L (m ⬝ᵥ a)‖ ^ 2 ∂sphereMeasure 3
      = 4 * π / k ^ 2 * ∑ l ∈ Finset.range L, (2 * l + 1) * Real.sin (δ l) ^ 2 := by
  rw [integral_sphere_zonal ha (f := fun x => ‖partialWaveAmplitude k δ L x‖ ^ 2)
    ((continuous_partialWaveAmplitude k δ L).norm.pow 2), integral_normSq_amplitude]
  ring

/-- **The optical theorem** for partial waves: `σ = (4π/k) Im f(θ = 0)`. -/
theorem optical_theorem_partialWaves {k : ℝ} (hk : k ≠ 0) (δ : ℕ → ℝ) (L : ℕ) {a : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) :
    ∫ m, ‖partialWaveAmplitude k δ L (m ⬝ᵥ a)‖ ^ 2 ∂sphereMeasure 3
      = 4 * π / k * (partialWaveAmplitude k δ L 1).im := by
  have h : (partialWaveAmplitude k δ L 1).im
      = 1 / k * ∑ l ∈ Finset.range L, (2 * l + 1) * Real.sin (δ l) ^ 2 := by
    rw [partialWaveAmplitude, im_ofReal_mul, im_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [legendrePoly_eval_one, ofReal_one, mul_one, partialWaveCoeff, im_mul_ofReal, im_ofReal_mul,
      mul_comm I, exp_ofReal_mul_I_im]
    ring
  rw [integral_sphere_partialWaveAmplitude k δ L ha, h]
  field_simp

/-- **The unitarity bound**: a partial wave contributes at most `4π(2l + 1)/k²`. -/
theorem partialWave_crossSection_le (k : ℝ) (δ : ℕ → ℝ) (l : ℕ) :
    4 * π / k ^ 2 * ((2 * l + 1) * Real.sin (δ l) ^ 2) ≤ 4 * π * (2 * l + 1) / k ^ 2 := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg k)
  exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)

/-! ### Two identical particles -/

/-- The total cross section of two identical particles with the amplitude `F(cos θ)` of
distinguishable particles: `ε = 1` for bosons, `ε = -1` for fermions in the same spin state.
The factor `1/2` counts each pair of final directions once. -/
noncomputable def identicalCrossSection (ε : ℝ) (F : ℝ → ℂ) (a : Fin 3 → ℝ) : ℝ :=
  1 / 2 * ∫ m, ‖F (m ⬝ᵥ a) + ε * F (-(m ⬝ᵥ a))‖ ^ 2 ∂sphereMeasure 3

private theorem partialWaveAmplitude_one (k : ℝ) (δ : ℕ → ℝ) (x : ℝ) :
    partialWaveAmplitude k δ 1 x = (1 / k : ℝ) * (exp (I * δ 0) * (Real.sin (δ 0) : ℂ)) := by
  rw [partialWaveAmplitude, Finset.sum_range_one, legendrePoly_zero, eval_one, ofReal_one,
    mul_one, partialWaveCoeff]
  simp

/-- **Identical bosons** in the s-wave: `σ = 8π sin² δ₀/k²`. -/
theorem identicalCrossSection_sWave_boson (k : ℝ) (δ : ℕ → ℝ) (a : Fin 3 → ℝ) :
    identicalCrossSection 1 (partialWaveAmplitude k δ 1) a = 2 * sWaveCrossSection k (δ 0) := by
  have e : ‖(1 / k : ℝ) * (exp (I * δ 0) * (Real.sin (δ 0) : ℂ))
      + (1 : ℝ) * ((1 / k : ℝ) * (exp (I * δ 0) * (Real.sin (δ 0) : ℂ)))‖ ^ 2
      = 4 * (Real.sin (δ 0) ^ 2 / k ^ 2) := by
    rw [ofReal_one, one_mul, ← two_mul, norm_mul, norm_mul, norm_mul, mul_comm I,
      norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_two,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp only [identicalCrossSection, partialWaveAmplitude_one, e, integral_const,
    sphereMeasure_three_real_univ, smul_eq_mul, sWaveCrossSection]
  ring

/-- **Identical fermions** in the same spin state do not scatter in the s-wave. -/
theorem identicalCrossSection_sWave_fermion (k : ℝ) (δ : ℕ → ℝ) (a : Fin 3 → ℝ) :
    identicalCrossSection (-1) (partialWaveAmplitude k δ 1) a = 0 := by
  simp [identicalCrossSection, partialWaveAmplitude_one]

/-- **Slow identical bosons** in a potential of short range with the scattering length `a_s`:
`σ → 8π a_s²`. -/
theorem tendsto_identicalCrossSection_boson {P : ShortRangePotential} {as : ℝ}
    (h : P.IsScatteringLength as) {δ : ℝ → ℕ → ℝ} (hδ : ∀ k, 0 < k → P.IsPhaseShift k (δ k 0))
    (a : Fin 3 → ℝ) :
    Tendsto (fun k => identicalCrossSection 1 (partialWaveAmplitude k (δ k) 1) a) (𝓝[>] 0)
      (𝓝 (8 * π * as ^ 2)) := by
  simp only [identicalCrossSection_sWave_boson]
  rw [show 8 * π * as ^ 2 = 2 * (4 * π * as ^ 2) by ring]
  exact (P.tendsto_sWaveCrossSection h hδ).const_mul 2

end PhysicsMath.QuantumMechanics.PotentialScattering
