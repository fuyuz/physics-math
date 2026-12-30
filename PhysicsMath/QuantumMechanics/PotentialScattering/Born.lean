module

public import PhysicsMath.ClassicalMechanics.Scattering.CrossSection
public import PhysicsMath.Mathematics.YukawaFourier
public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteredWave

/-!
# The Born approximation, and Rutherford's cross section

The Born approximation replaces the wave in the scattering amplitude by the incoming wave,
`f_B = -(1/4π) ∫ e^{-ik(m - n)·y} U(y) dy`. If `q = sup_x ∫ |U|/(4π|x-y|) < 1`, the error is at
most `q/(4π(1 - q)) ∫ |U|`.

For the potential `V = g e^{-μr}/r` of Yukawa, `f_B = -(2Mg/ħ²)/(μ² + |k(m - n)|²)`. For
`μ → 0` the cross section `|f_B|²` becomes **exactly** Rutherford's classical cross section of
`ClassicalMechanics/Scattering/CrossSection.lean`, `(g/4E)²/sin⁴(θ/2)`, at the energy
`E = ħ²k²/2M`.

## Physical assumptions
Those of `LippmannSchwinger.lean`. Yukawa's potential has no compact support and is singular at
the origin; for it only the integral `f_B` is computed, not that it approximates a solution. The
limit `μ → 0` is a limit of this integral, not a theory of Coulomb scattering.

## Main definitions
- `bornAmplitude U k n m`

## Main results
- `IsScatteringWave.norm_sub_bornAmplitude_le`
- `bornAmplitude_yukawa`, `tendsto_normSq_bornAmplitude_yukawa`

## References
- M. Born, *Zur Quantenmechanik der Stoßvorgänge*, Z. Phys. **37**, 863 (1926)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §126
-/

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped Real Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics ClassicalMechanics.Scattering

local notation "ℝ³" => (Fin 3 → ℝ)

/-- **The first Born approximation** of the scattering amplitude for the incoming direction `n`
and the outgoing direction `m`: the wave is replaced by the incoming wave. -/
noncomputable def bornAmplitude (U : ℝ³ → ℝ) (k : ℝ) (n m : ℝ³) : ℂ :=
  scatteringAmplitude U k (planeWave k n) m

/-- **The error of the Born approximation**: at most `q/(4π(1-q)) ∫ |U|`. -/
theorem IsScatteringWave.norm_sub_bornAmplitude_le {U : ℝ³ → ℝ} {k q : ℝ} {n : ℝ³} {ψ : ℝ³ → ℂ}
    (h : IsScatteringWave U k n ψ) (hU : Continuous U) (hs : HasCompactSupport U)
    (hq : ∀ x, ∫ y, newtonKernel (x - y) * |U y| ≤ q) (hq1 : q < 1) (m : ℝ³) :
    ‖scatteringAmplitude U k ψ m - bornAmplitude U k n m‖
      ≤ q / (4 * π * (1 - q)) * ∫ y, |U y| := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  obtain ⟨φ, -, hb, huniq⟩ := existsUnique_isScatteringWave hU hs hq hq1 k n
  have hψ : ∀ x, ‖ψ x‖ ≤ 1 / (1 - q) := by
    rw [huniq ψ h]
    exact hb
  have diff : ∀ y, ‖ψ y - planeWave k n y‖ ≤ q / (1 - q) := by
    intro y
    rw [h.equation y, sub_sub_cancel_left, norm_neg, div_eq_inv_mul, inv_eq_one_div]
    refine (norm_integral_greenKernel_le hU hs k (fun z _ => hψ z) y).trans ?_
    exact mul_le_mul_of_nonneg_left (hq y) (one_div_nonneg.2 h1q.le)
  have int : ∀ χ : ℝ³ → ℂ, Continuous χ →
      Integrable fun y => planeWave (-k) m y * ((U y : ℂ) * χ y) := fun χ hχ =>
    ((continuous_planeWave (-k) m).mul (continuous_source hU hχ)).integrable_of_hasCompactSupport
      (hasCompactSupport_source hs χ).mul_left
  rw [bornAmplitude, scatteringAmplitude, scatteringAmplitude, ← mul_sub,
    ← integral_sub (int ψ h.continuous) (int _ (continuous_planeWave k n)), norm_mul, norm_neg,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * π))]
  have hUi : Integrable fun y => |U y| := (hU.integrable_of_hasCompactSupport hs).abs
  have key : ‖∫ y, (planeWave (-k) m y * ((U y : ℂ) * ψ y)
        - planeWave (-k) m y * ((U y : ℂ) * planeWave k n y))‖
      ≤ q / (1 - q) * ∫ y, |U y| := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hUi.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_planeWave, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_comm (q / (1 - q))]
    exact mul_le_mul_of_nonneg_left (diff y) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  field_simp

/-! ### Yukawa's potential -/

/-- `U = 2MV/ħ²` for Yukawa's potential `V = g e^{-μr}/r`. -/
noncomputable def yukawaPotential (M ħ g μ : ℝ) (x : ℝ³) : ℝ :=
  2 * M / ħ ^ 2 * (g * Real.exp (-(μ * radius x)) / radius x)

/-- **The Born amplitude of Yukawa's potential**: `-(2Mg/ħ²)/(μ² + |k(m - n)|²)`. -/
theorem bornAmplitude_yukawa (M ħ g : ℝ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) (n m : ℝ³) :
    bornAmplitude (yukawaPotential M ħ g μ) k n m
      = ((-(2 * M * g / ħ ^ 2) / (μ ^ 2 + radius (k • (m - n)) ^ 2) : ℝ) : ℂ) := by
  set q : ℝ³ := k • (m - n) with hq
  have ft : ∫ y : ℝ³, cexp (-(I * (q ⬝ᵥ y : ℝ)))
        * ((Real.exp (-(μ * radius y)) / radius y : ℝ) : ℂ)
      = ((4 * π / (radius q ^ 2 + μ ^ 2) : ℝ) : ℂ) := by
    have h := integral_cexp_inner_mul_exp_neg_div_norm hμ (WithLp.toLp 2 q)
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding] at h
    have nrm : ∀ y : ℝ³, ‖WithLp.toLp 2 y‖ = radius y := fun y => by
      rw [EuclideanSpace.norm_eq, radius, radiusSq]
      simp only [Real.norm_eq_abs, sq_abs]
    have inn : ∀ y : ℝ³, inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 y) = q ⬝ᵥ y := fun y => by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    simp only [nrm, inn] at h
    exact_mod_cast h
  have e : ∀ y, planeWave (-k) m y
        * ((yukawaPotential M ħ g μ y : ℂ) * planeWave k n y)
      = ((2 * M * g / ħ ^ 2 : ℝ) : ℂ) * (cexp (-(I * (q ⬝ᵥ y : ℝ)))
        * ((Real.exp (-(μ * radius y)) / radius y : ℝ) : ℂ)) := by
    intro y
    have h1 : planeWave (-k) m y * planeWave k n y = cexp (-(I * (q ⬝ᵥ y : ℝ))) := by
      rw [planeWave, planeWave, ← exp_add, hq, smul_dotProduct, sub_dotProduct, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← h1, yukawaPotential]
    push_cast
    ring
  rw [bornAmplitude, scatteringAmplitude]
  simp only [e, integral_const_mul, ft]
  rw [← ofReal_neg, ← ofReal_mul, ← ofReal_mul]
  congr 1
  field_simp
  ring

/-- **Rutherford's formula from the Born approximation**: for `μ → 0` the cross section
`|f_B|²` of Yukawa's potential tends to the classical cross section `(c/2)²/sin⁴(θ/2)`, where
`c = |g|/(2E)` is computed with the velocity `ħk/M`. -/
theorem tendsto_normSq_bornAmplitude_yukawa {M ħ k : ℝ} (hM : 0 < M) (hħ : ħ ≠ 0) (hk : k ≠ 0)
    (g : ℝ) {n m : ℝ³} (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) (hmn : m ≠ n)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = |ħ * k / M|) :
    Tendsto (fun μ => ‖bornAmplitude (yukawaPotential M ħ g μ) k n m‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((halfAxis M g v / 2) ^ 2
        / Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 n) (WithLp.toLp 2 m) / 2) ^ 4)) := by
  set θ := InnerProductGeometry.angle (WithLp.toLp 2 n) (WithLp.toLp 2 m) with hθ
  have inn : ∀ a b : ℝ³, inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = a ⬝ᵥ b := fun a b => by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have unit : ∀ a : ℝ³, a ⬝ᵥ a = 1 → ‖WithLp.toLp 2 a‖ = 1 := fun a ha => by
    rw [norm_eq_sqrt_real_inner, inn, ha, Real.sqrt_one]
  have hcos : Real.cos θ = n ⬝ᵥ m := by
    rw [hθ, InnerProductGeometry.cos_angle, inn, unit n hn, unit m hm, mul_one, div_one]
  have hsin : radiusSq (m - n) = 4 * Real.sin (θ / 2) ^ 2 := by
    have h1 : radiusSq (m - n) = 2 - 2 * (n ⬝ᵥ m) := by
      have e : radiusSq (m - n) = (m - n) ⬝ᵥ (m - n) := by
        rw [radiusSq, dotProduct]
        exact Finset.sum_congr rfl fun i _ => sq _
      rw [e, sub_dotProduct, dotProduct_sub, dotProduct_sub, hn, hm, dotProduct_comm m n]
      ring
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h2
    rw [h1, ← hcos, h2]
    linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (θ / 2)
  have hr : 0 < radius (m - n) :=
    lt_of_le_of_ne (radius_nonneg _) fun h => hmn (sub_eq_zero.1 (radius_eq_zero.1 h.symm))
  have hs : Real.sin (θ / 2) ≠ 0 := fun h0 => by
    have h1 := radius_sq (m - n)
    rw [hsin, h0] at h1
    exact (pow_pos hr 2).ne' (by rw [h1]; ring)
  have hq : radius (k • (m - n)) ^ 2 = 4 * k ^ 2 * Real.sin (θ / 2) ^ 2 := by
    rw [radius_smul, mul_pow, sq_abs, radius_sq, hsin]
    ring
  have hq0 : radius (k • (m - n)) ^ 2 ≠ 0 := by
    rw [hq]
    positivity
  have lim : Tendsto (fun μ : ℝ => (-(2 * M * g / ħ ^ 2)
        / (μ ^ 2 + radius (k • (m - n)) ^ 2)) ^ 2) (𝓝[>] 0)
      (𝓝 ((-(2 * M * g / ħ ^ 2) / (0 ^ 2 + radius (k • (m - n)) ^ 2)) ^ 2)) :=
    ((tendsto_const_nhds.div (((tendsto_id.pow 2).add tendsto_const_nhds))
      (by rwa [zero_pow two_ne_zero, zero_add])).pow 2).mono_left nhdsWithin_le_nhds
  have val : (-(2 * M * g / ħ ^ 2) / (0 ^ 2 + radius (k • (m - n)) ^ 2)) ^ 2
      = (halfAxis M g v / 2) ^ 2 / Real.sin (θ / 2) ^ 4 := by
    have e : halfAxis M g v = |g| / (M * (ħ * k / M) ^ 2) := by
      rw [halfAxis, hv, sq_abs]
    have hM' := hM.ne'
    rw [e, zero_pow two_ne_zero, zero_add, hq]
    field_simp
    rw [sq_abs]
    ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  rw [bornAmplitude_yukawa M ħ g hμ, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end PhysicsMath.QuantumMechanics.PotentialScattering
