module

public import PhysicsMath.Mathematics.DiscIntegrals
public import PhysicsMath.Mathematics.PlanarExponential
public import PhysicsMath.Mathematics.NormDerivative

/-!
# The exciton in a plane

The relative motion of an electron and a hole in a two-dimensional layer with the attraction
`-κ/r`: `H = -ħ²Δ/2μ - κ/r`, `μ` the reduced mass (`CentreOfMass.lean` separates this motion). The
plane is `ℂ`.

The energy of states of compact support is at least `-2μκ²/ħ²` times `‖ψ‖²`, and the state
`e^{-2μκr/ħ²}` has exactly this energy. It is four times the energy in space
(`QuantumMechanics/Hydrogen/Stability.lean` has `-μκ²/2ħ²`).

## Physical assumptions
- Electron and hole are particles with effective masses and a Coulomb attraction `κ/r`
  (`κ = e²/4πε` with the dielectric constant of the material), that is, the approximation of
  Wannier. The exchange interaction and the finite thickness of the layer are neglected.
- The energy of a state `ψ` of compact support is `∫ ψ̄ H ψ`.

## Main results
- `integral_conj_mul_planarHamiltonian`: `∫ ψ̄ H ψ = (ħ²/2μ) ∫ |∇ψ|² - κ ∫ |ψ|²/r`
- `le_planarEnergy`: `∫ ψ̄ H ψ ≥ -(2μκ²/ħ²) ‖ψ‖²` for continuously differentiable
  functions of compact support
- `planarEnergy_groundState`: equality for `e^{-2μκr/ħ²}`
- `planarHamiltonian_excitonState`: `r^m e^{imφ} e^{-βr}`, `β = μκ/(ħ²(m + 1/2))`, solves
  `H ψ = -Ry/(m + 1/2)² ψ`, `Ry = μκ²/2ħ²`
- `integrable_normSq_excitonState`: these states can be normalized

Not covered: self-adjointness of `H`, completeness, the other states of the same angular momenta
(with radial nodes).

## References
- M. Shinada, S. Sugano, *Interband Optical Transitions in Extremely Anisotropic Semiconductors. I.
  Bound and Unbound Exciton Absorption*, J. Phys. Soc. Jpn. **21**, 1936 (1966), doi
  10.1143/JPSJ.21.1936
-/

@[expose] public section

open Complex MeasureTheory Set Metric Laplacian PhysicsMath.Mathematics
open scoped ComplexConjugate ContDiff

namespace PhysicsMath.CondensedMatter.Excitons

variable {ħ μ κ : ℝ} {ψ : ℂ → ℂ} {m : ℕ}

/-- `H ψ = -ħ² Δψ/2μ - (κ/r) ψ` in the plane. -/
noncomputable def planarHamiltonian (ħ μ κ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(ħ ^ 2 / (2 * μ) : ℝ) * Δ ψ z - (κ / ‖z‖ : ℝ) * ψ z

/-- The energy `(ħ²/2μ) ∫ |∇ψ|² - κ ∫ |ψ|²/r`. -/
noncomputable def planarEnergy (ħ μ κ : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  ħ ^ 2 / (2 * μ) * (∫ z, planeGradientSq ψ z) - κ * ∫ z, ‖ψ z‖ ^ 2 / ‖z‖

/-- `|ψ|²/r` is integrable for a continuous function of compact support. -/
theorem integrable_normSq_div_norm (h : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable fun z => ‖ψ z‖ ^ 2 / ‖z‖ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  obtain ⟨B, hB⟩ := h.bounded_above_of_compact_support hc
  have h1 : IntegrableOn (fun z : ℂ => B ^ 2 * ‖z‖⁻¹) (ball 0 R) := by
    have h := integrableOn_ball_inv_norm_sub 0 R
    simp only [sub_zero] at h
    exact h.const_mul _
  have h2 : IntegrableOn (fun z => ‖ψ z‖ ^ 2 / ‖z‖) (ball 0 R) := by
    refine h1.mono' ((h.norm.pow 2).measurable.div measurable_norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)
      (inv_nonneg.2 (norm_nonneg _))
  refine h2.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hz (hR h)]
  simp

/-- **The expectation value of the Hamiltonian** is the energy. -/
theorem integral_conj_mul_planarHamiltonian (h : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (ħ μ κ : ℝ) :
    ∫ z, conj (ψ z) * planarHamiltonian ħ μ κ ψ z = planarEnergy ħ μ κ ψ := by
  have hL : Integrable fun z => conj (ψ z) * Δ ψ z := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.mul_right (hc.comp_left (map_zero conj)))
    refine (continuous_conj.comp h.continuous).mul ?_
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    exact (((h.continuous_iteratedFDeriv le_rfl).eval_const _).add
      ((h.continuous_iteratedFDeriv le_rfl).eval_const _))
  have hV : Integrable fun z => ((‖ψ z‖ ^ 2 / ‖z‖ : ℝ) : ℂ) :=
    (integrable_normSq_div_norm h.continuous hc).ofReal
  have e : ∀ z, conj (ψ z) * planarHamiltonian ħ μ κ ψ z
      = -(ħ ^ 2 / (2 * μ) : ℝ) * (conj (ψ z) * Δ ψ z)
        - κ * ((‖ψ z‖ ^ 2 / ‖z‖ : ℝ) : ℂ) := fun z => by
    rw [planarHamiltonian, ofReal_div (‖ψ z‖ ^ 2), ofReal_pow, ← conj_mul', ofReal_div κ]
    ring
  simp only [e]
  rw [integral_sub (hL.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul,
    integral_conj_mul_laplacian h hc, integral_complex_ofReal, planarEnergy]
  push_cast
  ring

/-- **The exciton in the plane is bound by at most `2μκ²/ħ²`**, for every continuously
differentiable function of compact support. -/
theorem le_planarEnergy (hħ : ħ ≠ 0) (hμ : 0 < μ) (h : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    -(2 * μ * κ ^ 2 / ħ ^ 2) * ∫ z, ‖ψ z‖ ^ 2 ≤ planarEnergy ħ μ κ ψ := by
  have h1 := mul_integral_inv_norm_le h hc (2 * μ * κ / ħ ^ 2)
  have hk : 0 ≤ ħ ^ 2 / (2 * μ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have e1 : ħ ^ 2 / (2 * μ) * (2 * μ * κ / ħ ^ 2) = κ := by
    have := hμ.ne'
    field_simp
  have e2 : ħ ^ 2 / (2 * μ) * (2 * μ * κ / ħ ^ 2) ^ 2 = 2 * μ * κ ^ 2 / ħ ^ 2 := by
    have := hμ.ne'
    field_simp
  rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2] at h2
  rw [planarEnergy]
  linarith

/-- The exciton state `r^m e^{imφ} e^{-βr}` with `β = μκ/(ħ²(m + 1/2))`. -/
noncomputable def excitonState (ħ μ κ : ℝ) (m : ℕ) : ℂ → ℂ :=
  powExpNorm m (μ * κ / (ħ ^ 2 * (m + 1 / 2)))

/-- **The exciton states** `H ψ = -Ry/(m + 1/2)² ψ` with `Ry = μκ²/2ħ²`, away from the origin. -/
theorem planarHamiltonian_excitonState (hħ : ħ ≠ 0) (hμ : μ ≠ 0) (κ : ℝ) (m : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    planarHamiltonian ħ μ κ (excitonState ħ μ κ m) z
      = (-(μ * κ ^ 2 / (2 * ħ ^ 2) / (m + 1 / 2) ^ 2) : ℝ) * excitonState ħ μ κ m z := by
  set β := μ * κ / (ħ ^ 2 * (m + 1 / 2)) with hβ
  have hm : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have key : -(ħ ^ 2 / (2 * μ)) * (β ^ 2 - (2 * m + 1) * β / ‖z‖) - κ / ‖z‖
      = -(μ * κ ^ 2 / (2 * ħ ^ 2) / (m + 1 / 2) ^ 2) := by
    rw [hβ]
    field_simp
    ring
  rw [planarHamiltonian, excitonState, ← hβ, laplacian_powExpNorm m β hz, ← key]
  push_cast
  ring

/-- The exciton states are square integrable and do not vanish. -/
theorem integrable_normSq_excitonState (hħ : ħ ≠ 0) (hμ : 0 < μ) (hκ : 0 < κ) (m : ℕ) :
    Integrable (fun z => ‖excitonState ħ μ κ m z‖ ^ 2) ∧
      0 < ∫ z, ‖excitonState ħ μ κ m z‖ ^ 2 := by
  set β := μ * κ / (ħ ^ 2 * (m + 1 / 2)) with hβ
  have hb : 0 < β := by positivity
  have e : ∀ z : ℂ, ‖excitonState ħ μ κ m z‖ ^ 2
      = ‖z‖ ^ (2 * m) * Real.exp (-(2 * β) * ‖z‖) := fun z => by
    rw [excitonState, ← hβ, powExpNorm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← pow_mul, mul_comm m,
      ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  simp only [e]
  have hi := integrable_norm_pow_mul_exp_norm (2 * m) (mul_pos two_pos hb)
  refine ⟨hi, ?_⟩
  have hc : Continuous fun z : ℂ => ‖z‖ ^ (2 * m) * Real.exp (-(2 * β) * ‖z‖) := by fun_prop
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc hi (fun z => by positivity) ?_
  simp

private theorem planeGradientSq_excitonState_zero (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    planeGradientSq (powExpNorm 0 β) z = β ^ 2 * Real.exp (-(2 * β) * ‖z‖) := by
  have hd : ∀ v : ℂ, fderiv ℝ (powExpNorm 0 β) z v
      = ((Real.exp (-β * ‖z‖) * (-β * (inner ℝ z v / ‖z‖)) : ℝ) : ℂ) := fun v => by
    have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z := differentiableAt_id.norm ℝ hz
    have hn' : HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
      Mathematics.hasFDerivAt_norm_of_ne_zero hz
    have h := ofRealCLM.hasFDerivAt.comp z ((hn'.const_mul (-β)).exp)
    have e : powExpNorm 0 β = ofRealCLM ∘ fun w => Real.exp (-β * ‖w‖) := funext fun w => by
      simp [powExpNorm]
    rw [e, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    ring
  have h1 : inner ℝ z 1 = z.re := by simp [Complex.inner]
  have hI : inner ℝ z I = z.im := by simp [Complex.inner]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have he : Real.exp (-β * ‖z‖) ^ 2 = Real.exp (-(2 * β) * ‖z‖) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [planeGradientSq, hd, hd, h1, hI, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, ← he]
  field_simp
  linear_combination β ^ 2 * hsq

/-- **The ground state attains the bound**: for `e^{-2μκr/ħ²}` the energy is
`-(2μκ²/ħ²) ‖ψ‖²`. -/
theorem planarEnergy_groundState (hħ : ħ ≠ 0) (hμ : 0 < μ) (hκ : 0 < κ) :
    planarEnergy ħ μ κ (excitonState ħ μ κ 0)
      = -(2 * μ * κ ^ 2 / ħ ^ 2) * ∫ z, ‖excitonState ħ μ κ 0 z‖ ^ 2 := by
  have e0 : excitonState ħ μ κ 0 = powExpNorm 0 (2 * μ * κ / ħ ^ 2) := by
    rw [excitonState]
    congr 1
    push_cast
    field_simp
    ring
  set β := 2 * μ * κ / ħ ^ 2 with hβ
  have hb : 0 < β := by positivity
  have hb2 : 0 < 2 * β := by positivity
  have hn : ∀ z : ℂ, ‖powExpNorm 0 β z‖ ^ 2 = Real.exp (-(2 * β) * ‖z‖) := fun z => by
    rw [powExpNorm, pow_zero, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hg : ∫ z, planeGradientSq (powExpNorm 0 β) z = β ^ 2 * (2 * Real.pi / (2 * β) ^ 2) := by
    rw [← integral_exp_neg_mul_norm hb2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    exact planeGradientSq_excitonState_zero β hz
  rw [e0, planarEnergy, hg]
  simp only [hn]
  rw [integral_exp_neg_mul_norm hb2, integral_exp_neg_mul_norm_div hb2, hβ]
  have := hμ.ne'
  have := hκ.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.Excitons
