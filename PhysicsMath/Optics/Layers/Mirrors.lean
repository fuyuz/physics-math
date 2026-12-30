module

public import PhysicsMath.Optics.Layers.Reflection

/-!
# Mirrors from transparent layers

`N` pairs of quarter-wave layers (`p d = π/2`) with different admittances `Y₁`, `Y₂` reflect all
but an exponentially small part of the light, although every layer is transparent.

## Physical assumptions
Those of `Reflection.lean`; the layers and both half spaces carry propagating waves.

## Main results
- `transmitted_quarterWaveStack`: the transmitted fraction of the energy,
  `4 Y₀ Y_s/(Y₀ x^N + Y_s x^{-N})²` with `x = Y₂/Y₁`
- `one_sub_normSq_reflection_le_of_quarterWaveStack`,
  `one_sub_normSq_reflection_le_of_quarterWaveStack'`: **it is at most `4 (Y_s/Y₀) x^{-2N}`**,
  and at most `4 (Y₀/Y_s) x^{2N}`

## References
- M. Born, E. Wolf, *Principles of Optics*
- Y. Fink et al., *A Dielectric Omnidirectional Reflector*, Science 282, 1679 (1998)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.Layers

variable {ω q : ℝ}

/-- The stack of `N` copies of the cell. -/
def periodic (cell : List (Layer ω q)) (N : ℕ) : List (Layer ω q) :=
  (List.replicate N cell).flatten

theorem stackMatrix_periodic (σ : Polarization) (cell : List (Layer ω q)) (N : ℕ) :
    stackMatrix σ (periodic cell N) = stackMatrix σ cell ^ N := by
  unfold stackMatrix periodic
  rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
    List.prod_replicate]

/-- The matrix of a pair of quarter-wave layers. -/
theorem stackMatrix_quarterWave_pair (σ : Polarization) {L₁ L₂ : Layer ω q}
    (h₁ : L₁.p * L₁.d = (Real.pi / 2 : ℝ)) (h₂ : L₂.p * L₂.d = (Real.pi / 2 : ℝ))
    (hω : ω ≠ 0) :
    stackMatrix σ [L₁, L₂]
      = Matrix.diagonal ![-(admittance σ L₂.toRegion / admittance σ L₁.toRegion),
          -(admittance σ L₁.toRegion / admittance σ L₂.toRegion)] := by
  have y1 := admittance_ne_zero hω σ L₁.toRegion
  have y2 := admittance_ne_zero hω σ L₂.toRegion
  have hc : cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hs : sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_sin, Real.sin_pi_div_two, ofReal_one]
  have h : stackMatrix σ [L₁, L₂] = layerMatrix σ L₁ * layerMatrix σ L₂ := by
    simp [stackMatrix]
  rw [h, layerMatrix, layerMatrix, h₁, h₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transferMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, hc, hs, zero_ne_one,
      one_ne_zero, ↓reduceIte] <;>
    field_simp <;> simp [I_sq]

/-- The transmitted fraction of the energy through `N` pairs of quarter-wave layers, with
`x = Y₂/Y₁`. -/
theorem transmitted_quarterWaveStack (hω : 0 < ω) (σ : Polarization) {L₁ L₂ : Layer ω q}
    {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (h₁ : L₁.p * L₁.d = (Real.pi / 2 : ℝ)) (h₂ : L₂.p * L₂.d = (Real.pi / 2 : ℝ))
    {y₀ ys x : ℝ} (hy₀ : admittance σ R = y₀) (hys : admittance σ S = ys) (hx : 0 < x)
    (hx' : admittance σ L₂.toRegion = x * admittance σ L₁.toRegion) (N : ℕ) :
    1 - normSq (reflectionAmplitude σ (periodic [L₁, L₂] N) R S)
      = 4 * y₀ * ys / (y₀ * x ^ N + ys * x⁻¹ ^ N) ^ 2 := by
  obtain ⟨a, ha, ea⟩ := admittance_propagating hω σ hR
  obtain ⟨b, hb, eb⟩ := admittance_propagating hω σ hS
  have hy₀0 : 0 < y₀ := by rwa [ofReal_inj.1 (hy₀.symm.trans ea)]
  have hys0 : 0 < ys := by rwa [ofReal_inj.1 (hys.symm.trans eb)]
  have y1 := admittance_ne_zero hω.ne' σ L₁.toRegion
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hm : stackMatrix σ (periodic [L₁, L₂] N)
      = Matrix.diagonal ![(-(x : ℂ)) ^ N, (-(x : ℂ)⁻¹) ^ N] := by
    have e1 : admittance σ L₂.toRegion / admittance σ L₁.toRegion = x := by
      rw [hx', mul_div_cancel_right₀ _ y1]
    have e2 : admittance σ L₁.toRegion / admittance σ L₂.toRegion = (x : ℂ)⁻¹ := by
      rw [← e1, inv_div]
    rw [stackMatrix_periodic, stackMatrix_quarterWave_pair σ h₁ h₂ hω.ne', Matrix.diagonal_pow,
      e1, e2]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hD : denominator σ (periodic [L₁, L₂] N) R S
      = (((-1) ^ N * (y₀ * x ^ N + ys * x⁻¹ ^ N) : ℝ) : ℂ) := by
    simp only [denominator, inputU, inputV, hm, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, hy₀, hys, zero_ne_one,
      one_ne_zero]
    rw [neg_pow (x : ℂ), neg_pow ((x : ℂ)⁻¹)]
    push_cast
    ring
  have h := normSq_reflection_add_transmission hω σ (periodic [L₁, L₂] N) hR hS
  have hT : normSq (transmissionAmplitude σ (periodic [L₁, L₂] N) R S)
      = 4 * y₀ ^ 2 / (y₀ * x ^ N + ys * x⁻¹ ^ N) ^ 2 := by
    rw [transmissionAmplitude, hD, hy₀, normSq_div, normSq_ofReal, normSq_mul, normSq_ofReal,
      show normSq 2 = 4 from by rw [normSq_ofNat]; norm_num]
    congr 1
    · ring
    · have : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (y₀ * x ^ N + ys * x⁻¹ ^ N) ^ 2 * this
  rw [hT, hy₀, hys, ← ofReal_div, ofReal_re] at h
  rw [show 1 - normSq (reflectionAmplitude σ (periodic [L₁, L₂] N) R S)
      = ys / y₀ * (4 * y₀ ^ 2 / (y₀ * x ^ N + ys * x⁻¹ ^ N) ^ 2) by linarith]
  field_simp

/-- **A mirror from transparent layers**: with `x = Y₂/Y₁`, `N` pairs of quarter-wave layers
reflect all but at most `4 (Y_s/Y₀) x^{-2N}` of the light, which is small for `x > 1`. -/
theorem one_sub_normSq_reflection_le_of_quarterWaveStack (hω : 0 < ω) (σ : Polarization)
    {L₁ L₂ : Layer ω q} {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (h₁ : L₁.p * L₁.d = (Real.pi / 2 : ℝ)) (h₂ : L₂.p * L₂.d = (Real.pi / 2 : ℝ))
    {y₀ ys x : ℝ} (hy₀ : admittance σ R = y₀) (hys : admittance σ S = ys) (hx : 0 < x)
    (hx' : admittance σ L₂.toRegion = x * admittance σ L₁.toRegion) (N : ℕ) :
    1 - normSq (reflectionAmplitude σ (periodic [L₁, L₂] N) R S)
      ≤ 4 * (ys / y₀) * x⁻¹ ^ (2 * N) := by
  obtain ⟨a, ha, ea⟩ := admittance_propagating hω σ hR
  obtain ⟨b, hb, eb⟩ := admittance_propagating hω σ hS
  have hy₀0 : 0 < y₀ := by rwa [ofReal_inj.1 (hy₀.symm.trans ea)]
  have hys0 : 0 < ys := by rwa [ofReal_inj.1 (hys.symm.trans eb)]
  rw [transmitted_quarterWaveStack hω σ hR hS h₁ h₂ hy₀ hys hx hx' N]
  have hle : y₀ * x ^ N ≤ y₀ * x ^ N + ys * x⁻¹ ^ N :=
    le_add_of_nonneg_right (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hle 2)).trans_eq ?_
  rw [inv_pow, pow_mul']
  field_simp

/-- The bound for `x = Y₂/Y₁ < 1`: all but at most `4 (Y₀/Y_s) x^{2N}` is reflected. -/
theorem one_sub_normSq_reflection_le_of_quarterWaveStack' (hω : 0 < ω) (σ : Polarization)
    {L₁ L₂ : Layer ω q} {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (h₁ : L₁.p * L₁.d = (Real.pi / 2 : ℝ)) (h₂ : L₂.p * L₂.d = (Real.pi / 2 : ℝ))
    {y₀ ys x : ℝ} (hy₀ : admittance σ R = y₀) (hys : admittance σ S = ys) (hx : 0 < x)
    (hx' : admittance σ L₂.toRegion = x * admittance σ L₁.toRegion) (N : ℕ) :
    1 - normSq (reflectionAmplitude σ (periodic [L₁, L₂] N) R S)
      ≤ 4 * (y₀ / ys) * x ^ (2 * N) := by
  obtain ⟨a, ha, ea⟩ := admittance_propagating hω σ hR
  obtain ⟨b, hb, eb⟩ := admittance_propagating hω σ hS
  have hy₀0 : 0 < y₀ := by rwa [ofReal_inj.1 (hy₀.symm.trans ea)]
  have hys0 : 0 < ys := by rwa [ofReal_inj.1 (hys.symm.trans eb)]
  rw [transmitted_quarterWaveStack hω σ hR hS h₁ h₂ hy₀ hys hx hx' N]
  have hle : ys * x⁻¹ ^ N ≤ y₀ * x ^ N + ys * x⁻¹ ^ N :=
    le_add_of_nonneg_left (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hle 2)).trans_eq ?_
  rw [inv_pow, pow_mul']
  field_simp

end PhysicsMath.Optics.Layers
