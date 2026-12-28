module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import PhysicsMath.Mathematics.ExponentialMoments
public import PhysicsMath.Mathematics.GaussianWave
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Spectrum

/-!
# Coherent states

A mode of light of frequency `ω` is a harmonic oscillator. Its coherent state with the complex
amplitude `α` is a displaced Gaussian; it is the eigenvector of the lowering operator `a` with the
eigenvalue `α`.

## Physical input
The oscillator of `QuantumMechanics/HarmonicOscillator/Basic.lean`, taken as the description of one
mode of the radiation field. Position and momentum of the oscillator stand for the two quadratures
of the field. No new postulate.

## Main definitions
- `coherentState o α`: the Schwartz function
  `(√π ℓ)^{-1/2} e^{-x²/(2ℓ²) + √2 α x/ℓ - α Re α}`

## Main results
- `loweringOp_coherentState`: `a |α⟩ = α |α⟩`
- `exists_eq_smul_coherentState`: every Schwartz solution of `a f = α f` is a multiple of it
- `eq_zero_of_raisingOp_eq_smul`: the raising operator has no eigenvector
- `inner_eigenbasis_coherentState`: `⟨n|α⟩ = e^{-|α|²/2} αⁿ/√n!`
- `norm_toL2_coherentState`
- `norm_sq_inner_eigenbasis_coherentState`: the number of photons has a Poisson distribution
- `inner_coherentState`, `norm_sq_inner_coherentState`: `|⟨α|β⟩|² = e^{-|α-β|²}`
- `norm_sq_coherentState_apply`: the density is a Gaussian of the width of the ground state

## References
- E. Schrödinger, *Der stetige Übergang von der Mikro- zur Makromechanik*,
  Naturwissenschaften 14, 664 (1926)
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap NNReal

namespace PhysicsMath.Optics.QuantumOptics

open Mathematics QuantumMechanics.HarmonicOscillator

variable (o : Oscillator)

/-- The normalization `(√π ℓ)^{-1/2}` of a Gaussian of width `ℓ`. -/
noncomputable def gaussianNorm : ℂ := ((Real.sqrt (Real.sqrt Real.pi * o.length) : ℂ))⁻¹

/-- The **coherent state** with the amplitude `α`, a displaced Gaussian. -/
noncomputable def coherentState (α : ℂ) : 𝓢(ℝ, ℂ) :=
  (gaussianNorm o * Complex.exp (-(α * α.re)))
    • gaussianWave (gaussianExponent_pos o) (Real.sqrt 2 * α / o.length)

/-- The values of the coherent state. -/
theorem coherentState_apply (α : ℂ) (x : ℝ) :
    coherentState o α x = gaussianNorm o * Complex.exp (-(α * α.re))
      * Complex.exp (-(1 / (2 * o.length ^ 2) : ℝ) * x ^ 2
        + Real.sqrt 2 * α / o.length * x) := by
  rw [coherentState, smul_apply, gaussianWave_apply, smul_eq_mul]

/-- The values of `a f`. -/
theorem loweringOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    loweringOp o f x = ((Real.sqrt 2 : ℂ))⁻¹
      * (((o.length : ℂ))⁻¹ * ((x : ℂ) * f x) + (o.length : ℂ) * deriv f x) := by
  simp only [loweringOp, LinearMap.smul_apply, LinearMap.add_apply, smul_apply,
    add_apply, positionOp_apply, derivOp_apply, smul_eq_mul]

/-- The equation `a f = α f` is the differential equation `f' = (√2 α/ℓ - x/ℓ²) f`. -/
theorem loweringOp_eq_smul_iff (α : ℂ) (f : 𝓢(ℝ, ℂ)) :
    loweringOp o f = α • f ↔ ∀ x : ℝ, HasDerivAt f
      ((Real.sqrt 2 * α / o.length - 2 * (1 / (2 * o.length ^ 2) : ℝ) * x) * f x) x := by
  have hl := ofReal_length_ne_zero o
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have key : ∀ x : ℝ, loweringOp o f x = (α • f) x ↔ deriv f x
      = (Real.sqrt 2 * α / o.length - 2 * (1 / (2 * o.length ^ 2) : ℝ) * x) * f x := by
    intro x
    have h : loweringOp o f x - (α • f) x = (o.length : ℂ) / Real.sqrt 2 * (deriv f x
        - (Real.sqrt 2 * α / o.length - 2 * (1 / (2 * o.length ^ 2) : ℝ) * x) * f x) := by
      rw [loweringOp_apply, smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right (div_ne_zero hl hs), sub_eq_zero]
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x => ?_
  rw [key x]
  exact ⟨fun h => h ▸ (f.differentiableAt).hasDerivAt, HasDerivAt.deriv⟩

/-- **A coherent state is an eigenvector of the lowering operator**: `a |α⟩ = α |α⟩`. -/
theorem loweringOp_coherentState (α : ℂ) :
    loweringOp o (coherentState o α) = α • coherentState o α := by
  rw [coherentState, map_smul, smul_comm α]
  congr 1
  rw [loweringOp_eq_smul_iff]
  exact fun x => hasDerivAt_gaussianWave _ _ x

/-- **The coherent states are the only eigenvectors of the lowering operator**: every Schwartz
function with `a f = α f` is a multiple of the coherent state. -/
theorem exists_eq_smul_coherentState {α : ℂ} {f : 𝓢(ℝ, ℂ)} (hf : loweringOp o f = α • f) :
    ∃ k : ℂ, f = k • coherentState o α := by
  have hN : gaussianNorm o * Complex.exp (-(α * α.re)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) o.length_pos)))) (Complex.exp_ne_zero _)
  refine ⟨f 0 / (gaussianNorm o * Complex.exp (-(α * α.re))), ?_⟩
  ext x
  have h := eq_mul_cexp_of_hasDerivAt _ _ ((loweringOp_eq_smul_iff o α f).mp hf) x
  rw [smul_apply, coherentState_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hN]
  exact h

/-- **The raising operator has no eigenvector**: `a† f = α f` holds only for `f = 0`. -/
theorem eq_zero_of_raisingOp_eq_smul {α : ℂ} {f : 𝓢(ℝ, ℂ)} (hf : raisingOp o f = α • f) :
    f = 0 := by
  have hl := ofReal_length_ne_zero o
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  refine eq_zero_of_hasDerivAt_growing (gaussianExponent_pos o)
    (Real.sqrt 2 * α / o.length) f fun x => (f.differentiableAt).hasDerivAt.congr_deriv ?_
  have h := DFunLike.congr_fun hf x
  simp only [raisingOp, LinearMap.smul_apply, LinearMap.sub_apply, smul_apply,
    sub_apply, positionOp_apply, derivOp_apply, smul_eq_mul] at h
  field_simp at h
  push_cast
  field_simp
  linear_combination -h

/-- `⟨n| a f⟩ = √(n+1) ⟨n+1|f⟩`. -/
theorem inner_eigenfunction_loweringOp (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (eigenfunction o n), toL2 (loweringOp o f)⟫_ℂ
      = Real.sqrt (n + 1) * ⟪toL2 (eigenfunction o (n + 1)), toL2 f⟫_ℂ := by
  rw [← inner_raisingOp, raisingOp_eigenfunction, map_smul, inner_smul_left,
    Complex.conj_ofReal]

/-- For an eigenvector of `a`, `⟨n|f⟩ = αⁿ/√n! ⟨0|f⟩`. -/
theorem inner_eigenfunction_of_loweringOp_eq_smul {α : ℂ} {f : 𝓢(ℝ, ℂ)}
    (hf : loweringOp o f = α • f) (n : ℕ) :
    ⟪toL2 (eigenfunction o n), toL2 f⟫_ℂ
      = α ^ n / Real.sqrt n.factorial * ⟪toL2 (eigenfunction o 0), toL2 f⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := inner_eigenfunction_loweringOp o n f
    rw [hf, map_smul, inner_smul_right, ih] at h
    have h1 : (Real.sqrt (n + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have h2 : (Real.sqrt n.factorial : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_succ,
      Complex.ofReal_mul]
    refine mul_left_cancel₀ h1 (h.symm.trans ?_)
    field_simp
    ring

/-- The overlap with the ground state is `e^{-|α|²/2}`: this fixes the phase of `|α⟩`. -/
theorem inner_groundState_coherentState (α : ℂ) :
    ⟪toL2 (eigenfunction o 0), toL2 (coherentState o α)⟫_ℂ
      = Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ)) := by
  have hl := o.length_pos
  have hpos : 0 < Real.sqrt Real.pi * o.length := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hl
  have hN : gaussianNorm o * gaussianNorm o = ((Real.sqrt Real.pi * o.length : ℝ) : ℂ)⁻¹ := by
    rw [gaussianNorm, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  have hpt : ∀ x : ℝ, conj (eigenfunction o 0 x) * coherentState o α x
      = ((Real.sqrt Real.pi * o.length : ℝ) : ℂ)⁻¹ * Complex.exp (-(α * α.re))
        * Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * x ^ 2
          + Real.sqrt 2 * α / o.length * x + 0) := by
    intro x
    have he : Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * x ^ 2
          + Real.sqrt 2 * α / o.length * x + 0)
        = Complex.exp (-(x ^ 2 / (2 * o.length ^ 2) : ℝ))
          * Complex.exp (-(1 / (2 * o.length ^ 2) : ℝ) * x ^ 2
            + Real.sqrt 2 * α / o.length * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show eigenfunction o 0 = groundState o from rfl, groundState_apply, coherentState_apply,
      map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
      he, ← hN, gaussianNorm]
    ring
  have hb : (-((o.length ^ 2)⁻¹ : ℝ) : ℂ).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    positivity
  have hint := integral_cexp_quadratic hb (Real.sqrt 2 * α / o.length) 0
  have hsqrt : ((Real.pi : ℂ) / -(-((o.length ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt Real.pi * o.length : ℝ) : ℂ) := by
    have h : (Real.pi : ℂ) / -(-((o.length ^ 2)⁻¹ : ℝ) : ℂ)
        = ((Real.pi * o.length ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [neg_neg, div_inv_eq_mul]
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hl.le]
  have hexp : (0 : ℂ) - (Real.sqrt 2 * α / o.length) ^ 2 / (4 * (-((o.length ^ 2)⁻¹ : ℝ)))
      = α ^ 2 / 2 := by
    have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hl' := ofReal_length_ne_zero o
    push_cast
    field_simp
    rw [hs2]
    ring
  rw [inner_toL2]
  simp only [hpt]
  rw [integral_const_mul, hint, hsqrt, hexp]
  have h0 : ((Real.sqrt Real.pi * o.length : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [mul_assoc, mul_left_comm (Complex.exp _), inv_mul_cancel_left₀ h0, ← Complex.exp_add]
  congr 1
  have h : α * conj α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h' : (α.re : ℂ) = (α + conj α) / 2 := Complex.re_eq_add_conj α
  rw [h', Complex.ofReal_div, ← h, Complex.ofReal_ofNat]
  ring

/-- **Expansion in number states**: `⟨n|α⟩ = e^{-|α|²/2} αⁿ/√n!`. -/
theorem inner_eigenbasis_coherentState (α : ℂ) (n : ℕ) :
    ⟪eigenbasis o n, toL2 (coherentState o α)⟫_ℂ
      = Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ)) * (α ^ n / Real.sqrt n.factorial) := by
  rw [eigenbasis_apply,
    inner_eigenfunction_of_loweringOp_eq_smul o (loweringOp_coherentState o α),
    inner_groundState_coherentState, mul_comm]

/-- **The number of photons has a Poisson distribution**:
`|⟨n|α⟩|² = e^{-|α|²} |α|^{2n}/n!`. -/
theorem norm_sq_inner_eigenbasis_coherentState (α : ℂ) (n : ℕ) :
    ‖⟪eigenbasis o n, toL2 (coherentState o α)⟫_ℂ‖ ^ 2
      = Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial := by
  have h : Real.exp (-(‖α‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖α‖ ^ 2) := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [inner_eigenbasis_coherentState, ← Complex.ofReal_neg, ← Complex.ofReal_exp, norm_mul,
    norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _), h]
  ring

/-- The probabilities of the photon numbers are those of the Poisson measure of mean `|α|²`. -/
theorem norm_sq_inner_eigenbasis_coherentState_eq_poisson (α : ℂ) (n : ℕ) :
    ‖⟪eigenbasis o n, toL2 (coherentState o α)⟫_ℂ‖ ^ 2
      = (ProbabilityTheory.poissonMeasure (‖α‖₊ ^ 2)).real {n} := by
  rw [norm_sq_inner_eigenbasis_coherentState, ProbabilityTheory.poissonMeasure_real_singleton,
    NNReal.coe_pow, coe_nnNorm]

/-- **Coherent states are normalized.** -/
theorem norm_toL2_coherentState (α : ℂ) : ‖toL2 (coherentState o α)‖ = 1 := by
  have h1 := (eigenbasis o).hasSum_norm_inner_sq (toL2 (coherentState o α))
  have h2 := (hasSum_pow_div_factorial (‖α‖ ^ 2)).mul_left (Real.exp (-‖α‖ ^ 2))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  simp only [norm_sq_inner_eigenbasis_coherentState, mul_div_assoc] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (h1.unique h2)

/-- The overlap `⟨α|β⟩ = e^{-|α|²/2 - |β|²/2 + ᾱβ}` of two coherent states. -/
theorem inner_coherentState (α β : ℂ) :
    ⟪toL2 (coherentState o α), toL2 (coherentState o β)⟫_ℂ
      = Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ) - (‖β‖ ^ 2 / 2 : ℝ) + conj α * β) := by
  have h1 := (eigenbasis o).hasSum_inner_mul_inner (toL2 (coherentState o α))
    (toL2 (coherentState o β))
  have h2 : HasSum (fun n : ℕ => (conj α * β) ^ n / n.factorial)
      (Complex.exp (conj α * β)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h3 := h2.mul_left
    (Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ)) * Complex.exp (-(‖β‖ ^ 2 / 2 : ℝ)))
  rw [← Complex.exp_add, ← Complex.exp_add, ← sub_eq_add_neg] at h3
  refine h1.unique (h3.congr_fun fun n => ?_)
  have hs : (Real.sqrt n.factorial : ℂ) * Real.sqrt n.factorial = n.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← inner_conj_symm (toL2 (coherentState o α)), inner_eigenbasis_coherentState,
    inner_eigenbasis_coherentState, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg, Complex.conj_ofReal, ← hs, sub_eq_add_neg, Complex.exp_add,
    mul_pow]
  ring

/-- **The overlap of two coherent states**: `|⟨α|β⟩|² = e^{-|α-β|²}`. They are never
orthogonal. -/
theorem norm_sq_inner_coherentState (α β : ℂ) :
    ‖⟪toL2 (coherentState o α), toL2 (coherentState o β)⟫_ℂ‖ ^ 2
      = Real.exp (-‖α - β‖ ^ 2) := by
  have hre : (-(‖α‖ ^ 2 / 2 : ℝ) - (‖β‖ ^ 2 / 2 : ℝ) + conj α * β : ℂ).re
      = -(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2 + (α.re * β.re + α.im * β.im) := by
    rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [inner_coherentState, Complex.norm_exp, hre, sq (Real.exp _), ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- **The packet has the shape of the ground state**: `|⟨x|α⟩|²` is a Gaussian of the same width,
centred at `√2 ℓ Re α`. -/
theorem norm_sq_coherentState_apply (α : ℂ) (x : ℝ) :
    ‖coherentState o α x‖ ^ 2 = (Real.sqrt Real.pi * o.length)⁻¹
      * Real.exp (-((x - Real.sqrt 2 * o.length * α.re) / o.length) ^ 2) := by
  have hl := o.length_pos
  have hpos : 0 < Real.sqrt Real.pi * o.length := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hl
  have h1 : (-(α * α.re)).re = -α.re ^ 2 := by
    rw [Complex.neg_re, Complex.re_mul_ofReal, sq]
  have h2 : (-(1 / (2 * o.length ^ 2) : ℝ) * (x : ℂ) ^ 2
      + Real.sqrt 2 * α / o.length * x).re
      = -(1 / (2 * o.length ^ 2)) * x ^ 2 + Real.sqrt 2 * α.re / o.length * x := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.re_mul_ofReal, Complex.div_ofReal_re, Complex.re_ofReal_mul]
  rw [coherentState_apply, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, h1, h2,
    gaussianNorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    mul_pow, inv_pow, Real.sq_sqrt hpos.le, mul_assoc, sq (Real.exp _), sq (Real.exp _),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  linear_combination (o.length ^ 2 * α.re ^ 2 * 2) * hs2

end PhysicsMath.Optics.QuantumOptics
