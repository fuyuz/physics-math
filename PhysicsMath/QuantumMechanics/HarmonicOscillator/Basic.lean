module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import PhysicsMath.QuantumMechanics.Unbounded.Uncertainty

/-!
# The harmonic oscillator: position, momentum and ladder operators

A particle on the line in the potential `mω²x²/2`, on the Hilbert space `L²(ℝ)`, with `m`, `ω` and
`ħ` positive. The operators are defined on Schwartz functions, a dense subspace that all of them
map to itself, so that their products and commutators are defined there.

## Physical input
The description of the system: position is multiplication by `x`, momentum is `-iħ d/dx` (the
Schrödinger representation) and the Hamiltonian is `p²/(2m) + mω²x²/2`. These are inputs that
describe a particular system, not postulates.

## Main definitions
- `Oscillator`: the parameters `m`, `ω`, `ħ`
- `positionOp`, `momentumOp`, `loweringOp`, `raisingOp`, `hamiltonianOp`, on `𝓢(ℝ, ℂ)`
- `toL2`: a Schwartz function as an element of `L²(ℝ)`
- `schwartzPMap T`: the operator `T` as a partially defined operator on `L²(ℝ)`

## Main results
- `canonical_commutator`: `[x, p] = iħ`
- `lowering_raising`: `[a, a†] = 1`
- `hamiltonianOp_eq`: `-(ħ²/2m) d²/dx² + mω²x²/2 = ħω (a†a + 1/2)`
- `inner_positionOp`, `inner_momentumOp`, `inner_hamiltonianOp`: symmetry;
  `inner_loweringOp`: `a†` is the adjoint of `a`
- `heisenberg`: `Δx Δp ≥ ħ/2` for every normalized Schwartz function

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.3
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §23
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open Unbounded

/-- The parameters of a harmonic oscillator. -/
structure Oscillator where
  /-- The mass. -/
  mass : ℝ
  /-- The angular frequency. -/
  freq : ℝ
  /-- The reduced Planck constant. -/
  hbar : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The frequency is positive. -/
  freq_pos : 0 < freq
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < hbar

variable (o : Oscillator)

/-- The oscillator length `ℓ = √(ħ/(mω))`, the width of the ground state. -/
noncomputable def Oscillator.length : ℝ := Real.sqrt (o.hbar / (o.mass * o.freq))

/-- The oscillator length is positive. -/
theorem Oscillator.length_pos : 0 < o.length :=
  Real.sqrt_pos.mpr (div_pos o.hbar_pos (mul_pos o.mass_pos o.freq_pos))

/-- `ℓ² = ħ/(mω)`. -/
theorem Oscillator.length_sq : o.length ^ 2 = o.hbar / (o.mass * o.freq) :=
  Real.sq_sqrt (div_pos o.hbar_pos (mul_pos o.mass_pos o.freq_pos)).le

/-- Position: multiplication by `x`. -/
noncomputable def positionOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  (smulLeftCLM ℂ fun x : ℝ => (x : ℂ)).toLinearMap

/-- The derivative `d/dx`. -/
noncomputable def derivOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) := (derivCLM ℂ ℂ).toLinearMap

/-- Momentum `p = -iħ d/dx`. -/
noncomputable def momentumOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) := (-(Complex.I * o.hbar)) • derivOp

/-- The lowering operator `a = (x/ℓ + ℓ d/dx)/√2`. -/
noncomputable def loweringOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (((o.length : ℂ))⁻¹ • positionOp + (o.length : ℂ) • derivOp)

/-- The raising operator `a† = (x/ℓ - ℓ d/dx)/√2`. -/
noncomputable def raisingOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (((o.length : ℂ))⁻¹ • positionOp - (o.length : ℂ) • derivOp)

/-- The Hamiltonian `-(ħ²/2m) d²/dx² + mω²x²/2`. -/
noncomputable def hamiltonianOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  (-((o.hbar : ℂ) ^ 2 / (2 * o.mass))) • (derivOp ∘ₗ derivOp)
    + ((o.mass : ℂ) * (o.freq : ℂ) ^ 2 / 2) • (positionOp ∘ₗ positionOp)

/-- The values of `x f`. -/
theorem positionOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : positionOp f x = (x : ℂ) * f x :=
  smulLeftCLM_apply_apply Complex.ofRealCLM.hasTemperateGrowth f x

/-- The values of `f'`. -/
theorem derivOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : derivOp f x = deriv f x := rfl

/-- `d/dx (x f) = f + x f'`. -/
theorem derivOp_positionOp (f : 𝓢(ℝ, ℂ)) :
    derivOp (positionOp f) = f + positionOp (derivOp f) := by
  ext x
  have h : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    (hasDerivAt_id x).ofReal_comp.mul (f.hasDerivAt x)
  have h' : (positionOp f : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * f y := funext (positionOp_apply f)
  rw [add_apply, positionOp_apply, derivOp_apply, derivOp_apply, h', h.deriv, one_mul]

/-- **Canonical commutation relation** `[x, p] = iħ`. -/
theorem canonical_commutator (f : 𝓢(ℝ, ℂ)) :
    positionOp (momentumOp o f) - momentumOp o (positionOp f) = (Complex.I * o.hbar) • f := by
  simp only [momentumOp, LinearMap.smul_apply, map_smul, derivOp_positionOp]
  module

private theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

private theorem ofReal_sqrt_two_ne_zero : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)

/-- The characteristic length, as a complex number, is not zero. -/
theorem ofReal_length_ne_zero : ((o.length : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr o.length_pos.ne'

/-- **The ladder operators** satisfy `[a, a†] = 1`. -/
theorem lowering_raising (f : 𝓢(ℝ, ℂ)) :
    loweringOp o (raisingOp o f) - raisingOp o (loweringOp o f) = f := by
  have hs := ofReal_sqrt_two_ne_zero
  have hs2 := ofReal_sqrt_two_sq
  have hl := ofReal_length_ne_zero o
  simp only [loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, map_smul, map_add, map_sub, derivOp_positionOp]
  match_scalars <;> field_simp <;> first
    | linear_combination -hs2
    | linear_combination hs2
    | ring

/-- **The Hamiltonian** is `ħω (a†a + 1/2)`. -/
theorem hamiltonianOp_eq (f : 𝓢(ℝ, ℂ)) :
    hamiltonianOp o f
      = ((o.hbar : ℂ) * o.freq) • (raisingOp o (loweringOp o f) + (1 / 2 : ℂ) • f) := by
  have hs := ofReal_sqrt_two_ne_zero
  have hs2 := ofReal_sqrt_two_sq
  have hl := ofReal_length_ne_zero o
  have hl2 : (o.length : ℂ) ^ 2 = o.hbar / (o.mass * o.freq) := by
    exact_mod_cast o.length_sq
  have hm : (o.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.mass_pos.ne'
  have hw : (o.freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.freq_pos.ne'
  have hh : (o.hbar : ℂ) = (o.length : ℂ) ^ 2 * (o.mass * o.freq) := by
    rw [hl2]
    field_simp
  simp only [hamiltonianOp, loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_add, derivOp_positionOp, hh]
  match_scalars <;> field_simp <;> simp only [hs2] <;> ring

/-- A Schwartz function as an element of `L²(ℝ)`. -/
noncomputable def toL2 : 𝓢(ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (toLpCLM ℂ ℂ 2 volume).toLinearMap

/-- Different Schwartz functions are different elements of `L²(ℝ)`. -/
theorem toL2_injective : Function.Injective toL2 :=
  injective_toLp (E := ℝ) (F := ℂ) two_ne_zero volume

/-- The inner product of `L²(ℝ)` on Schwartz functions is `∫ conj f · g`. -/
theorem inner_toL2 (f g : 𝓢(ℝ, ℂ)) : ⟪toL2 f, toL2 g⟫_ℂ = ∫ x, conj (f x) * g x := by
  change ⟪f.toLp 2, g.toLp 2⟫_ℂ = _
  refine (inner_toL2_toL2_eq f g volume).trans ?_
  simp only [RCLike.inner_apply, mul_comm]

/-- Position is symmetric. -/
theorem inner_positionOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (positionOp f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (positionOp g)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [positionOp_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The derivative is antisymmetric: integration by parts. -/
theorem inner_derivOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (derivOp f), toL2 g⟫_ℂ = -⟪toL2 f, toL2 (derivOp g)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  have h := integral_bilinear_deriv_right_eq_neg_left f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  change ∫ x, conj (f x) * deriv g x = -∫ x, conj (deriv f x) * g x at h
  simp only [derivOp_apply]
  rw [h, neg_neg]

/-- Momentum is symmetric. -/
theorem inner_momentumOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (momentumOp o f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (momentumOp o g)⟫_ℂ := by
  simp only [momentumOp, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
    inner_derivOp, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- `a†` is the adjoint of `a`. -/
theorem inner_loweringOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (loweringOp o f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (raisingOp o g)⟫_ℂ := by
  simp only [loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_positionOp, inner_derivOp, map_inv₀,
    Complex.conj_ofReal]
  ring

/-- `a` is the adjoint of `a†`. -/
theorem inner_raisingOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (raisingOp o f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (loweringOp o g)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_loweringOp, inner_conj_symm]

/-- The Hamiltonian is symmetric. -/
theorem inner_hamiltonianOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (hamiltonianOp o f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (hamiltonianOp o g)⟫_ℂ := by
  simp only [hamiltonianOp_eq, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_raisingOp, inner_loweringOp, map_mul,
    Complex.conj_ofReal, map_div₀, map_one, map_ofNat]

/-- An operator on Schwartz functions as a partially defined operator on `L²(ℝ)`, with the
Schwartz functions as domain. -/
noncomputable def schwartzPMap (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  domain := LinearMap.range toL2
  toFun := toL2 ∘ₗ T ∘ₗ (LinearEquiv.ofInjective toL2 toL2_injective).symm.toLinearMap

/-- A Schwartz function is in the domain of `schwartzPMap T`. -/
theorem toL2_mem_schwartzPMap (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) :
    toL2 f ∈ (schwartzPMap T).domain := LinearMap.mem_range_self _ f

/-- `schwartzPMap T` acts on a Schwartz function as `T`. -/
theorem schwartzPMap_apply (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) :
    schwartzPMap T ⟨toL2 f, toL2_mem_schwartzPMap T f⟩ = toL2 (T f) := by
  exact congrArg (fun g => toL2 (T g))
    ((LinearEquiv.ofInjective toL2 toL2_injective).symm_apply_apply f)

/-- A symmetric operator on Schwartz functions is symmetric on `L²(ℝ)`. -/
theorem isSymmetricOp_schwartzPMap {T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)}
    (hT : ∀ f g, ⟪toL2 (T f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (T g)⟫_ℂ) :
    IsSymmetricOp (schwartzPMap T) := by
  rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
  rw [schwartzPMap_apply, schwartzPMap_apply]
  exact hT f g

/-- **Heisenberg's uncertainty relation** `Δx² Δp² ≥ (ħ/2)²` for every normalized Schwartz
function. -/
theorem heisenberg (f : 𝓢(ℝ, ℂ)) (hf : ‖toL2 f‖ = 1) :
    (o.hbar / 2) ^ 2
      ≤ variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩ := by
  have h := robertson_uncertainty (isSymmetricOp_schwartzPMap inner_positionOp)
    (isSymmetricOp_schwartzPMap (inner_momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
    ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩ rfl hf
  have hcomm : ⟪toL2 (positionOp f), toL2 (momentumOp o f)⟫_ℂ
      - ⟪toL2 (momentumOp o f), toL2 (positionOp f)⟫_ℂ = Complex.I * o.hbar := by
    rw [inner_positionOp, inner_momentumOp, ← inner_sub_right, ← map_sub, canonical_commutator,
      map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
    simp
  rw [schwartzPMap_apply, schwartzPMap_apply, hcomm] at h
  simpa [abs_of_pos o.hbar_pos] using h

end PhysicsMath.QuantumMechanics.HarmonicOscillator
