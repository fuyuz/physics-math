module

public import PhysicsMath.Mathematics.FrozenSolutions
public import PhysicsMath.Relativity.Cosmology.Fluctuations.DeSitterModes

/-!
# Long waves freeze

A massless mode obeys `(a² φ')' + k² a² φ = 0` for `φ = u/a`. Let the expansion be such that the
conformal time ends at `η = 0` and `1/a²` and `a(η)⁻² ∫^η a²` are integrable up to `0`. Then every
solution has a limit for `η → 0⁻`, and the limit of a normalized mode is never zero: a wave that
has left the horizon stops oscillating and keeps its amplitude.

The condition holds for `a = C (-η)^(1/2 - ν)` with `ν > 0`, hence for exponential expansion and
for the power laws `a = (x⁰)^p`, `p > 1`: accelerated expansion.

## Inputs
The massless mode equation (`ModeEquation.lean`), with a given expansion; the reaction of the field
on it is neglected, which is an approximation. The results are exact for this equation.

## Main definitions
- `powerConformalScaleFactor C ν`: `a = C (-η)^(1/2 - ν)`

## Main results
- `isFluxSolution_of_mode`: `φ = u/a` solves `(a² φ')' + k² a² φ = 0`
- `exists_tendsto_mode_div_scaleFactor`, `exists_tendsto_mode_ne_zero`
- `isFrozenCoefficient_powerConformal`
- `deSitterScaleFactor_eq_power`, `powerLaw_eq_powerConformal`

## Not covered
Massive fields, and expansions that do not accelerate.

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- F. Lucchin, S. Matarrese, *Power-law inflation*, Phys. Rev. D 32, 1316 (1985)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate ContDiff

namespace PhysicsMath.Relativity.Cosmology

/-- The scale factor `a(η) = C (-η)^(1/2 - ν)` for `η < 0`. -/
noncomputable def powerConformalScaleFactor (C ν : ℝ) (hC : 0 < C) : ScaleFactor where
  times := Iio 0
  isOpen_times := isOpen_Iio
  toFun η := C * (-η) ^ (1 / 2 - ν)
  smooth _ hη := (contDiffAt_const.mul
    ((Real.contDiffAt_rpow_const_of_ne (neg_pos.2 hη).ne').comp _
      contDiffAt_id.neg)).contDiffWithinAt
  pos _ hη := mul_pos hC (Real.rpow_pos_of_pos (neg_pos.2 hη) _)

/-- Exponential expansion is `ν = 3/2`: `-1/(H η) = H⁻¹ (-η)^(-1)`. -/
theorem deSitterScaleFactor_eq_power {H η : ℝ} (hH : 0 < H) :
    (deSitterScaleFactor H hH).toFun η
      = (powerConformalScaleFactor H⁻¹ (3 / 2) (inv_pos.2 hH)).toFun η := by
  change -(H * η)⁻¹ = H⁻¹ * (-η) ^ (1 / 2 - 3 / 2 : ℝ)
  rw [show (1 / 2 - 3 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_neg, mul_inv, mul_neg]

/-- **The power law `a = (x⁰)^p`, `p > 1`, in conformal time** is `ν = 3/2 + 1/(p - 1)` with
`C = (p - 1)^(-p/(p - 1))`: with `x⁰ = τ(η) = ((p - 1)(-η))^(-1/(p - 1))` one has `dτ/dη = a`
and `a(η) = τ(η)^p`. -/
theorem powerLaw_eq_powerConformal {p η : ℝ} (hp : 1 < p) (hη : η < 0) :
    let a := powerConformalScaleFactor ((p - 1) ^ (-(p / (p - 1)))) (3 / 2 + 1 / (p - 1))
      (Real.rpow_pos_of_pos (sub_pos.2 hp) _)
    let τ := fun η : ℝ => ((p - 1) * -η) ^ (-(p - 1)⁻¹)
    HasDerivAt τ (a.toFun η) η ∧ a.toFun η = (powerScaleFactor p).toFun (τ η) := by
  intro a τ
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hx : 0 < (p - 1) * -η := mul_pos hp1 (neg_pos.2 hη)
  have he : (1 / 2 - (3 / 2 + 1 / (p - 1)) : ℝ) = -(p / (p - 1)) := by
    have := hp1.ne'
    field_simp
    ring
  have ha : a.toFun η = ((p - 1) * -η) ^ (-(p / (p - 1))) := by
    change (p - 1) ^ (-(p / (p - 1))) * (-η) ^ (1 / 2 - (3 / 2 + 1 / (p - 1)) : ℝ) = _
    rw [he, ← Real.mul_rpow hp1.le (neg_pos.2 hη).le]
  constructor
  · have h1 : HasDerivAt (fun η : ℝ => (p - 1) * -η) (-(p - 1)) η := by
      simpa using (hasDerivAt_neg η).const_mul (p - 1)
    refine (h1.rpow_const (p := -(p - 1)⁻¹) (Or.inl hx.ne')).congr_deriv ?_
    have e : -(p - 1)⁻¹ - 1 = -(p / (p - 1)) := by
      have := hp1.ne'
      field_simp
      ring
    rw [ha, e, neg_mul_neg, mul_inv_cancel₀ hp1.ne', one_mul]
  · change a.toFun η = (((p - 1) * -η) ^ (-(p - 1)⁻¹)) ^ p
    rw [ha, ← Real.rpow_mul hx.le, neg_mul, inv_mul_eq_div]

/-- **The integrability condition holds** for `a = C (-η)^(1/2 - ν)` with `ν > 0`. -/
theorem isFrozenCoefficient_powerConformal {C ν x₁ : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hx₁ : x₁ < 0) :
    IsFrozenCoefficient (fun η => (powerConformalScaleFactor C ν hC).toFun η ^ 2) x₁ := by
  refine (isFrozenCoefficient_rpow (pow_pos hC 2) hν hx₁).congr fun η hη => ?_
  have h : 0 ≤ -η := (neg_pos.2 hη.2).le
  change C ^ 2 * (-η) ^ (1 - 2 * ν) = (C * (-η) ^ (1 / 2 - ν)) ^ 2
  rw [mul_pow, ← Real.rpow_mul_natCast h]
  congr 2
  push_cast
  ring

/-- **The field of a massless mode**: `φ = u/a` solves `(a² φ')' + k² a² φ = 0`, with the flux
`a² φ' = a u' - a' u`. -/
theorem isFluxSolution_of_mode {a : ScaleFactor} {k : ℝ} {I : Set ℝ} {u v : ℝ → ℂ}
    (h : IsOscillatorSolutionOn (modeCoefficient a 0 k) I u v) (hI : I ⊆ a.times) :
    IsFluxSolutionOn (fun η => a.toFun η ^ 2) (k ^ 2) I (fun η => u η / a.toFun η)
      fun η => a.toFun η * v η - deriv a.toFun η * u η := by
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  all_goals
    have h0 : (a.toFun η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (a.ne_zero (hI hη))
    have ha := (a.hasDerivAt (hI hη)).ofReal_comp
  · refine ((h.hasDerivAt η hη).div ha h0).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    field_simp
  · refine ((ha.mul (h.hasDerivAt_deriv η hη)).sub
      ((a.hasDerivAt_deriv (hI hη)).ofReal_comp.mul (h.hasDerivAt η hη))).congr_deriv ?_
    simp only [modeCoefficient, Complex.real_smul, Pi.zero_apply]
    push_cast
    field_simp
    ring

variable {a : ScaleFactor} {k x₁ : ℝ} {u v : ℝ → ℂ}

/-- **Every mode freezes**: `u/a` has a limit for `η → 0⁻`. -/
theorem exists_tendsto_mode_div_scaleFactor
    (ha : IsFrozenCoefficient (fun η => a.toFun η ^ 2) x₁) (hsub : Ico x₁ 0 ⊆ a.times)
    (h : IsOscillatorSolutionOn (modeCoefficient a 0 k) (Ico x₁ 0) u v) :
    ∃ L, Tendsto (fun η => u η / a.toFun η) (𝓝[<] 0) (𝓝 L) :=
  (isFluxSolution_of_mode h hsub).exists_tendsto ha

/-- **The limit of a normalized mode is never zero.** -/
theorem exists_tendsto_mode_ne_zero
    (ha : IsFrozenCoefficient (fun η => a.toFun η ^ 2) x₁) (hsub : Ico x₁ 0 ⊆ a.times)
    (h : IsOscillatorSolutionOn (modeCoefficient a 0 k) (Ico x₁ 0) u v)
    (hW : modeWronskian u v x₁ = Complex.I) :
    ∃ L ≠ 0, Tendsto (fun η => u η / a.toFun η) (𝓝[<] 0) (𝓝 L) := by
  refine (isFluxSolution_of_mode h hsub).exists_tendsto_ne_zero ha ?_
  have h0 : (a.toFun x₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (a.ne_zero (hsub ⟨le_rfl, ha.neg⟩))
  rw [← hW, modeWronskian]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal]
  field_simp
  ring

end PhysicsMath.Relativity.Cosmology
