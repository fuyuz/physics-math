module

public import PhysicsMath.Mathematics.PseudoRiemannian.LinearizedGauge
public import PhysicsMath.Relativity.General.EinsteinEquation
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Linearized gravity

Weak gravitational fields `g_μν = η_μν + ε h_μν(x)`, with `x⁰` in units of length and the signature
`(+,-,-,-)`. Einstein's equation is taken to first order: every statement is about derivatives at
`ε = 0` and is exact as such. The derivatives are computed in
`Mathematics/PseudoRiemannian/Linearized.lean`; the theorems of this file hold for every constant
background, and `η` is the Minkowski matrix in their physical reading.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`); here to first order in `ε`, with `Λ = 0`.

## Main definitions
- `minkowskiMatrix`
- `IsLinearizedVacuum p`: the Einstein tensor of `η + ε h` vanishes to first order

## Main results
- `firstOrder_einsteinEquation_iff_wave`: in the Lorenz gauge `∂^μ h̄_μν = 0`, Einstein's equation
  with the source `ε T_μν` says `□ h̄_μν = -2 κ T_μν`
- `isLinearizedVacuum_iff_wave`: in this gauge the vacuum equation is `□ h_μν = 0`
- `isLinearizedVacuum_addGauge`: gauge transformations keep solutions

## Not covered
That the Lorenz gauge can always be reached (this needs the solution of an inhomogeneous wave
equation), solutions with sources (retarded potentials, the quadrupole formula), the energy of
gravitational waves, and curved backgrounds. That solutions of the linearized equation are close to
solutions of Einstein's equation is not claimed.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
- R. M. Wald, *General Relativity*, §4.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The Minkowski matrix `η = diag(1, -1, -1, -1)`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal metricSign

theorem minkowskiMatrix_isSymm : minkowskiMatrix.IsSymm := Matrix.diagonal_transpose _

theorem minkowskiMatrix_mul_self : minkowskiMatrix * minkowskiMatrix = 1 := by
  rw [minkowskiMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> norm_num [metricSign]

theorem minkowskiMatrix_inv : minkowskiMatrix⁻¹ = minkowskiMatrix :=
  Matrix.inv_eq_right_inv minkowskiMatrix_mul_self

theorem minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse minkowskiMatrix_mul_self).ne_zero

variable {p : FlatPerturbation 4} {x : Fin 4 → ℝ}

/-- The metric `η + ε h` solves the vacuum Einstein equation to first order: the derivative of its
Einstein tensor at `ε = 0` vanishes at every point. -/
def IsLinearizedVacuum (p : FlatPerturbation 4) : Prop :=
  ∀ x ∈ p.domain, HasEntryDerivAt (fun ε => (p.metric ε).einstein x) 0 0

theorem isLinearizedVacuum_iff :
    IsLinearizedVacuum p
      ↔ ∀ x ∈ p.domain, linEinstein p.background (secondDeriv p.toFun x) = 0 := by
  refine forall₂_congr fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · exact (p.hasEntryDerivAt_einstein hx).unique h
  · exact h ▸ p.hasEntryDerivAt_einstein hx

/-- **Einstein's equation at first order is the wave equation**: in the Lorenz gauge
`∂^μ h̄_μν = 0`, the derivative of `G - κ ε T` at `ε = 0` vanishes exactly if
`□ h̄_μν = -2 κ T_μν`. Here `□ h̄` is the trace reversal of `□ h`, and `T` is symmetric or not. -/
theorem firstOrder_einsteinEquation_iff_wave (hx : x ∈ p.domain)
    (hgauge : ∀ᶠ y in 𝓝 x, ∀ b, p.lorenzVector y b = 0) (κ : ℝ)
    (T : Matrix (Fin 4) (Fin 4) ℝ) :
    HasEntryDerivAt (fun ε => (p.metric ε).einstein x - κ • ε • T) 0 0
      ↔ traceReverse p.background (waveOfSecondDeriv p.background (secondDeriv p.toFun x))
        = (-2 * κ) • T := by
  have hT : HasEntryDerivAt (fun ε : ℝ => κ • ε • T) (κ • T) 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (T a b)).const_mul κ
  have h := (p.hasEntryDerivAt_einstein hx).sub hT
  rw [p.linEinstein_of_lorenzGauge hx hgauge] at h
  set W := traceReverse p.background (waveOfSecondDeriv p.background (secondDeriv p.toFun x))
  have key : -(1 / 2 : ℝ) • W - κ • T = 0 ↔ W = (-2 * κ) • T := by
    constructor
    · intro e
      have e' := congrArg ((-2 : ℝ) • ·) e
      simp only [smul_zero] at e'
      rw [← sub_eq_zero, ← e']
      module
    · intro e
      rw [e]
      module
  rw [← key]
  exact ⟨fun h0 => h.unique h0, fun e => e ▸ h⟩

/-- **Linearized vacuum gravity in the Lorenz gauge** `∂^μ h̄_μν = 0` is the wave equation
`□ h_μν = 0`, equivalently `□ h̄_μν = 0`. -/
theorem isLinearizedVacuum_iff_wave
    (hgauge : ∀ x ∈ p.domain, ∀ b, p.lorenzVector x b = 0) :
    IsLinearizedVacuum p
      ↔ ∀ x ∈ p.domain, waveOfSecondDeriv p.background (secondDeriv p.toFun x) = 0 := by
  rw [isLinearizedVacuum_iff]
  refine forall₂_congr fun x hx => ?_
  have hev : ∀ᶠ y in 𝓝 x, ∀ b, p.lorenzVector y b = 0 :=
    Filter.eventually_of_mem (p.isOpen_domain.mem_nhds hx) hgauge
  rw [p.linEinstein_of_lorenzGauge hx hev, smul_eq_zero]
  have h0 : traceReverse p.background 0 = 0 := by simp [traceReverse]
  constructor
  · rintro (h | h)
    · norm_num at h
    · have := congrArg (traceReverse p.background) h
      rwa [traceReverse_traceReverse p.background_det_ne_zero, h0] at this
  · intro h
    exact Or.inr (h ▸ h0)

/-- The perturbation after the gauge transformation `h_μν ↦ h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ`, which is
an infinitesimal change of coordinates (`FlatPerturbation.hasEntryDerivAt_pullback`). -/
noncomputable def addGauge (p : FlatPerturbation 4) (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hξ : ∀ y ∈ p.domain, SmoothVecAt ξ y) : FlatPerturbation 4 :=
  { p with
    toFun := fun y => p.toFun y + gaugePerturbation ξ y
    smooth := fun y hy => (p.smooth y hy).add (smooth_gaugePerturbation (hξ y hy))
    isSymm := fun y hy => (p.isSymm y hy).add (gaugePerturbation_isSymm ξ y) }

/-- A gauge transformation does not change the linearized Riemann, Ricci and Einstein tensors. -/
theorem linRiemann_addGauge {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ y ∈ p.domain, SmoothVecAt ξ y) (hx : x ∈ p.domain) :
    linRiemann p.background (secondDeriv (addGauge p ξ hξ).toFun x)
      = linRiemann p.background (secondDeriv p.toFun x) := by
  funext c d
  have h : ∀ a b, linRiemannLower (secondDeriv (addGauge p ξ hξ).toFun x) a b c d
      = linRiemannLower (secondDeriv p.toFun x) a b c d :=
    fun a b => p.linRiemannLower_add_gauge hξ hx a b c d
  simp only [linRiemann, h]

theorem isLinearizedVacuum_addGauge {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ y ∈ p.domain, SmoothVecAt ξ y) :
    IsLinearizedVacuum (addGauge p ξ hξ) ↔ IsLinearizedVacuum p := by
  rw [isLinearizedVacuum_iff, isLinearizedVacuum_iff]
  refine forall₂_congr fun x hx => ?_
  have h : linRicci p.background (secondDeriv (addGauge p ξ hξ).toFun x)
      = linRicci p.background (secondDeriv p.toFun x) := by
    simp only [linRicci, linRiemann_addGauge hξ hx]
  change linEinstein p.background (secondDeriv (addGauge p ξ hξ).toFun x) = 0 ↔ _
  rw [linEinstein, linEinstein, linScalar, linScalar, h]

end PhysicsMath.Relativity.GravitationalWaves
