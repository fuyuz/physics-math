module

public import PhysicsMath.Relativity.General.Basic

/-!
# Einstein's equation and its consequences

Einstein's equation `G_μν - Λ g_μν = κ T_μν` is a definition here and not a postulate: it is
equivalent to the principle of stationary action for gravity with matter
(`Action/StationaryAction.lean`). The theorems of this file are about its solutions.

## Inputs
The metric, the stress-energy tensor `T`, the cosmological constant `Λ` and the coupling `κ`
describe the system. `NewtonianLimit.lean` shows that `κ = 8 π G / c⁴`.

## Sign convention
`R^a_{bcd}` and `R_bd = R^a_{bad}` as in `Mathematics/PseudoRiemannian/Curvature.lean`, with the
signature `(+,-,-,-)`. With this signature the cosmological term is `-Λ g_μν` on the left-hand side,
as in Landau and Lifshitz, and `Λ > 0` is de Sitter space (`Examples/DeSitter.lean`).

## Main definitions
- `SatisfiesEinsteinEquation`

## Main results
- `SatisfiesEinsteinEquation.divergence_stressEnergy`: **local conservation of energy and
  momentum** `∇_μ T^μν = 0`, for `κ ≠ 0`
- `SatisfiesEinsteinEquation.stressEnergy_symm`: `T_μν = T_νμ`, for `κ ≠ 0`
- `einstein_eq_zero_iff_ricci_eq_zero`: `G = 0 ↔ Ric = 0` if `n ≠ 2`
- `satisfiesEinsteinEquation_vacuum_iff`: in four dimensions, the vacuum equation with `Λ = 0` says
  that the Ricci tensor vanishes

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §95, §96
-/

@[expose] public section

open scoped Matrix Topology
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} {g : ChartMetric n} {Λ κ : ℝ} {T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {x : Fin n → ℝ}

/-- **Einstein's equation** `G_μν - Λ g_μν = κ T_μν` at every point of the chart, for the
stress-energy tensor `T_μν`.

This sign of the cosmological constant `Λ` belongs to the signature `(+,-,-,-)`: moving the term to
the right-hand side, `Λ > 0` corresponds to a positive vacuum energy density. -/
def SatisfiesEinsteinEquation (g : ChartMetric n) (cosmologicalConstant coupling : ℝ)
    (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ g.domain, g.einstein x - cosmologicalConstant • g.toFun x = coupling • T x

namespace SatisfiesEinsteinEquation

/-- The stress-energy tensor that solves Einstein's equation, for `κ ≠ 0`. -/
theorem stressEnergy_eq (h : SatisfiesEinsteinEquation g Λ κ T) (hκ : κ ≠ 0)
    (hx : x ∈ g.domain) : T x = κ⁻¹ • (g.einstein x - Λ • g.toFun x) := by
  rw [h x hx, inv_smul_smul₀ hκ]

/-- Einstein's equation only allows a symmetric stress-energy tensor. -/
theorem stressEnergy_symm (h : SatisfiesEinsteinEquation g Λ κ T) (hκ : κ ≠ 0)
    (hx : x ∈ g.domain) : (T x)ᵀ = T x := by
  rw [h.stressEnergy_eq hκ hx, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_smul, g.einstein_transpose hx, g.transpose_eq hx]

/-- **Local conservation of energy and momentum**: `∇_μ T^μν = 0`, where
`T^μν = g^μα T_αβ g^βν`. -/
theorem divergence_stressEnergy (h : SatisfiesEinsteinEquation g Λ κ T) (hκ : κ ≠ 0)
    (hx : x ∈ g.domain) (ν : Fin n) :
    g.divergence (fun y => g.inverse y * T y * g.inverse y) x ν = 0 := by
  have hG := g.smooth_einstein hx
  have hg := g.smooth x hx
  have hΛg : SmoothMatrixAt (fun y => Λ • g.toFun y) x := fun a b =>
    contDiffAt_const.mul (hg a b)
  have heq : T =ᶠ[𝓝 x] fun y => κ⁻¹ • (g.einstein y - Λ • g.toFun y) :=
    (g.eventually_mem hx).mono fun y hy => h.stressEnergy_eq hκ hy
  have hsum : SmoothMatrixAt (fun y => g.einstein y - Λ • g.toFun y) x := hG.sub hΛg
  have hT : SmoothMatrixAt T x := fun a b =>
    (contDiffAt_const.mul (hsum a b)).congr_of_eventuallyEq
      (heq.fun_comp fun M => M a b)
  have hDT : ∀ c, g.covDerivLower T x c = κ⁻¹ • g.covDerivLower g.einstein x c := fun c => by
    have h1 : g.covDerivLower T x c
        = g.covDerivLower (fun y => κ⁻¹ • (g.einstein y - Λ • g.toFun y)) x c := by
      rw [ChartMetric.covDerivLower, ChartMetric.covDerivLower, matrixDeriv_congr heq,
        heq.eq_of_nhds]
    rw [h1, g.covDerivLower_smul (f := fun _ => κ⁻¹) (differentiableAt_const _) hsum,
      g.covDerivLower_sub hG hΛg,
      g.covDerivLower_smul (f := fun _ => Λ) (differentiableAt_const _) hg,
      g.covDerivLower_metric hx]
    simp
  have hraise : ∀ a, g.covDerivUpper (fun y => g.inverse y * T y * g.inverse y) x a
      = κ⁻¹ • g.covDerivUpper g.einsteinUpper x a := fun a => by
    have h2 : g.covDerivUpper g.einsteinUpper x a
        = g.inverse x * g.covDerivLower g.einstein x a * g.inverse x :=
      g.covDerivUpper_raise hx hG
    rw [g.covDerivUpper_raise hx hT, h2, hDT, Matrix.mul_smul, Matrix.smul_mul]
  have h0 := g.divergence_einsteinUpper hx ν
  simp only [ChartMetric.divergence] at h0 ⊢
  simp only [hraise, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]

end SatisfiesEinsteinEquation

/-- The trace of the Einstein tensor is `(1 - n/2) R`. -/
theorem trace_inverse_mul_einstein (hx : x ∈ g.domain) :
    (g.inverse x * g.einstein x).trace = (1 - n / 2) * g.scalarCurvature x := by
  rw [ChartMetric.einstein, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    g.inverse_mul hx, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← ChartMetric.scalarCurvature]
  ring

/-- Except in two dimensions, the Einstein tensor vanishes exactly when the Ricci tensor does. -/
theorem einstein_eq_zero_iff_ricci_eq_zero (hn : n ≠ 2) (hx : x ∈ g.domain) :
    g.einstein x = 0 ↔ g.ricci x = 0 := by
  constructor
  · intro h
    have htr := trace_inverse_mul_einstein (g := g) hx
    rw [h, Matrix.mul_zero, Matrix.trace_zero] at htr
    have hc : (1 : ℝ) - n / 2 ≠ 0 := by
      intro hc
      have : (n : ℝ) = 2 := by linarith
      exact hn (by exact_mod_cast this)
    have hR : g.scalarCurvature x = 0 := (mul_eq_zero.1 htr.symm).resolve_left hc
    rwa [ChartMetric.einstein, hR, zero_div, zero_smul, sub_zero] at h
  · intro h
    rw [ChartMetric.einstein, ChartMetric.scalarCurvature, h]
    simp

/-- **The vacuum equation**: in four dimensions and with `Λ = 0`, Einstein's equation without matter
holds exactly when the Ricci tensor vanishes. -/
theorem satisfiesEinsteinEquation_vacuum_iff {g : ChartMetric 4} (κ : ℝ) :
    SatisfiesEinsteinEquation g 0 κ (fun _ => 0) ↔ ∀ x ∈ g.domain, g.ricci x = 0 := by
  refine forall₂_congr fun x hx => ?_
  rw [zero_smul, sub_zero, smul_zero, einstein_eq_zero_iff_ricci_eq_zero (by norm_num) hx]

end PhysicsMath.Relativity.General
