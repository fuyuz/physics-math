module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Relativity.Cosmology.Friedmann
public import PhysicsMath.Relativity.General.Examples.DeSitter

/-!
# Spatially flat universes: dust, radiation and a cosmological constant

Solutions with `k = 0` as examples that satisfy Einstein's equation:

| matter | `a(x⁰)` | `ε` | `p` | `Λ` |
|---|---|---|---|---|
| dust | `(x⁰)^(2/3)` | `4/(3 κ (x⁰)²)` | `0` | `0` |
| radiation | `(x⁰)^(1/2)` | `3/(4 κ (x⁰)²)` | `ε/3` | `0` |
| none | `e^(H x⁰)` | `0` | `0` | `3 H²` |

The last one is de Sitter spacetime, here in spherical coordinates; `Λ` agrees with
`satisfiesEinsteinEquation_deSitterMetric_iff`. The overall factor of `a` is chosen as `1`.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Main results
- `friedmannEquations_powerScaleFactor`: `a = (x⁰)^n`
- `satisfiesEinsteinEquation_dust`, `satisfiesEinsteinEquation_radiation`
- `satisfiesEinsteinEquation_exponential_iff`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §112
- R. M. Wald, *General Relativity*, §5.2
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The scale factor `a(x⁰) = (x⁰)^n` after the beginning `x⁰ = 0`. -/
noncomputable def powerScaleFactor (n : ℝ) : ScaleFactor where
  times := Ioi 0
  isOpen_times := isOpen_Ioi
  toFun t := t ^ n
  smooth _ ht := (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt
  pos _ ht := Real.rpow_pos_of_pos ht n

/-- `a'/a = n/x⁰` and `a''/a = n (n - 1)/(x⁰)²` for `a = (x⁰)^n`. -/
theorem powerScaleFactor_deriv (n : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (powerScaleFactor n).toFun t = n * (powerScaleFactor n).toFun t / t ∧
      deriv (deriv (powerScaleFactor n).toFun) t
        = n * (n - 1) * (powerScaleFactor n).toFun t / t ^ 2 := by
  change deriv (fun t : ℝ => t ^ n) t = n * t ^ n / t ∧
    deriv (deriv fun t : ℝ => t ^ n) t = n * (n - 1) * t ^ n / t ^ 2
  have h1 : ∀ (m : ℝ) {s : ℝ}, 0 < s →
      HasDerivAt (fun t : ℝ => t ^ m) (m * (s ^ m / s)) s := fun m s hs => by
    refine (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hs.ne']
  have heq : deriv (fun t : ℝ => t ^ n) =ᶠ[𝓝 t] fun s => n * (s ^ n / s) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => (h1 n hs).deriv
  refine ⟨by rw [(h1 n ht).deriv, mul_div_assoc], ?_⟩
  rw [heq.deriv_eq]
  have h := (((h1 n ht).fun_div (hasDerivAt_id t) ht.ne').const_mul n)
  simp only [id_eq] at h
  rw [h.deriv]
  field_simp

/-- **The flat universe with `a = (x⁰)^n`** solves the Friedmann equations with
`ε = 3 n²/(κ (x⁰)²)` and `p = n (2 - 3 n)/(κ (x⁰)²)`. -/
theorem friedmannEquations_powerScaleFactor (n : ℝ) {κ t : ℝ} (hκ : κ ≠ 0) (ht : 0 < t) :
    FriedmannEquations (powerScaleFactor n) 0 0 κ (fun t => 3 * n ^ 2 / (κ * t ^ 2))
      (fun t => n * (2 - 3 * n) / (κ * t ^ 2)) t := by
  have ha := (powerScaleFactor n).ne_zero (t := t) ht
  obtain ⟨h1, h2⟩ := powerScaleFactor_deriv n ht
  have ht' := ht.ne'
  constructor
  · rw [h1]
    field_simp
    ring
  · rw [h1, h2]
    field_simp
    ring

/-- **Dust in a flat universe**: `a ∝ t^(2/3)` and `ε = 4/(3 κ (x⁰)²)`. -/
theorem satisfiesEinsteinEquation_dust {κ : ℝ} (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (flrwMetric (powerScaleFactor (2 / 3)) 0) 0 κ
      (comovingFluid (powerScaleFactor (2 / 3)) 0 (fun t => 4 / (3 * κ * t ^ 2)) fun _ => 0) :=
  satisfiesEinsteinEquation_flrwMetric_iff.2 fun _ ht =>
    (friedmannEquations_powerScaleFactor (2 / 3) hκ ht).congr (by ring) (by ring)

/-- **Radiation in a flat universe**: `a ∝ t^(1/2)`, `ε = 3/(4 κ (x⁰)²)` and `p = ε/3`. -/
theorem satisfiesEinsteinEquation_radiation {κ : ℝ} (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (flrwMetric (powerScaleFactor (1 / 2)) 0) 0 κ
      (comovingFluid (powerScaleFactor (1 / 2)) 0 (fun t => 3 / (4 * κ * t ^ 2))
        fun t => 3 / (4 * κ * t ^ 2) / 3) :=
  satisfiesEinsteinEquation_flrwMetric_iff.2 fun _ ht =>
    (friedmannEquations_powerScaleFactor (1 / 2) hκ ht).congr (by ring) (by ring)

/-- The scale factor `a(x⁰) = e^(H x⁰)`. -/
noncomputable def exponentialScaleFactor (H : ℝ) : ScaleFactor where
  times := univ
  isOpen_times := isOpen_univ
  toFun t := Real.exp (H * t)
  smooth := (contDiff_const.mul contDiff_id).exp.contDiffOn
  pos _ _ := Real.exp_pos _

theorem exponentialScaleFactor_deriv (H t : ℝ) :
    deriv (exponentialScaleFactor H).toFun t = H * (exponentialScaleFactor H).toFun t ∧
      deriv (deriv (exponentialScaleFactor H).toFun) t
        = H ^ 2 * (exponentialScaleFactor H).toFun t := by
  change deriv (fun t => Real.exp (H * t)) t = H * Real.exp (H * t) ∧
    deriv (deriv fun t => Real.exp (H * t)) t = H ^ 2 * Real.exp (H * t)
  have h : ∀ s, HasDerivAt (fun t => Real.exp (H * t)) (H * Real.exp (H * s)) s := fun s => by
    refine ((hasDerivAt_id s).const_mul H).exp.congr_deriv ?_
    simp [mul_comm]
  have hd : deriv (fun t => Real.exp (H * t)) = fun s => H * Real.exp (H * s) :=
    funext fun s => (h s).deriv
  rw [hd]
  refine ⟨rfl, ?_⟩
  rw [((h t).const_mul H).deriv]
  ring

/-- **De Sitter spacetime as a flat universe without matter**: `a = e^(H x⁰)` solves the vacuum
equation exactly when `Λ = 3 H²`. -/
theorem satisfiesEinsteinEquation_exponential_iff (H Λ κ : ℝ) :
    SatisfiesEinsteinEquation (flrwMetric (exponentialScaleFactor H) 0) Λ κ
        (comovingFluid (exponentialScaleFactor H) 0 (fun _ => 0) fun _ => 0)
      ↔ Λ = 3 * H ^ 2 := by
  have key : ∀ t, FriedmannEquations (exponentialScaleFactor H) 0 Λ κ (fun _ => 0) (fun _ => 0) t
      ↔ Λ = 3 * H ^ 2 := fun t => by
    have ha := (exponentialScaleFactor H).ne_zero (t := t) (mem_univ t)
    obtain ⟨h1, h2⟩ := exponentialScaleFactor_deriv H t
    have e1 : 3 * (deriv (exponentialScaleFactor H).toFun t ^ 2 + 0)
        / (exponentialScaleFactor H).toFun t ^ 2 = 3 * H ^ 2 := by
      rw [h1]
      field_simp
      ring
    have e2 : 2 * deriv (deriv (exponentialScaleFactor H).toFun) t
          / (exponentialScaleFactor H).toFun t
        + (deriv (exponentialScaleFactor H).toFun t ^ 2 + 0)
          / (exponentialScaleFactor H).toFun t ^ 2 = 3 * H ^ 2 := by
      rw [h1, h2]
      field_simp
      ring
    constructor
    · intro h
      have := h.first
      rw [e1, mul_zero] at this
      linarith
    · intro h
      exact ⟨by rw [e1, h, mul_zero, sub_self], by rw [e2, h, mul_zero, sub_self, neg_zero]⟩
  rw [satisfiesEinsteinEquation_flrwMetric_iff]
  exact ⟨fun h => (key 0).1 (h 0 (mem_univ _)), fun h t _ => (key t).2 h⟩

/-- The flat exponential universe and the de Sitter metric need the same cosmological constant. -/
theorem satisfiesEinsteinEquation_exponential_iff_deSitter (H Λ κ : ℝ) :
    SatisfiesEinsteinEquation (flrwMetric (exponentialScaleFactor H) 0) Λ κ
        (comovingFluid (exponentialScaleFactor H) 0 (fun _ => 0) fun _ => 0)
      ↔ SatisfiesEinsteinEquation (deSitterMetric H) Λ κ (fun _ => 0) := by
  rw [satisfiesEinsteinEquation_exponential_iff, satisfiesEinsteinEquation_deSitterMetric_iff]

end PhysicsMath.Relativity.Cosmology
