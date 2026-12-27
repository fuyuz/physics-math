module

public import PhysicsMath.GaugeTheory.YangMills.FieldEquations
public import PhysicsMath.GaugeTheory.YangMills.FirstVariation

/-!
# Stationary action is equivalent to the Yang–Mills equations

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Postulates.lean`).

## Main results
- `IsStationary.solvesYangMills`: a stationary potential satisfies `2c D_μ F^μν = J^ν`
- `SolvesYangMills.isStationary`: a solution is stationary
- `isStationary_iff_solvesYangMills`: the two conditions are equivalent

The variations take values in `𝔤` only. The equation nevertheless follows completely, because both
sides lie in `𝔤` and the trace form is nondegenerate on `𝔤`.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.2
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {𝔤 : GaugeAlgebra n} {c : ℝ} {J : Current n} {A : Potential n}

/-- **The Yang–Mills equations from stationary action.** -/
theorem IsStationary.solvesYangMills (h : IsStationary 𝔤 c J A) : SolvesYangMills 𝔤 c J A := by
  refine ⟨h.contDiff, h.takesValues, fun x κ => ?_⟩
  set R : FourVector → CMatrix n := fun y => J y κ - (2 * c) • covDiv A y κ with hR
  have hRm : ∀ y, R y ∈ 𝔤.carrier := fun y =>
    sub_mem (h.current_takesValues y κ)
      (𝔤.carrier.smul_mem _ (covDiv_mem h.contDiff h.takesValues y κ))
  have hRc : Continuous R := ((continuous_apply κ).comp h.continuous_current).sub
    ((continuous_covDiv h.contDiff κ).const_smul (2 * c))
  -- `⟨R, X⟩ = 0` for every `X` in `𝔤`
  have key : ∀ X ∈ 𝔤.carrier, traceForm n (R x) X = 0 := by
    intro X hX
    refine eq_zero_of_integral_mul_eq_zero (continuous_traceForm hRc continuous_const)
      (fun φ hφ hφs => ?_) x
    -- vary only the component `a_κ`, in the direction `X`
    set a : Potential n := fun y => Pi.single κ (φ y • X) with ha_def
    have ha : ContDiff ℝ ∞ a := by
      refine contDiff_pi.2 fun ν => ?_
      rcases eq_or_ne ν κ with rfl | hν
      · simp only [ha_def, Pi.single_eq_same]
        exact hφ.smul contDiff_const
      · simpa [ha_def, hν] using contDiff_const
    have has : HasCompactSupport a :=
      hφs.comp_left (g := fun t : ℝ => (Pi.single κ (t • X) : Fin 4 → CMatrix n))
        (by rw [zero_smul, Pi.single_zero])
    have ham : TakesValues 𝔤 a := fun y ν => by
      rcases eq_or_ne ν κ with rfl | hν
      · simpa [ha_def] using 𝔤.carrier.smul_mem _ hX
      · simp [ha_def, hν]
    have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
    have h0 := (h.stationary a ha has ham).unique
      (hasDerivAt_actionChange h.contDiff h.continuous_current ha1 has)
    rw [integral_linearVariation h.contDiff h.continuous_current ha1 has,
      Finset.sum_eq_single κ] at h0
    · rw [h0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [ha_def, Pi.single_eq_same, map_smul, smul_eq_mul, hR]
    · intro ν _ hν
      simp [ha_def, hν]
    · simp
  have h0 : R x = 0 :=
    eq_zero_of_traceForm_self (𝔤.star_eq_neg _ (hRm x)) (key _ (hRm x))
  exact (sub_eq_zero.1 h0).symm

/-- A solution of the Yang–Mills equations makes the action stationary. -/
theorem SolvesYangMills.isStationary (h : SolvesYangMills 𝔤 c J A) : IsStationary 𝔤 c J A := by
  refine ⟨h.contDiff, h.takesValues, h.continuous_current, h.current_takesValues,
    fun a ha has _ => ?_⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have hd := hasDerivAt_actionChange (c := c) h.contDiff h.continuous_current ha1 has
  rw [integral_linearVariation h.contDiff h.continuous_current ha1 has] at hd
  simpa only [h.equation, sub_self, map_zero, LinearMap.zero_apply, integral_zero,
    Finset.sum_const_zero] using hd

/-- **Stationary action is equivalent to the Yang–Mills equations** `2c D_μ F^μν = J^ν`. -/
theorem isStationary_iff_solvesYangMills : IsStationary 𝔤 c J A ↔ SolvesYangMills 𝔤 c J A :=
  ⟨IsStationary.solvesYangMills, SolvesYangMills.isStationary⟩

end PhysicsMath.GaugeTheory.YangMills
