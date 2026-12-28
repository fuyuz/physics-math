module

public import PhysicsMath.QuantumMechanics.Channels.Kraus
public import PhysicsMath.QuantumMechanics.OpenSystems.Postulates

/-!
# Example: the postulate without continuity

Measuring the basis at every time `t > 0` and doing nothing at `t = 0` is a family of physical
operations with `f 0 = id` and `f (s + t) = f s ∘ f t`, but not continuous at `t = 0`. So the
continuity in `IsMemorylessEvolution` does not follow from the rest. That complete positivity does
not follow either is shown by `exists_positive_evolution` in `RotationBound.lean`.

## Main results
- `exists_discontinuous_evolution`
-/

@[expose] public section

open Filter InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels

/-- **Continuity is an independent assumption.** -/
theorem exists_discontinuous_evolution :
    ∃ f : ℝ≥0 → DensityOperator (EuclideanSpace ℂ (Fin 2)) →
        DensityOperator (EuclideanSpace ℂ (Fin 2)),
      (∀ t, IsPhysicalOperation (f t)) ∧ f 0 = id ∧ (∀ s t ρ, f (s + t) ρ = f s (f t ρ)) ∧
        ¬IsMemorylessEvolution f := by
  set b := EuclideanSpace.basisFun (Fin 2) ℂ with hb
  set P : Fin 2 → Op (EuclideanSpace ℂ (Fin 2)) := fun i => rankOne ℂ (b i) (b i) with hP
  have hPP : ∀ i j, P i * P j = if i = j then P i else 0 := fun i j => by
    rw [hP, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, b.inner_eq_ite]
    split_ifs with h
    · rw [one_smul, h]
    · rw [zero_smul]
  have hPstar : ∀ i, star (P i) = P i := fun i =>
    (isPositive_rankOne_self _).isSelfAdjoint.star_eq
  have hD : IsChannel (krausMap P) := by
    refine (isChannel_iff_kraus _).mpr ⟨2, P, ?_, rfl⟩
    simp only [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, hPstar, hPP,
      ite_true]
    exact b.sum_rankOne_eq_id
  have hDD : ∀ X, krausMap P (krausMap P X) = krausMap P X := fun X => by
    have h : ∀ Y, krausMap P Y = ∑ i, P i * Y * P i := fun Y => by
      simp only [krausMap_apply, ← ContinuousLinearMap.star_eq_adjoint, hPstar,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    simp only [h, Fin.sum_univ_two, mul_add, add_mul, mul_assoc, hPP, zero_ne_one, one_ne_zero,
      ite_true, ite_false, mul_zero, add_zero, zero_add]
    simp only [← mul_assoc, hPP, ite_true]
  set D := applyMap (krausMap P) hD.completelyPositive.isPositiveMap hD.tracePreserving with hDdef
  have hDD' : ∀ ρ, D (D ρ) = D ρ := fun ρ => DensityOperator.ext (hDD ρ.op)
  set f : ℝ≥0 → DensityOperator (EuclideanSpace ℂ (Fin 2)) →
      DensityOperator (EuclideanSpace ℂ (Fin 2)) := fun t => if t = 0 then id else D with hf
  have hf0 : f 0 = id := ite_eq_left rfl
  have hfpos : ∀ t, t ≠ 0 → f t = D := fun t ht => ite_eq_right ht
  refine ⟨f, fun t => ?_, hf0, fun s t ρ => ?_, fun h => ?_⟩
  · by_cases ht : t = 0
    · rw [ht, hf0]
      exact (isPhysicalOperation_iff _).mpr ⟨LinearMap.id,
        (isChannel_iff_kraus _).mpr ⟨1, fun _ => 1, by
          simp [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def],
          LinearMap.ext fun X => by
            simp [krausMap_apply, ← ContinuousLinearMap.star_eq_adjoint,
              ← ContinuousLinearMap.mul_def]⟩, fun _ => rfl⟩
    · rw [hfpos t ht]
      exact hD.isPhysicalOperation
  · by_cases hs : s = 0
    · rw [hs, zero_add, hf0, id]
    by_cases ht : t = 0
    · rw [ht, add_zero, hf0, id]
    have hst : s + t ≠ 0 := fun hst => hs (add_eq_zero.mp hst).1
    rw [hfpos _ hst, hfpos _ hs, hfpos _ ht, hDD']
  · -- the superposition of the two basis vectors loses its coherence at once
    set ψ : EuclideanSpace ℂ (Fin 2) := (Real.sqrt 2 : ℂ)⁻¹ • (b 0 + b 1) with hψ
    have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hnorm : ‖ψ‖ = 1 := by
      have h01 : ‖b 0 + b 1‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), pow_two,
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (b.inner_eq_zero zero_ne_one),
          b.norm_eq_one, b.norm_eq_one]
        norm_num
      rw [hψ, norm_smul, h01, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]
    set ρ := ofState (⟨ψ, hnorm⟩ : State (EuclideanSpace ℂ (Fin 2)))
    have hρ : ⟪b 0, ρ.op (b 1)⟫_ℂ = 2⁻¹ := by
      change ⟪b 0, rankOne ℂ ψ ψ (b 1)⟫_ℂ = 2⁻¹
      rw [rankOne_apply, inner_smul_right, hψ, inner_smul_left, inner_smul_right, inner_add_left,
        inner_add_right]
      simp only [b.inner_eq_ite, zero_ne_one, ite_true, ite_false, add_zero,
        zero_add, mul_one, map_inv₀, Complex.conj_ofReal, hsq]
    have hD0 : ⟪b 0, (D ρ).op (b 1)⟫_ℂ = 0 := by
      change ⟪b 0, krausMap P ρ.op (b 1)⟫_ℂ = 0
      simp [krausMap_apply, hP, ← ContinuousLinearMap.star_eq_adjoint,
        (isPositive_rankOne_self _).isSelfAdjoint.star_eq, Fin.sum_univ_two, rankOne_apply,
        inner_smul_right, b.inner_eq_ite]
    have hc := ((innerSL ℂ (b 0)).comp (ContinuousLinearMap.apply ℂ _ (b 1))).continuous.tendsto
      ρ.op |>.comp (h.continuous_zero ρ)
    have h0 : Tendsto (fun t : ℝ≥0 => ⟪b 0, (f t ρ).op (b 1)⟫_ℂ) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t ht => by
        simp only [hfpos t ht, hD0]
    have h1 := tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) h0
    change ⟪b 0, ρ.op (b 1)⟫_ℂ = 0 at h1
    rw [hρ] at h1
    norm_num at h1

end PhysicsMath.QuantumMechanics.OpenSystems
