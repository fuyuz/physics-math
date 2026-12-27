module

public import PhysicsMath.QuantumMechanics.Foundations.Postulates
public import PhysicsMath.QuantumMechanics.Unbounded.Postulates

/-!
# Agreement with the postulates for bounded operators

The postulates of `Unbounded/Postulates.lean` reduce to those of `Foundations` where both apply.

## Main results
- `isUnboundedSchrodingerEvolution_ofBounded_iff`: the Schrödinger equations agree for a bounded
  Hamiltonian
- `isDiscreteBornDistribution_ofFinite_iff`: the Born rules agree for finitely many outcomes
- `IsDiscreteBornDistribution.hasSum_one`: the Born probabilities of countably many outcomes form a
  probability distribution
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Unbounded

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- **The Schrödinger equations agree** for a bounded Hamiltonian. -/
theorem isUnboundedSchrodingerEvolution_ofBounded_iff (ħ : ℝ) (Ham : Observable H) (ψ : ℝ → H) :
    IsUnboundedSchrodingerEvolution ħ (ofBounded Ham) ψ ↔ IsSchrodingerEvolution ħ Ham ψ :=
  ⟨fun h => ⟨h.hbar_pos, h.differentiable, h.schrodinger⟩,
    fun h => ⟨h.hbar_pos, fun t => mem_domain_ofBounded Ham (ψ t), h.differentiable,
      h.schrodinger⟩⟩

/-- A measurement with finitely many outcomes as a discrete measurement. -/
def DiscreteMeasurement.ofFinite [Fintype ι] (M : ProjectiveMeasurement H ι) :
    DiscreteMeasurement H ι where
  proj := M.proj
  isStarProjection := M.isStarProjection
  hasSum_proj v := by
    have h := hasSum_fintype fun i => M.proj i v
    rwa [M.sum_proj_apply] at h

/-- **The Born rules agree** for finitely many outcomes. -/
theorem isDiscreteBornDistribution_ofFinite_iff [Fintype ι] (M : ProjectiveMeasurement H ι)
    (ψ : State H) (p : ι → ℝ) :
    IsDiscreteBornDistribution (DiscreteMeasurement.ofFinite M) ψ p ↔ IsBornDistribution M ψ p :=
  ⟨fun h => ⟨h.born⟩, fun h => ⟨h.born⟩⟩

/-- `∑ i, ‖P i v‖² = ‖v‖²`. -/
theorem DiscreteMeasurement.hasSum_norm_sq (M : DiscreteMeasurement H ι) (v : H) :
    HasSum (fun i => ‖M.proj i v‖ ^ 2) (‖v‖ ^ 2) := by
  have h1 := (M.hasSum_proj v).mapL (innerSL ℂ v)
  have h2 := h1.mapL Complex.reCLM
  have hi : ∀ i, (⟪v, M.proj i v⟫_ℂ).re = ‖M.proj i v‖ ^ 2 := by
    intro i
    have hsymm := (M.isStarProjection i).isSelfAdjoint.isSymmetric v (M.proj i v)
    have hidem : M.proj i (M.proj i v) = M.proj i v := by
      rw [← mul_apply_eq_comp, (M.isStarProjection i).isIdempotentElem.eq]
    simp only [ContinuousLinearMap.coe_coe] at hsymm
    rw [hidem] at hsymm
    rw [← hsymm]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [innerSL_apply_apply, Complex.reCLM_apply, hi, hv] using h2

/-- The Born probabilities of the outcomes add up to one. -/
theorem IsDiscreteBornDistribution.hasSum_one {M : DiscreteMeasurement H ι} {ψ : State H}
    {p : ι → ℝ} (h : IsDiscreteBornDistribution M ψ p) : HasSum p 1 := by
  have := M.hasSum_norm_sq ψ.vec
  rw [ψ.norm_vec, one_pow] at this
  rwa [show p = fun i => ‖M.proj i ψ.vec‖ ^ 2 from funext h.born]

end PhysicsMath.QuantumMechanics.Unbounded
