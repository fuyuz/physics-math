module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.Relativity.Special.Postulates
public import PhysicsMath.SpaceTime.Minkowski.Lorentz

/-!
# Changes of inertial frame are Poincaré transformations

## Main results
- `IsInertialFrameChange.exists_lorentz`: `f x = Λ x + a` with `Λ` in the Lorentz group
- `isInertialFrameChange_iff`: the changes of inertial frame are exactly these maps
- `IsInertialFrameChange.lightlike_iff`: a light signal in one frame is a light signal in the other

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
- E. C. Zeeman, *Causality implies the Lorentz group*, J. Math. Phys. 5 (1964), for related results
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- Every Poincaré transformation `x ↦ Λ x + a` preserves the interval. -/
theorem isInertialFrameChange_lorentz_add (Λ : lorentzGroup) (a : FourVector) :
    IsInertialFrameChange fun x => Λ.1 x + a := by
  intro x y
  have h : Λ.1 x + a - (Λ.1 y + a) = Λ.1 (x - y) := by rw [map_sub]; abel
  rw [h, lorentzGroup.minkowski_apply_apply]

/-- A Lorentz transformation is a change of inertial frame. -/
theorem isInertialFrameChange_lorentz (Λ : lorentzGroup) : IsInertialFrameChange Λ.1 := by
  simpa using isInertialFrameChange_lorentz_add Λ 0

namespace IsInertialFrameChange

variable {f g : FourVector → FourVector}

/-- Performing two changes of frame one after the other is a change of frame. -/
theorem comp (hf : IsInertialFrameChange f) (hg : IsInertialFrameChange g) :
    IsInertialFrameChange (f ∘ g) :=
  fun x y => (hf (g x) (g y)).trans (hg x y)

/-- Seen from the image of the origin, a change of frame preserves inner products. This follows from
the invariance of the interval by polarization. -/
theorem minkowski_sub_zero (hf : IsInertialFrameChange f) (x y : FourVector) :
    minkowski (f x - f 0) (f y - f 0) = minkowski x y := by
  have polarization : ∀ u v : FourVector,
      minkowski u v = (minkowski u u + minkowski v v - minkowski (u - v) (u - v)) / 2 := by
    intro u v
    simp only [map_sub, LinearMap.sub_apply, minkowski_comm v u]
    ring
  rw [polarization (f x - f 0), polarization x, sub_sub_sub_cancel_right, hf x 0, hf y 0, hf x y,
    sub_zero, sub_zero]

/-- **The changes of inertial frame are Poincaré transformations**: there are a Lorentz
transformation `Λ` and a translation `a` of space and time with `f x = Λ x + a`. In particular the
map is affine and bijective, although neither was assumed. -/
theorem exists_lorentz (hf : IsInertialFrameChange f) :
    ∃ (Λ : lorentzGroup) (a : FourVector), ∀ x, f x = Λ.1 x + a := by
  -- The images of the standard basis vectors, seen from the image of the origin.
  set e : Fin 4 → FourVector := fun μ => Pi.single μ 1 with he
  set b : Fin 4 → FourVector := fun μ => f (e μ) - f 0 with hb
  have gram : ∀ (x : FourVector) μ, minkowski (f x - f 0) (b μ) = minkowski x (e μ) :=
    fun x μ => hf.minkowski_sub_zero x (e μ)
  -- They have the Gram matrix of the standard basis, so they are linearly independent.
  have independent : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro k hk μ
    have h : minkowski (∑ ν, k ν • b ν) (b μ) = minkowski (∑ ν, k ν • e ν) (e μ) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun ν _ => by rw [gram (e ν) μ]
    have hsum : (∑ ν, k ν • e ν) = k := (pi_eq_sum_univ' k).symm
    rw [hk, map_zero, LinearMap.zero_apply, hsum, minkowski_single_right] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (metricSign_ne_zero μ)
  let basis := basisOfLinearIndependentOfCardEqFinrank independent
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hbasis : ⇑basis = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  -- The linear map with the same values on the standard basis.
  let L : FourVector →ₗ[ℝ] FourVector := ∑ ν, (LinearMap.proj ν).smulRight (b ν)
  have hL : ∀ x : FourVector, L x = ∑ ν, x ν • b ν := fun x => by
    simp [L]
  have linear : ∀ x, f x - f 0 = L x := by
    intro x
    have h : ∀ μ, minkowski (f x - f 0) (b μ) = minkowski (L x) (b μ) := by
      intro μ
      have hx : x = ∑ ν, x ν • e ν := pi_eq_sum_univ' x
      rw [gram x μ, hL]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun ν _ => by rw [gram (e ν) μ]
    have hforms : minkowski (f x - f 0) = minkowski (L x) :=
      basis.ext fun μ => by rw [hbasis]; exact h μ
    exact eq_of_minkowski_eq fun w => by rw [hforms]
  have preserves : ∀ u v, minkowski (L u) (L v) = minkowski u v := fun u v => by
    rw [← linear, ← linear, hf.minkowski_sub_zero]
  refine ⟨lorentzGroup.ofLinearMap L preserves, f 0, fun x => ?_⟩
  rw [lorentzGroup.ofLinearMap_apply, ← linear, sub_add_cancel]

/-- A change of inertial frame is bijective. -/
theorem bijective (hf : IsInertialFrameChange f) : Function.Bijective f := by
  obtain ⟨Λ, a, h⟩ := hf.exists_lorentz
  have hf' : f = (fun y => y + a) ∘ Λ.1 := funext h
  rw [hf']
  exact (Equiv.addRight a).bijective.comp Λ.1.bijective

/-- **Constancy of the speed of light**: two events are joined by a light signal in one inertial
frame exactly when they are in the other. -/
theorem lightlike_iff (hf : IsInertialFrameChange f) (x y : FourVector) :
    minkowski (f y - f x) (f y - f x) = 0 ↔ minkowski (y - x) (y - x) = 0 := by
  rw [hf y x]

end IsInertialFrameChange

/-- A map is a change of inertial frame exactly when it is a Poincaré transformation. -/
theorem isInertialFrameChange_iff (f : FourVector → FourVector) :
    IsInertialFrameChange f ↔
      ∃ (Λ : lorentzGroup) (a : FourVector), ∀ x, f x = Λ.1 x + a := by
  refine ⟨fun hf => hf.exists_lorentz, fun ⟨Λ, a, h⟩ => ?_⟩
  rw [show f = fun x => Λ.1 x + a from funext h]
  exact isInertialFrameChange_lorentz_add Λ a

end PhysicsMath.Relativity.Special
