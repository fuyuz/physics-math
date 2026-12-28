module

public import PhysicsMath.CondensedMatter.Superconductivity.GinzburgLandau

/-!
# Examples: the homogeneous superconductor and the normal state

Two states that satisfy the postulate, so that it is not empty.

## Physical assumptions
- Stationarity of the free energy (`Postulates.lean`); both states are shown to satisfy it.

## Main results
- `isStationary_condensate`: `ψ = const` with `|ψ|² = -α/β` and `A = 0`
- `isStationary_normal`: `ψ = 0` in a uniform magnetic field of any strength; a normal metal can
  be penetrated by a uniform field
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable (M : Material)

/-- The kinetic momentum of the zero order parameter vanishes. -/
@[simp]
theorem kineticMomentum_zero (A : Space → Space) (i : Fin 3) :
    kineticMomentum M A (fun _ => 0) i = fun _ => 0 := by
  funext x
  simp [kineticMomentum]

/-- **The homogeneous superconductor**: a constant order parameter with `|ψ|² = -α/β` and no
vector potential is stationary. -/
theorem isStationary_condensate {z : ℂ} (hz : ‖z‖ ^ 2 = -M.α / M.β) :
    IsStationary M (fun _ => z) 0 := by
  have hA : ContDiff ℝ 2 (0 : Space → Space) := contDiff_const (c := (0 : Space))
  refine (isStationary_iff contDiff_const hA).2 ⟨fun x => ?_, fun x => ?_⟩
  · have hP : ∀ i, kineticMomentum M 0 (fun _ => z) i = fun _ => 0 := by
      intro i
      funext y
      simp [kineticMomentum]
    have hb : M.β * ‖z‖ ^ 2 = -M.α := by
      rw [hz]
      exact mul_div_cancel₀ _ M.β_pos.ne'
    simp only [glOperator, hP, kineticMomentum_zero, Finset.sum_const_zero, zero_div, add_zero, hb]
    push_cast
    ring
  · have hc : curl (0 : Space → Space) = 0 := by
      funext y i
      fin_cases i <;> simp [curl]
    funext i
    rw [hc]
    fin_cases i <;> simp [curl, supercurrent, kineticMomentum]

/-- The vector potential `(0, B x₀, 0)` of a uniform field `B` along the third axis. -/
def uniformFieldPotential (B : ℝ) (x : Space) : Space :=
  ![0, B * x 0, 0]

theorem contDiff_uniformFieldPotential {n : ℕ∞ω} (B : ℝ) :
    ContDiff ℝ n (uniformFieldPotential B) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  · exact contDiff_const

/-- `∇×(0, B x₀, 0) = (0, 0, B)`. -/
theorem curl_uniformFieldPotential (B : ℝ) :
    curl (uniformFieldPotential B) = fun _ => ![0, 0, B] := by
  funext x i
  have h : partialDeriv 0 (fun z : Space => B * z 0) x = B := by
    have hd : HasFDerivAt (fun z : Space => B * z 0)
        (B • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul B
    simp [partialDeriv, hd.fderiv]
  have h2 : partialDeriv 2 (fun z : Space => B * z 0) x = 0 := by
    have hd : HasFDerivAt (fun z : Space => B * z 0)
        (B • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul B
    simp [partialDeriv, hd.fderiv]
  fin_cases i <;> simp [curl, uniformFieldPotential, h, h2]

/-- **The normal state**: `ψ = 0` in a uniform magnetic field is stationary. -/
theorem isStationary_normal (B : ℝ) :
    IsStationary M (fun _ => 0) (uniformFieldPotential B) := by
  refine (isStationary_iff contDiff_const (contDiff_uniformFieldPotential B)).2
    ⟨fun x => ?_, fun x => ?_⟩
  · simp [glOperator]
  · funext i
    rw [curl_uniformFieldPotential]
    fin_cases i <;> simp [curl, supercurrent]

end PhysicsMath.CondensedMatter.Superconductivity
