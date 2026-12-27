module

public import PhysicsMath.GaugeTheory.YangMills.Classification
public import PhysicsMath.GaugeTheory.YangMills.Conservation

/-!
# The vacuum, constant potentials and the failure of superposition

## Physical assumptions
None beyond the field equations, `SolvesYangMills`, which are equivalent to stationary action.

## Main results
- `solvesYangMills_zero`, `solvesYangMills_pureGauge`: `A = 0` and its gauge transforms
  `-(∂U) U⁻¹` are vacuum solutions with `F = 0`. So the postulate can be satisfied.
- `fieldStrength_const`: a constant potential has `F_μν = [A_μ, A_ν]`, so a constant commuting
  potential is a vacuum solution with `F = 0`, and every constant potential solves the equations
  with a suitable constant current
- `not_superposition`: two constant `su(2)` vacuum solutions whose sum is not a solution. The sum
  has `F_12 ≠ 0`: the gauge field interacts with itself.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {U : FourVector → G}
  {𝔤 : GaugeAlgebra n} {c : ℝ}

/-! ### The vacuum -/

/-- The field strength of a constant potential is the commutator `[A_μ, A_ν]`. -/
theorem fieldStrength_const (a : Fin 4 → CMatrix n) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (fun _ => a) x μ ν = ⁅a μ, a ν⁆ := by
  simp [fieldStrength]

/-- For a constant potential, `D_μ F^μν = η^μμ η^νν [A_μ, [A_μ, A_ν]]`, summed over `μ`. -/
theorem covDiv_const (a : Fin 4 → CMatrix n) (x : FourVector) (ν : Fin 4) :
    covDiv (fun _ => a) x ν = ∑ μ, (metricSign μ * metricSign ν) • ⁅a μ, ⁅a μ, a ν⁆⁆ := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : (fun y => fieldStrengthUp (fun _ => a) y μ ν)
      = fun _ => (metricSign μ * metricSign ν) • ⁅a μ, a ν⁆ :=
    funext fun y => by rw [fieldStrengthUp, fieldStrength_const]
  rw [covAdj, h, partialDeriv_const, zero_add, fieldStrengthUp, fieldStrength_const]
  simp only [Ring.lie_def, smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- A constant `𝔤`-valued potential solves the equations with the constant current
`J^ν = 2c ∑_μ η^μμ η^νν [A_μ, [A_μ, A_ν]]`. -/
theorem solvesYangMills_const {a : Fin 4 → CMatrix n} (ha : ∀ μ, a μ ∈ 𝔤.carrier) :
    SolvesYangMills 𝔤 c
      (fun _ ν => (2 * c) • ∑ μ, (metricSign μ * metricSign ν) • ⁅a μ, ⁅a μ, a ν⁆⁆)
      (fun _ => a) :=
  ⟨contDiff_const, fun _ μ => ha μ, fun x ν => by rw [covDiv_const]⟩

/-- **Constant commuting potentials** are vacuum solutions, with `F = 0`. -/
theorem solvesYangMills_const_commuting {a : Fin 4 → CMatrix n} (ha : ∀ μ, a μ ∈ 𝔤.carrier)
    (hc : ∀ μ ν, Commute (a μ) (a ν)) :
    SolvesYangMills 𝔤 c 0 (fun _ => a)
      ∧ ∀ x μ ν, fieldStrength (fun _ => a) x μ ν = 0 := by
  have h : ∀ μ ν, ⁅a μ, a ν⁆ = 0 := fun μ ν => (hc μ ν).lie_eq
  refine ⟨⟨contDiff_const, fun _ μ => ha μ, fun x ν => ?_⟩, fun x μ ν => by
    rw [fieldStrength_const, h]⟩
  rw [covDiv_const, Finset.sum_eq_zero fun μ _ => ?_, smul_zero]
  · rfl
  · rw [h]
    simp [Ring.lie_def]

/-- **The vacuum** `A = 0` solves the equations without current. -/
theorem solvesYangMills_zero : SolvesYangMills 𝔤 c 0 0 :=
  (solvesYangMills_const_commuting (a := 0) (fun _ => zero_mem _)
    fun _ _ => Commute.zero_left _).1

theorem fieldStrength_zero (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (0 : Potential n) x μ ν = 0 := by
  have h : (0 : Potential n) = fun _ => 0 := rfl
  rw [h, fieldStrength_const]
  simp [Ring.lie_def]

/-- **Pure gauges** `A_μ = -(∂_μ U) U⁻¹` are vacuum solutions. -/
theorem solvesYangMills_pureGauge (hc : IsCompatible G 𝔤) (hU : ContDiff ℝ 3 (mat U)) :
    SolvesYangMills 𝔤 c 0 (gaugeTransform U 0) := by
  have h := (solvesYangMills_zero (𝔤 := 𝔤) (c := c)).gauge hc hU
  have e : (fun x ν => mat U x * (0 : Current n) x ν * star (mat U x)) = 0 := by
    funext x ν
    simp
  rwa [e] at h

/-- The field strength of a pure gauge vanishes. -/
theorem fieldStrength_pureGauge (hU : ContDiff ℝ 2 (mat U)) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (gaugeTransform U 0) x μ ν = 0 := by
  have h0 : ContDiff ℝ 1 (0 : Potential n) := contDiff_const
  rw [fieldStrength_gaugeTransform hU h0, fieldStrength_zero, Matrix.mul_zero, Matrix.zero_mul]

/-! ### Self-interaction: no superposition -/

/-- The constant potential whose only nonzero component is `A_κ = X`. -/
def single (κ : Fin 4) (X : CMatrix n) : Potential n := fun _ => Pi.single κ X

theorem solvesYangMills_single {X : CMatrix n} (hX : X ∈ 𝔤.carrier) (κ : Fin 4) :
    SolvesYangMills 𝔤 c 0 (single κ X) := by
  refine (solvesYangMills_const_commuting (a := Pi.single κ X) (fun μ => ?_) fun μ ν => ?_).1
  · rcases eq_or_ne μ κ with rfl | h
    · simpa using hX
    · simp [h]
  · rcases eq_or_ne μ κ with rfl | h
    · rcases eq_or_ne ν μ with rfl | h'
      · exact Commute.refl _
      · simp [h']
    · simp [h]

/-- **The superposition principle fails**: the `su(2)` potentials `A_1 = i σ₁` and `A_2 = i σ₂`,
all other components zero, are each vacuum solutions, but their sum is not. -/
theorem not_superposition (hc : c ≠ 0) :
    SolvesYangMills (specialUnitaryAlgebra 2) c 0 (single 1 (pauliBasis 0))
      ∧ SolvesYangMills (specialUnitaryAlgebra 2) c 0 (single 2 (pauliBasis 1))
      ∧ ¬ SolvesYangMills (specialUnitaryAlgebra 2) c 0
        (single 1 (pauliBasis 0) + single 2 (pauliBasis 1)) := by
  refine ⟨solvesYangMills_single (pauliBasis_mem 0) 1,
    solvesYangMills_single (pauliBasis_mem 1) 2, fun h => ?_⟩
  set a : Fin 4 → CMatrix 2 := (Pi.single 1 (pauliBasis 0) : Fin 4 → CMatrix 2)
    + (Pi.single 2 (pauliBasis 1) : Fin 4 → CMatrix 2) with ha
  have e : single 1 (pauliBasis 0) + single 2 (pauliBasis 1) = fun _ => a := rfl
  have h1 := h.equation 0 1
  rw [e, covDiv_const, Pi.zero_apply, Pi.zero_apply] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero hc)
  have h3 := congrFun (congrFun h2 0) 1
  have a0 : a 0 = 0 := by simp [ha]
  have a1 : a 1 = pauliBasis 0 := by simp [ha]
  have a2 : a 2 = pauliBasis 1 := by
    have : (2 : Fin 4) ≠ 1 := by decide
    simp [ha, this]
  have a3 : a 3 = 0 := by
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    simp [ha, h31, h32]
  have s1 : metricSign 1 = -1 := rfl
  have s2 : metricSign 2 = -1 := rfl
  simp only [Fin.sum_univ_four, a0, a1, a2, a3, s1, s2, Ring.lie_def, Matrix.zero_mul,
    Matrix.mul_zero, sub_self, smul_zero, zero_add, add_zero] at h3
  simp [pauliBasis] at h3
  have := congrArg Complex.im h3
  norm_num at this

end PhysicsMath.GaugeTheory.YangMills
