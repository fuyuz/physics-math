module

public import PhysicsMath.GaugeTheory.YangMills.Covariance

/-!
# The field strength

The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` measures how much covariant derivatives
fail to commute. It transforms homogeneously, `F → U F U⁻¹`, unlike the potential, and satisfies the
Bianchi identity. No physical assumption is used.

## Main results
- `covDeriv_comm`: `D_μ D_ν ψ - D_ν D_μ ψ = F_μν ψ`
- `fieldStrength_gaugeTransform`: `F_μν(A^U) = U F_μν(A) U⁻¹`
- `covAdj_gaugeTransform`: the covariant derivative of adjoint fields is covariant
- `bianchi`: `D_λ F_μν + D_μ F_νλ + D_ν F_λμ = 0`
- `covAdj_comm`: `D_μ D_ν X - D_ν D_μ X = [F_μν, X]`

That `F` takes values in `𝔤` is `fieldStrength_mem` in `Basic.lean`.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.1–15.2
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {U : FourVector → G} {A : Potential n}

theorem contDiff_covDeriv {ψ : MatterField n} {m : ℕ∞ω} (hA : ContDiff ℝ m A)
    (hψ : ContDiff ℝ (m + 1) ψ) (μ : Fin 4) : ContDiff ℝ m fun x => covDeriv A ψ x μ :=
  (contDiff_partialDeriv hψ).add
    (contDiff_mulVec (contDiff_component hA μ) (hψ.of_le le_self_add))

/-- **The field strength is the commutator of covariant derivatives**:
`D_μ D_ν ψ - D_ν D_μ ψ = F_μν ψ`. -/
theorem covDeriv_comm (hA : Differentiable ℝ A) {ψ : MatterField n} (hψ : ContDiff ℝ 2 ψ)
    (x : FourVector) (μ ν : Fin 4) :
    covDeriv A (fun y => covDeriv A ψ y ν) x μ - covDeriv A (fun y => covDeriv A ψ y μ) x ν
      = fieldStrength A x μ ν *ᵥ ψ x := by
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hd : ∀ κ, DifferentiableAt ℝ (partialDeriv κ ψ) x := fun κ =>
    (contDiff_partialDeriv (n := 1) hψ).differentiable one_ne_zero x
  have hAψ : ∀ κ, DifferentiableAt ℝ (fun y => A y κ *ᵥ ψ y) x := fun κ =>
    differentiableAt_mulVec (differentiable_component hA κ x) (hψ1 x)
  have h : ∀ α β, covDeriv A (fun y => covDeriv A ψ y β) x α
      = partialDeriv α (partialDeriv β ψ) x
        + (partialDeriv α (fun y => A y β) x *ᵥ ψ x + A x β *ᵥ partialDeriv α ψ x)
        + (A x α *ᵥ partialDeriv β ψ x + (A x α * A x β) *ᵥ ψ x) := by
    intro α β
    simp only [covDeriv]
    rw [partialDeriv_add (hd β) (hAψ β),
      partialDeriv_mulVec (differentiable_component hA β x) (hψ1 x), mulVec_add, mulVec_mulVec]
  rw [h, h, partialDeriv_comm hψ μ ν]
  simp only [fieldStrength, Ring.lie_def, add_mulVec, sub_mulVec]
  abel

/-- **The field strength transforms homogeneously**: `F_μν(A^U) = U F_μν(A) U⁻¹`. -/
theorem fieldStrength_gaugeTransform (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 1 A)
    (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (gaugeTransform U A) x μ ν
      = mat U x * fieldStrength A x μ ν * star (mat U x) := by
  have hA' : ContDiff ℝ 1 (gaugeTransform U A) := contDiff_gaugeTransform (m := 1) hU hA
  have hU1 : Differentiable ℝ (mat U) := hU.differentiable two_ne_zero
  have key : fieldStrength (gaugeTransform U A) x μ ν * mat U x
      = mat U x * fieldStrength A x μ ν := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    set v : MatterField n := fun _ => Pi.single i 1 with hv
    have hv2 : ContDiff ℝ 2 v := contDiff_const
    set ψ' : MatterField n := fun y => mat U y *ᵥ v y with hψ'
    have hψ'2 : ContDiff ℝ 2 ψ' := contDiff_mulVec hU hv2
    have hD : ∀ α β, covDeriv (gaugeTransform U A)
        (fun y => covDeriv (gaugeTransform U A) ψ' y β) x α
        = mat U x *ᵥ covDeriv A (fun y => covDeriv A v y β) x α := by
      intro α β
      have h1 : (fun y => covDeriv (gaugeTransform U A) ψ' y β)
          = fun y => mat U y *ᵥ covDeriv A v y β :=
        funext fun y => covDeriv_gaugeTransform (hU1 y) (hv2.differentiable two_ne_zero y) A β
      rw [h1]
      exact covDeriv_gaugeTransform (hU1 x)
        ((contDiff_covDeriv (m := 1) hA hv2 β).differentiable one_ne_zero x) A α
    have h2 := covDeriv_comm (hA'.differentiable one_ne_zero) hψ'2 x μ ν
    rw [hD, hD, ← mulVec_sub, covDeriv_comm (hA.differentiable one_ne_zero) hv2] at h2
    simpa only [hψ', hv, mulVec_mulVec] using h2.symm
  have := congrArg (· * star (mat U x)) key
  simpa only [Matrix.mul_assoc, mat_mul_star, Matrix.mul_one] using this

theorem fieldStrengthUp_gaugeTransform (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 1 A)
    (x : FourVector) (μ ν : Fin 4) :
    fieldStrengthUp (gaugeTransform U A) x μ ν
      = mat U x * fieldStrengthUp A x μ ν * star (mat U x) := by
  simp only [fieldStrengthUp, fieldStrength_gaugeTransform hU hA, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **The covariant derivative of adjoint fields is covariant**:
`D'_μ (U X U⁻¹) = U (D_μ X) U⁻¹`. -/
theorem covAdj_gaugeTransform {X : FourVector → CMatrix n} {x : FourVector}
    (hU : DifferentiableAt ℝ (mat U) x) (hX : DifferentiableAt ℝ X x) (A : Potential n)
    (μ : Fin 4) :
    covAdj (gaugeTransform U A) (adjointTransform U X) x μ
      = mat U x * covAdj A X x μ * star (mat U x) := by
  set W := partialDeriv μ (mat U) x * star (mat U x) with hW
  have hdU : partialDeriv μ (mat U) x = W * mat U x := by
    rw [hW, Matrix.mul_assoc, star_mul_mat, Matrix.mul_one]
  have hsW : star W = -W := by
    have h : partialDeriv μ (fun y => mat U y * star (mat U y)) x = 0 := by
      simp only [mat_mul_star, partialDeriv_const]
    rw [partialDeriv_matrix_mul hU (differentiableAt_star hU), partialDeriv_star hU] at h
    rw [hW, star_mul, star_star]
    exact eq_neg_of_add_eq_zero_right h
  have hdUs : partialDeriv μ (fun y => star (mat U y)) x = -(star (mat U x) * W) := by
    rw [partialDeriv_star hU, hdU, star_mul, hsW, Matrix.mul_neg]
  have hd : partialDeriv μ (adjointTransform U X) x
      = W * (mat U x * X x * star (mat U x)) + mat U x * partialDeriv μ X x * star (mat U x)
        - mat U x * X x * star (mat U x) * W := by
    unfold adjointTransform
    rw [partialDeriv_matrix_mul (hU.fun_mul hX) (differentiableAt_star hU),
      partialDeriv_matrix_mul hU hX, hdUs, hdU]
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg]
    abel
  simp only [covAdj, hd, gaugeTransform, ← hW, adjointTransform, Ring.lie_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, star_mul_mat_assoc]
  abel

/-- **The Bianchi identity** `D_λ F_μν + D_μ F_νλ + D_ν F_λμ = 0`. -/
theorem bianchi (hA : ContDiff ℝ 2 A) (x : FourVector) (l μ ν : Fin 4) :
    covAdj A (fun y => fieldStrength A y μ ν) x l + covAdj A (fun y => fieldStrength A y ν l) x μ
      + covAdj A (fun y => fieldStrength A y l μ) x ν = 0 := by
  have hA1 : ∀ κ, DifferentiableAt ℝ (fun y => A y κ) x := fun κ =>
    differentiable_component (hA.differentiable two_ne_zero) κ x
  have hdA : ∀ κ ρ, DifferentiableAt ℝ (partialDeriv κ fun y => A y ρ) x := fun κ ρ =>
    (contDiff_partialDeriv (n := 1) (contDiff_component hA ρ)).differentiable one_ne_zero x
  have h : ∀ α β γ, partialDeriv α (fun y => fieldStrength A y β γ) x
      = partialDeriv α (partialDeriv β fun y => A y γ) x
        - partialDeriv α (partialDeriv γ fun y => A y β) x
        + (⁅partialDeriv α (fun y => A y β) x, A x γ⁆
          + ⁅A x β, partialDeriv α (fun y => A y γ) x⁆) := by
    intro α β γ
    have hlie : DifferentiableAt ℝ (fun y => ⁅A y β, A y γ⁆) x := by
      simp only [Ring.lie_def]
      exact ((hA1 β).mul (hA1 γ)).sub ((hA1 γ).mul (hA1 β))
    unfold fieldStrength
    rw [partialDeriv_add ((hdA β γ).fun_sub (hdA γ β)) hlie, partialDeriv_sub (hdA β γ) (hdA γ β),
      partialDeriv_lie (hA1 β) (hA1 γ)]
  have hc : ∀ α β γ, partialDeriv α (partialDeriv β fun y => A y γ) x
      = partialDeriv β (partialDeriv α fun y => A y γ) x := fun α β γ =>
    partialDeriv_comm (contDiff_component hA γ) α β x
  simp only [covAdj, h]
  rw [hc μ l ν, hc ν l μ, hc ν μ l]
  simp only [fieldStrength, Ring.lie_def]
  noncomm_ring

/-- The commutator of the covariant derivatives of an adjoint field:
`D_μ D_ν X - D_ν D_μ X = [F_μν, X]`. -/
theorem covAdj_comm (hA : Differentiable ℝ A) {X : FourVector → CMatrix n} (hX : ContDiff ℝ 2 X)
    (x : FourVector) (μ ν : Fin 4) :
    covAdj A (fun y => covAdj A X y ν) x μ - covAdj A (fun y => covAdj A X y μ) x ν
      = ⁅fieldStrength A x μ ν, X x⁆ := by
  have hX1 : DifferentiableAt ℝ X x := hX.differentiable two_ne_zero x
  have hA1 : ∀ κ, DifferentiableAt ℝ (fun y => A y κ) x := fun κ =>
    differentiable_component hA κ x
  have hd : ∀ κ, DifferentiableAt ℝ (partialDeriv κ X) x := fun κ =>
    (contDiff_partialDeriv (n := 1) hX).differentiable one_ne_zero x
  have hlie : ∀ κ, DifferentiableAt ℝ (fun y => ⁅A y κ, X y⁆) x := fun κ => by
    simp only [Ring.lie_def]
    exact ((hA1 κ).mul hX1).sub (hX1.mul (hA1 κ))
  have h : ∀ α β, covAdj A (fun y => covAdj A X y β) x α
      = partialDeriv α (partialDeriv β X) x
        + (⁅partialDeriv α (fun y => A y β) x, X x⁆ + ⁅A x β, partialDeriv α X x⁆)
        + (⁅A x α, partialDeriv β X x⁆ + ⁅A x α, ⁅A x β, X x⁆⁆) := by
    intro α β
    simp only [covAdj]
    rw [partialDeriv_add (hd β) (hlie β), partialDeriv_lie (hA1 β) hX1]
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h, h, partialDeriv_comm hX μ ν]
  simp only [fieldStrength, Ring.lie_def]
  noncomm_ring

end PhysicsMath.GaugeTheory.YangMills
