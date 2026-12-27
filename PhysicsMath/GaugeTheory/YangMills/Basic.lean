module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.MatrixCalculus
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Gauge fields with a matrix group on Minkowski space

Definitions and their elementary properties; nothing is assumed about nature here.

A matter field `ψ` assigns to every event a vector in `ℂⁿ`. A gauge transformation multiplies it at
every event `x` by a matrix `U(x)` of the gauge group `G`, a subgroup of the unitary group. The
gauge potential `A_μ` takes values in a real space `𝔤` of anti-Hermitian matrices that is closed
under commutators (`GaugeAlgebra`). Both `G` and `𝔤` are inputs that describe the system. The
compatibility between them that the theorems need is `IsCompatible G 𝔤`.

## Conventions
- The signature is `(+, -, -, -)`, as in `SpaceTime/Minkowski/Basic.lean`; `x⁰ = t` (`c = 1`).
- `A_μ` are covariant components. The coupling constant is absorbed into `A`, so the covariant
  derivative is `D_μ ψ = ∂_μ ψ + A_μ ψ`.
- A physicist's Hermitian potential `𝒜_μ` with coupling `g` is related to it by
  `A_μ = i g 𝒜_μ` (or with the opposite sign).
- The field strength is `F_μν = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`.
- The norm that Lean puts on the matrices (the maximal row sum) only serves to define limits and
  derivatives and has no physical meaning.

## What is not covered
Principal bundles and topologically nontrivial fields (potentials and gauge transformations are
functions on all of Minkowski space), curved spacetime, spinor matter, and the quantum theory.

## Main definitions
- `GaugeAlgebra`, `IsCompatible`, `mat`
- `gaugeTransform`, `covDeriv`, `covAdj`, `fieldStrength`, `fieldStrengthUp`, `covDiv`

## References
- C. N. Yang, R. L. Mills, *Conservation of isotopic spin and isotopic gauge invariance*,
  Phys. Rev. 96 (1954) 191
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

/-- Complex `n × n` matrices. -/
abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The values that a gauge potential may take: a real space of anti-Hermitian matrices that is
closed under commutators, such as `u(n)` or `su(n)`. -/
structure GaugeAlgebra (n : ℕ) where
  /-- The real subspace of matrices. -/
  carrier : Submodule ℝ (CMatrix n)
  /-- Its elements are anti-Hermitian. -/
  star_eq_neg : ∀ X ∈ carrier, star X = -X
  /-- It is closed under commutators. -/
  lie_mem : ∀ X ∈ carrier, ∀ Y ∈ carrier, ⁅X, Y⁆ ∈ carrier

/-- A matter field: a vector in `ℂⁿ` at every event. -/
abbrev MatterField (n : ℕ) := FourVector → (Fin n → ℂ)

/-- A gauge potential: the covariant components `A_μ`, matrices, at every event. -/
abbrev Potential (n : ℕ) := FourVector → (Fin 4 → CMatrix n)

/-- A current: the contravariant components `J^μ`, matrices, at every event. -/
abbrev Current (n : ℕ) := FourVector → (Fin 4 → CMatrix n)

/-- All components of `A` lie in `𝔤` at every event. -/
def TakesValues {n : ℕ} (𝔤 : GaugeAlgebra n) (A : Potential n) : Prop := ∀ x μ, A x μ ∈ 𝔤.carrier

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {m : ℕ∞ω}

/-- The matrix `U(x)` of a gauge transformation `U : FourVector → G`. -/
def mat (U : FourVector → G) (x : FourVector) : CMatrix n := ((U x : unitaryGroup (Fin n) ℂ) :)

/-- The compatibility of the gauge group `G` with the values `𝔤` of the potential. -/
structure IsCompatible (G : Subgroup (unitaryGroup (Fin n) ℂ)) (𝔤 : GaugeAlgebra n) : Prop where
  /-- `𝔤` is closed under conjugation by elements of `G`. -/
  conj_mem : ∀ g ∈ G, ∀ X ∈ 𝔤.carrier,
    (g : CMatrix n) * X * star (g : CMatrix n) ∈ 𝔤.carrier
  /-- `(∂_μ U) U⁻¹` lies in `𝔤` for every differentiable gauge transformation `U`. -/
  deriv_mem : ∀ U : FourVector → G, Differentiable ℝ (mat U) → ∀ x μ,
    partialDeriv μ (mat U) x * star (mat U x) ∈ 𝔤.carrier

@[simp]
theorem mat_one (x : FourVector) : mat (1 : FourVector → G) x = 1 := rfl

theorem mat_mul (U V : FourVector → G) (x : FourVector) : mat (U * V) x = mat U x * mat V x := rfl

theorem mat_inv (U : FourVector → G) (x : FourVector) : mat U⁻¹ x = star (mat U x) := rfl

/-- `U U† = 1`. -/
@[simp]
theorem mat_mul_star (U : FourVector → G) (x : FourVector) : mat U x * star (mat U x) = 1 :=
  mem_unitaryGroup_iff.1 (U x).1.2

/-- `U† U = 1`. -/
@[simp]
theorem star_mul_mat (U : FourVector → G) (x : FourVector) : star (mat U x) * mat U x = 1 :=
  mem_unitaryGroup_iff'.1 (U x).1.2

@[simp]
theorem mat_mul_star_assoc (U : FourVector → G) (x : FourVector) (X : CMatrix n) :
    mat U x * (star (mat U x) * X) = X := by
  rw [← Matrix.mul_assoc, mat_mul_star, Matrix.one_mul]

@[simp]
theorem star_mul_mat_assoc (U : FourVector → G) (x : FourVector) (X : CMatrix n) :
    star (mat U x) * (mat U x * X) = X := by
  rw [← Matrix.mul_assoc, star_mul_mat, Matrix.one_mul]

/-- The gauge transformation `A_μ ↦ U A_μ U⁻¹ - (∂_μ U) U⁻¹` of a potential. -/
noncomputable def gaugeTransform (U : FourVector → G) (A : Potential n) : Potential n :=
  fun x μ => mat U x * A x μ * star (mat U x) - partialDeriv μ (mat U) x * star (mat U x)

/-- The transformation `X ↦ U X U⁻¹` of a field in the adjoint representation. -/
def adjointTransform (U : FourVector → G) (X : FourVector → CMatrix n) : FourVector → CMatrix n :=
  fun x => mat U x * X x * star (mat U x)

/-- The covariant derivative `D_μ ψ = ∂_μ ψ + A_μ ψ` of a matter field. -/
noncomputable def covDeriv (A : Potential n) (ψ : MatterField n) (x : FourVector) (μ : Fin 4) :
    Fin n → ℂ :=
  partialDeriv μ ψ x + A x μ *ᵥ ψ x

/-- The covariant derivative `D_μ X = ∂_μ X + [A_μ, X]` of a field in the adjoint
representation. -/
noncomputable def covAdj (A : Potential n) (X : FourVector → CMatrix n) (x : FourVector)
    (μ : Fin 4) : CMatrix n :=
  partialDeriv μ X x + ⁅A x μ, X x⁆

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
noncomputable def fieldStrength (A : Potential n) (x : FourVector) (μ ν : Fin 4) : CMatrix n :=
  partialDeriv μ (fun y => A y ν) x - partialDeriv ν (fun y => A y μ) x + ⁅A x μ, A x ν⁆

/-- The field strength with raised indices, `F^μν = η^μμ η^νν F_μν`. -/
noncomputable def fieldStrengthUp (A : Potential n) (x : FourVector) (μ ν : Fin 4) : CMatrix n :=
  (metricSign μ * metricSign ν) • fieldStrength A x μ ν

/-- The covariant divergence `D_μ F^μν` of the field strength. -/
noncomputable def covDiv (A : Potential n) (x : FourVector) (ν : Fin 4) : CMatrix n :=
  ∑ μ, covAdj A (fun y => fieldStrengthUp A y μ ν) x μ

/-! ### Calculus of matrix-valued fields -/

variable {x : FourVector} {μ : Fin 4} {X Y : FourVector → CMatrix n}

theorem contDiff_star (hX : ContDiff ℝ m X) : ContDiff ℝ m fun y => star (X y) :=
  contDiff_linearMap (starLinearEquiv ℝ (A := CMatrix n)).toLinearMap hX

theorem partialDeriv_star (hX : DifferentiableAt ℝ X x) :
    partialDeriv μ (fun y => star (X y)) x = star (partialDeriv μ X x) :=
  partialDeriv_linearMap (starLinearEquiv ℝ (A := CMatrix n)).toLinearMap hX

theorem differentiableAt_star (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (fun y => star (X y)) x :=
  differentiableAt_linearMap (starLinearEquiv ℝ (A := CMatrix n)).toLinearMap hX

theorem partialDeriv_matrix_mul (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    partialDeriv μ (fun y => X y * Y y) x
      = partialDeriv μ X x * Y x + X x * partialDeriv μ Y x :=
  partialDeriv_bilinearMap (LinearMap.mul ℝ (CMatrix n)) hX hY

theorem contDiff_lie (hX : ContDiff ℝ m X) (hY : ContDiff ℝ m Y) :
    ContDiff ℝ m fun y => ⁅X y, Y y⁆ := by
  simp only [Ring.lie_def]
  exact (hX.mul hY).sub (hY.mul hX)

theorem partialDeriv_lie (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    partialDeriv μ (fun y => ⁅X y, Y y⁆) x
      = ⁅partialDeriv μ X x, Y x⁆ + ⁅X x, partialDeriv μ Y x⁆ := by
  simp only [Ring.lie_def]
  rw [partialDeriv_sub (hX.fun_mul hY) (hY.fun_mul hX), partialDeriv_matrix_mul hX hY,
    partialDeriv_matrix_mul hY hX]
  abel

/-- The product of a matrix and a vector, as a real bilinear map. -/
noncomputable def mulVecBilinear (n : ℕ) : CMatrix n →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
  LinearMap.mk₂ ℝ (fun X v => X *ᵥ v) (fun _ _ _ => Matrix.add_mulVec _ _ _)
    (fun _ _ _ => Matrix.smul_mulVec _ _ _) (fun _ _ _ => Matrix.mulVec_add _ _ _)
    (fun _ _ _ => Matrix.mulVec_smul _ _ _)

theorem partialDeriv_mulVec {ψ : MatterField n} (hX : DifferentiableAt ℝ X x)
    (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv μ (fun y => X y *ᵥ ψ y) x
      = partialDeriv μ X x *ᵥ ψ x + X x *ᵥ partialDeriv μ ψ x :=
  partialDeriv_bilinearMap (mulVecBilinear n) hX hψ

theorem contDiff_mulVec {ψ : MatterField n} (hX : ContDiff ℝ m X) (hψ : ContDiff ℝ m ψ) :
    ContDiff ℝ m fun y => X y *ᵥ ψ y :=
  contDiff_bilinearMap (mulVecBilinear n) hX hψ

theorem differentiableAt_mulVec {ψ : MatterField n} (hX : DifferentiableAt ℝ X x)
    (hψ : DifferentiableAt ℝ ψ x) : DifferentiableAt ℝ (fun y => X y *ᵥ ψ y) x :=
  differentiableAt_bilinearMap (mulVecBilinear n) hX hψ

/-! ### Regularity -/

variable {A : Potential n}

theorem contDiff_component (hA : ContDiff ℝ m A) (μ : Fin 4) : ContDiff ℝ m fun y => A y μ :=
  contDiff_pi.1 hA μ

theorem differentiable_component (hA : Differentiable ℝ A) (μ : Fin 4) :
    Differentiable ℝ fun y => A y μ :=
  differentiable_pi.1 hA μ

/-- The field strength of a `Cᵐ⁺¹` potential is `Cᵐ`. -/
theorem contDiff_fieldStrength (hA : ContDiff ℝ (m + 1) A) (μ ν : Fin 4) :
    ContDiff ℝ m fun x => fieldStrength A x μ ν :=
  ((contDiff_partialDeriv (contDiff_component hA ν)).sub
    (contDiff_partialDeriv (contDiff_component hA μ))).add
    (contDiff_lie (contDiff_component (hA.of_le le_self_add) μ)
      (contDiff_component (hA.of_le le_self_add) ν))

theorem contDiff_fieldStrengthUp (hA : ContDiff ℝ (m + 1) A) (μ ν : Fin 4) :
    ContDiff ℝ m fun x => fieldStrengthUp A x μ ν :=
  (contDiff_fieldStrength hA μ ν).const_smul _

/-- `F_μν = -F_νμ`. -/
theorem fieldStrength_antisymm (A : Potential n) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength A x μ ν = -fieldStrength A x ν μ := by
  simp only [fieldStrength, Ring.lie_def]
  abel

/-- `F_μμ = 0`. -/
@[simp]
theorem fieldStrength_self (A : Potential n) (x : FourVector) (μ : Fin 4) :
    fieldStrength A x μ μ = 0 := by
  simp [fieldStrength, Ring.lie_def]

/-- `F^μν = -F^νμ`. -/
theorem fieldStrengthUp_antisymm (A : Potential n) (x : FourVector) (μ ν : Fin 4) :
    fieldStrengthUp A x μ ν = -fieldStrengthUp A x ν μ := by
  rw [fieldStrengthUp, fieldStrengthUp, fieldStrength_antisymm, mul_comm, smul_neg]

/-! ### Values in `𝔤` -/

variable {𝔤 : GaugeAlgebra n}

/-- The field strength of a `𝔤`-valued potential takes values in `𝔤`. -/
theorem fieldStrength_mem (hA : Differentiable ℝ A) (h : TakesValues 𝔤 A) (x : FourVector)
    (μ ν : Fin 4) : fieldStrength A x μ ν ∈ 𝔤.carrier :=
  add_mem (sub_mem
    (partialDeriv_mem (fun y => h y ν) (differentiable_component hA ν x))
    (partialDeriv_mem (fun y => h y μ) (differentiable_component hA μ x)))
    (𝔤.lie_mem _ (h x μ) _ (h x ν))

theorem fieldStrengthUp_mem (hA : Differentiable ℝ A) (h : TakesValues 𝔤 A) (x : FourVector)
    (μ ν : Fin 4) : fieldStrengthUp A x μ ν ∈ 𝔤.carrier :=
  𝔤.carrier.smul_mem _ (fieldStrength_mem hA h x μ ν)

theorem covAdj_mem (hX : DifferentiableAt ℝ X x) (hXm : ∀ y, X y ∈ 𝔤.carrier)
    (h : TakesValues 𝔤 A) (μ : Fin 4) : covAdj A X x μ ∈ 𝔤.carrier :=
  add_mem (partialDeriv_mem hXm hX) (𝔤.lie_mem _ (h x μ) _ (hXm x))

/-- `D_μ F^μν` takes values in `𝔤`. -/
theorem covDiv_mem (hA : ContDiff ℝ 2 A) (h : TakesValues 𝔤 A) (x : FourVector) (ν : Fin 4) :
    covDiv A x ν ∈ 𝔤.carrier :=
  sum_mem fun μ _ => covAdj_mem
    ((contDiff_fieldStrengthUp (m := 1) hA μ ν).differentiable one_ne_zero x)
    (fun y => fieldStrengthUp_mem (hA.differentiable two_ne_zero) h y μ ν) h μ

end PhysicsMath.GaugeTheory.YangMills
