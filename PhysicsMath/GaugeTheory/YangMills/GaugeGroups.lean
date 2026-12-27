module

public import PhysicsMath.GaugeTheory.YangMills.Basic

/-!
# The gauge groups `U(n)` and `SU(n)`

The unitary and the special unitary group with their Lie algebras `u(n)` (anti-Hermitian matrices)
and `su(n)` (anti-Hermitian matrices of trace zero) are compatible in the sense of `IsCompatible`.
Pure mathematics; nothing is assumed about nature.

## Main results
- `isCompatible_unitary`: `U(n)` and `u(n)`
- `isCompatible_specialUnitary`: `SU(n)` and `su(n)`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.4
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ}

theorem star_lie_of_star_eq_neg {X Y : CMatrix n} (hX : star X = -X) (hY : star Y = -Y) :
    star ⁅X, Y⁆ = -⁅X, Y⁆ := by
  simp only [Ring.lie_def, star_sub, star_mul, hX, hY, neg_mul_neg, neg_sub]

/-- `u(n)`: the anti-Hermitian matrices. -/
noncomputable def unitaryAlgebra (n : ℕ) : GaugeAlgebra n where
  carrier :=
    { carrier := {X | star X = -X}
      add_mem' := fun {X Y} (hX : star X = -X) (hY : star Y = -Y) => by
        change star (X + Y) = -(X + Y)
        rw [star_add, hX, hY, neg_add]
      zero_mem' := by simp
      smul_mem' := fun c X (hX : star X = -X) => by
        change star (c • X) = -(c • X)
        rw [star_smul, hX, star_trivial, smul_neg] }
  star_eq_neg _ h := h
  lie_mem _ hX _ hY := star_lie_of_star_eq_neg hX hY

theorem mem_unitaryAlgebra {X : CMatrix n} : X ∈ (unitaryAlgebra n).carrier ↔ star X = -X :=
  Iff.rfl

/-- `su(n)`: the anti-Hermitian matrices of trace zero. -/
noncomputable def specialUnitaryAlgebra (n : ℕ) : GaugeAlgebra n where
  carrier := (unitaryAlgebra n).carrier ⊓ LinearMap.ker (traceLinearMap (Fin n) ℝ ℂ)
  star_eq_neg _ h := h.1
  lie_mem X hX Y hY := ⟨(unitaryAlgebra n).lie_mem X hX.1 Y hY.1, by
    change trace ⁅X, Y⁆ = 0
    rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]⟩

theorem mem_specialUnitaryAlgebra {X : CMatrix n} :
    X ∈ (specialUnitaryAlgebra n).carrier ↔ star X = -X ∧ trace X = 0 :=
  Iff.rfl

/-- `SU(n)`, as a subgroup of the unitary group: the unitary matrices of determinant one. -/
def specialUnitary (n : ℕ) : Subgroup (unitaryGroup (Fin n) ℂ) where
  carrier := {g | (g : CMatrix n).det = 1}
  mul_mem' {g h} (hg : det (g : CMatrix n) = 1) (hh : det (h : CMatrix n) = 1) := by
    change det ((g : CMatrix n) * (h : CMatrix n)) = 1
    rw [det_mul, hg, hh, one_mul]
  one_mem' := det_one
  inv_mem' {g} (hg : det (g : CMatrix n) = 1) := by
    change det (star (g : CMatrix n)) = 1
    rw [star_eq_conjTranspose, det_conjTranspose, hg, star_one]

theorem mem_specialUnitary {g : unitaryGroup (Fin n) ℂ} :
    g ∈ specialUnitary n ↔ (g : CMatrix n).det = 1 :=
  Iff.rfl

variable {G : Subgroup (unitaryGroup (Fin n) ℂ)}

/-- `(∂U) U⁻¹` is anti-Hermitian, as the derivative of `U U† = 1` shows. -/
theorem star_partialDeriv_mat_mul_star (U : FourVector → G) {x : FourVector}
    (hU : DifferentiableAt ℝ (mat U) x) (μ : Fin 4) :
    star (partialDeriv μ (mat U) x * star (mat U x))
      = -(partialDeriv μ (mat U) x * star (mat U x)) := by
  have h : partialDeriv μ (fun y => mat U y * star (mat U y)) x = 0 := by
    simp only [mat_mul_star, partialDeriv_const]
  rw [partialDeriv_matrix_mul hU (differentiableAt_star hU), partialDeriv_star hU] at h
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right h

theorem conj_mem_unitaryAlgebra (g : CMatrix n) {X : CMatrix n} (hX : star X = -X) :
    star (g * X * star g) = -(g * X * star g) := by
  simp only [star_mul, star_star, hX, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

/-- `U(n)` with `u(n)`, or any subgroup of `U(n)` with `u(n)`, is compatible. -/
theorem isCompatible_unitary (G : Subgroup (unitaryGroup (Fin n) ℂ)) :
    IsCompatible G (unitaryAlgebra n) where
  conj_mem g _ _ hX := conj_mem_unitaryAlgebra (g : CMatrix n) hX
  deriv_mem U hU x μ := star_partialDeriv_mat_mul_star U (hU x) μ

/-- The derivative of `det U = 1`: the trace of `(∂U) U⁻¹` is zero. -/
theorem trace_partialDeriv_mat_mul_star (U : FourVector → G) (hdet : ∀ y, (mat U y).det = 1)
    {x : FourVector} (hU : DifferentiableAt ℝ (mat U) x) (μ : Fin 4) :
    trace (partialDeriv μ (mat U) x * star (mat U x)) = 0 := by
  set W : ℝ → CMatrix n := fun t => mat U (x + t • Pi.single μ 1) * star (mat U x) with hW
  have hd : HasDerivAt W (partialDeriv μ (mat U) x * star (mat U x)) 0 :=
    (hasDerivAt_partialDeriv hU).mul_const _
  have hentry : ∀ i j, HasDerivAt (fun t => W t i j)
      ((partialDeriv μ (mat U) x * star (mat U x)) i j) 0 := fun i j =>
    let L : CMatrix n →ₗ[ℝ] ℂ := entryLinearMap ℝ ℂ i j
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have h := hasDerivAt_det_of_eq_one hentry (by simp [hW])
  have h1 : (fun t => (W t).det) = fun _ => 1 := by
    funext t
    rw [hW]
    simp only [det_mul, star_eq_conjTranspose, det_conjTranspose, hdet, star_one, mul_one]
  rw [h1] at h
  exact h.unique (hasDerivAt_const _ _)

/-- `SU(n)` with `su(n)` is compatible. -/
theorem isCompatible_specialUnitary (n : ℕ) :
    IsCompatible (specialUnitary n) (specialUnitaryAlgebra n) where
  conj_mem g hg X hX := by
    refine ⟨(isCompatible_unitary (specialUnitary n)).conj_mem g hg X hX.1, ?_⟩
    change trace ((g : CMatrix n) * X * star (g : CMatrix n)) = 0
    rw [trace_mul_cycle, mem_unitaryGroup_iff'.1 g.2, Matrix.one_mul]
    exact hX.2
  deriv_mem U hU x μ := by
    refine ⟨star_partialDeriv_mat_mul_star U (hU x) μ, ?_⟩
    exact trace_partialDeriv_mat_mul_star U (fun y => (U y).2) (hU x) μ

end PhysicsMath.GaugeTheory.YangMills
