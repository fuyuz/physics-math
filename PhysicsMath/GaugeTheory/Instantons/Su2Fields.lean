module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.GaugeTheory.YangMills.Classification
public import PhysicsMath.GaugeTheory.YangMills.FieldStrength
public import PhysicsMath.GaugeTheory.YangMills.TraceForm

/-!
# Gauge fields of SU(2) in components

With the basis `t_a = -i σ_a/2`, `[t_a, t_b] = ε_abc t_c`, a potential is
`A_μ = ∑_a α_aμ t_a` with real fields `α`, and its field strength is
`F_μν = ∑_a (∂_μ α_aν - ∂_ν α_aμ + ε_abc α_bμ α_cν) t_a`. No physical assumption is used.

## Main definitions
- `su2Generator a`, `su2Combination u = ∑ u_a t_a`
- `su2Potential α`, `su2Strength α`

## Main results
- `lie_su2Combination`, `traceForm_su2Combination`: `⟨∑ u t, ∑ v t⟩ = -½ u · v`
- `fieldStrength_su2Potential`, `covAdj_su2Potential`
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Instantons

/-- The generator `t_a = -i σ_a/2` of `su(2)`. -/
noncomputable def su2Generator (a : Fin 3) : CMatrix 2 := (-(1 / 2) : ℝ) • pauliBasis a

/-- The element `∑ u_a t_a` of `su(2)` with the components `u`, as a linear map. -/
noncomputable def su2Combination : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix 2 :=
  Fintype.linearCombination ℝ su2Generator

theorem su2Combination_apply (u : Fin 3 → ℝ) : su2Combination u = ∑ a, u a • su2Generator a :=
  Fintype.linearCombination_apply ℝ _ _

theorem su2Combination_mem (u : Fin 3 → ℝ) :
    su2Combination u ∈ (specialUnitaryAlgebra 2).carrier := by
  rw [su2Combination_apply]
  exact sum_mem fun a _ => (specialUnitaryAlgebra 2).carrier.smul_mem _
    ((specialUnitaryAlgebra 2).carrier.smul_mem _ (pauliBasis_mem a))

private theorem su2Combination_eq (u : Fin 3 → ℝ) :
    su2Combination u = !![-(u 2 / 2 : ℝ) * Complex.I, -(u 1 / 2 : ℝ) - (u 0 / 2 : ℝ) * Complex.I;
      (u 1 / 2 : ℝ) - (u 0 / 2 : ℝ) * Complex.I, (u 2 / 2 : ℝ) * Complex.I] := by
  rw [su2Combination_apply, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Generator, pauliBasis] <;> ring

/-- `[∑ u_a t_a, ∑ v_b t_b] = ∑ (u × v)_c t_c`. -/
theorem lie_su2Combination (u v : Fin 3 → ℝ) :
    ⁅su2Combination u, su2Combination v⁆ = su2Combination (crossProduct u v) := by
  simp only [Ring.lie_def, su2Combination_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cross_apply] <;> ring

/-- `⟨∑ u_a t_a, ∑ v_b t_b⟩ = -½ ∑ u_a v_a`. -/
theorem traceForm_su2Combination (u v : Fin 3 → ℝ) :
    traceForm 2 (su2Combination u) (su2Combination v) = -(1 / 2) * ∑ a, u a * v a := by
  rw [traceForm_apply]
  simp only [su2Combination_eq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three]
  simp
  ring

/-- The potential `A_μ = ∑_a α_aμ t_a`. -/
noncomputable def su2Potential (α : FourVector → Fin 3 → Fin 4 → ℝ) : Potential 2 :=
  fun x μ => su2Combination fun a => α x a μ

/-- The components `∂_μ α_aν - ∂_ν α_aμ + ε_abc α_bμ α_cν` of the field strength. -/
noncomputable def su2Strength (α : FourVector → Fin 3 → Fin 4 → ℝ) (x : FourVector)
    (μ ν : Fin 4) (a : Fin 3) : ℝ :=
  partialDeriv μ (fun y => α y a ν) x - partialDeriv ν (fun y => α y a μ) x
    + crossProduct (fun b => α x b μ) (fun c => α x c ν) a

variable {α : FourVector → Fin 3 → Fin 4 → ℝ} {x : FourVector} {m : ℕ∞ω}

theorem takesValues_su2Potential (α : FourVector → Fin 3 → Fin 4 → ℝ) :
    TakesValues (specialUnitaryAlgebra 2) (su2Potential α) :=
  fun _ _ => su2Combination_mem _

theorem contDiffAt_su2Potential (h : ∀ a μ, ContDiffAt ℝ m (fun y => α y a μ) x) :
    ContDiffAt ℝ m (su2Potential α) x := by
  refine contDiffAt_pi.2 fun μ => ?_
  simp only [su2Potential, su2Combination_apply]
  exact ContDiffAt.sum fun a _ => (h a μ).smul contDiffAt_const

theorem contDiff_su2Potential (h : ∀ a μ, ContDiff ℝ m fun y => α y a μ) :
    ContDiff ℝ m (su2Potential α) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_su2Potential fun a μ => (h a μ).contDiffAt

/-- Partial derivatives act on the components. -/
theorem partialDeriv_su2Combination {u : FourVector → Fin 3 → ℝ}
    (h : ∀ a, DifferentiableAt ℝ (fun y => u y a) x) (μ : Fin 4) :
    partialDeriv μ (fun y => su2Combination (u y)) x
      = su2Combination fun a => partialDeriv μ (fun y => u y a) x := by
  have hu : DifferentiableAt ℝ u x := differentiableAt_pi.2 h
  have h1 := partialDeriv_clm_comp (LinearMap.toContinuousLinearMap su2Combination) hu μ
  have h2 : partialDeriv μ u x = fun a => partialDeriv μ (fun y => u y a) x :=
    funext fun a => (partialDeriv_clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) hu μ).symm
  rw [h2] at h1
  exact h1

/-- **The field strength in components**. -/
theorem fieldStrength_su2Potential (h : ∀ a μ, DifferentiableAt ℝ (fun y => α y a μ) x)
    (μ ν : Fin 4) :
    fieldStrength (su2Potential α) x μ ν = su2Combination (su2Strength α x μ ν) := by
  unfold fieldStrength su2Potential
  rw [partialDeriv_su2Combination (fun a => h a ν), partialDeriv_su2Combination (fun a => h a μ),
    lie_su2Combination, ← map_sub, ← map_add]
  rfl

/-- The covariant derivative of an adjoint field in components: `∂_μ φ_a + ε_abc α_bμ φ_c`. -/
theorem covAdj_su2Potential {φ : FourVector → Fin 3 → ℝ}
    (h : ∀ a, DifferentiableAt ℝ (fun y => φ y a) x) (μ : Fin 4) :
    covAdj (su2Potential α) (fun y => su2Combination (φ y)) x μ
      = su2Combination fun a => partialDeriv μ (fun y => φ y a) x
        + crossProduct (fun b => α x b μ) (φ x) a := by
  unfold covAdj su2Potential
  rw [partialDeriv_su2Combination h, lie_su2Combination, ← map_add]
  rfl

/-- `-∑ ⟨F_μν, F_μν⟩ = ½ ∑ (F_aμν)²`. -/
theorem sum_traceForm_su2Combination (F : Fin 4 → Fin 4 → Fin 3 → ℝ) :
    -∑ μ, ∑ ν, traceForm 2 (su2Combination (F μ ν)) (su2Combination (F μ ν))
      = 1 / 2 * ∑ μ, ∑ ν, ∑ a, F μ ν a ^ 2 := by
  simp only [traceForm_su2Combination, ← Finset.mul_sum, ← sq]
  ring

end PhysicsMath.GaugeTheory.Instantons
