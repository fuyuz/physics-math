module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhysicsMath.Electromagnetism.GaugeSymmetry.Postulates

/-!
# Gauge transformations and the field strength

A gauge transformation `A_μ → A_μ + ∂_μ χ` changes the values at a point `x` by `∂_μ χ (x)` and
`∂_μ ∂_ν χ (x)`. This file shows that these are exactly the pairs of a vector and a symmetric
matrix, which justifies the pointwise form of `GaugeInvariance`, and that gauge symmetry means that
the density depends only on the field strength.

## Main results
- `partialDeriv_gaugeTransform`: `A_μ → A_μ + ∂_μ χ` adds the Hessian of `χ` to `∂_μ A_ν`
- `isSymm_hessian`: the Hessian of a smooth function is symmetric
- `exists_contDiff_gradient_hessian`: every gradient and symmetric Hessian occur
- `gaugeInvariance_iff`: gauge symmetry ↔ the density depends only on `F = d - dᵀ`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §18
-/

@[expose] public section

open scoped Matrix ContDiff

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

/-- The partial derivative `∂_μ f` at `x`. -/
noncomputable def partialDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The Hessian `∂_μ ∂_ν χ` of a smooth function is symmetric. -/
theorem isSymm_hessian {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Fin 4 → ℝ) :
    (Matrix.of fun μ ν => partialDeriv μ (partialDeriv ν χ) x).IsSymm := by
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h : ∀ μ ν : Fin 4, partialDeriv μ (partialDeriv ν χ) x
      = fderiv ℝ (fderiv ℝ χ) x (Pi.single μ 1) (Pi.single ν 1) := by
    intro μ ν
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hs : IsSymmSndFDerivAt ℝ χ x := hχ.contDiffAt.isSymmSndFDerivAt (by simp)
  refine Matrix.IsSymm.ext fun μ ν => ?_
  simp only [Matrix.of_apply, h]
  exact hs _ _

/-- Every vector `g` and every symmetric matrix `s` are the gradient and the Hessian at `x` of a
smooth function, namely of `g_μ (y - x)^μ + s_μν (y - x)^μ (y - x)^ν / 2`. -/
theorem exists_contDiff_gradient_hessian (x g : Fin 4 → ℝ) {s : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : s.IsSymm) :
    ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ μ, partialDeriv μ χ x = g μ) ∧
      ∀ μ ν, partialDeriv μ (partialDeriv ν χ) x = s μ ν := by
  let P : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun μ => ContinuousLinearMap.proj μ
  have hP : ∀ (μ : Fin 4) (y : Fin 4 → ℝ),
      HasFDerivAt (fun y : Fin 4 → ℝ => y μ - x μ) (P μ) y :=
    fun μ y => (P μ).hasFDerivAt.sub_const (x μ)
  let χ : (Fin 4 → ℝ) → ℝ := fun y =>
    (∑ μ, g μ * (y μ - x μ)) + (1 / 2) * ∑ μ, ∑ ν, s μ ν * ((y μ - x μ) * (y ν - x ν))
  have hsymm : ∀ μ ν, s ν μ = s μ ν := fun μ ν => hs.apply μ ν
  have hfirst : ∀ (ν : Fin 4) (y : Fin 4 → ℝ),
      partialDeriv ν χ y = g ν + ∑ ρ, s ν ρ * (y ρ - x ρ) := by
    intro ν y
    have h : HasFDerivAt χ ((∑ μ, g μ • P μ) + (1 / 2 : ℝ) • ∑ μ, ∑ ρ,
        s μ ρ • ((y μ - x μ) • P ρ + (y ρ - x ρ) • P μ)) y := by
      refine (HasFDerivAt.fun_sum fun μ _ => (hP μ y).const_mul (g μ)).add
        (HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun μ _ =>
          HasFDerivAt.fun_sum fun ρ _ => ((hP μ y).mul (hP ρ y)).const_mul (s μ ρ)) (1 / 2))
    unfold partialDeriv
    rw [h.fderiv]
    fin_cases ν <;>
    · simp [P, Fin.sum_univ_four, hsymm 0 1, hsymm 0 2, hsymm 0 3, hsymm 1 2, hsymm 1 3,
        hsymm 2 3]
      ring
  refine ⟨χ, ?_, fun μ => ?_, fun μ ν => ?_⟩
  · have hc : ∀ μ : Fin 4, ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y μ - x μ) :=
      fun μ => (P μ).contDiff.sub contDiff_const
    exact (ContDiff.sum fun μ _ => contDiff_const.mul (hc μ)).add
      (contDiff_const.mul (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
        contDiff_const.mul ((hc μ).mul (hc ν))))
  · simp [hfirst]
  · have h : HasFDerivAt (partialDeriv ν χ) (∑ ρ, s ν ρ • P ρ) x := by
      rw [show partialDeriv ν χ = fun y => g ν + ∑ ρ, s ν ρ * (y ρ - x ρ) from
        funext (hfirst ν)]
      exact (HasFDerivAt.fun_sum fun ρ _ => (hP ρ x).const_mul (s ν ρ)).const_add (g ν)
    rw [partialDeriv, h.fderiv, ← hsymm μ ν]
    fin_cases μ <;> simp [P, Fin.sum_univ_four]

/-- The gauge transformation `A_ν → A_ν + ∂_ν χ` of a differentiable potential field adds the
Hessian of `χ` to the derivatives `∂_μ A_ν` at each point. (It adds the gradient of `χ` to the value
of `A_ν`.) -/
theorem partialDeriv_gaugeTransform {A : (Fin 4 → ℝ) → Fin 4 → ℝ} {χ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (ν : Fin 4) (hA : DifferentiableAt ℝ (fun y => A y ν) x)
    (hχ : ContDiff ℝ 2 χ) (μ : Fin 4) :
    partialDeriv μ (fun y => A y ν + partialDeriv ν χ y) x
      = partialDeriv μ (fun y => A y ν) x + partialDeriv μ (partialDeriv ν χ) x := by
  have hd : DifferentiableAt ℝ (partialDeriv ν χ) x :=
    (((hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).clm_apply
      (differentiableAt_const _)
  unfold partialDeriv at hd ⊢
  rw [fderiv_fun_add hA hd, add_apply]

/-- Adding a symmetric matrix to `∂_μ A_ν` does not change the field strength. -/
theorem fieldStrength_add_of_isSymm (d : Matrix (Fin 4) (Fin 4) ℝ)
    {s : Matrix (Fin 4) (Fin 4) ℝ} (hs : s.IsSymm) : fieldStrength (d + s) = fieldStrength d := by
  simp only [fieldStrength, Matrix.transpose_add, hs.eq]
  abel

/-- A gauge invariant density takes the same value at `(a, d)` as at zero potential with the
derivatives `F / 2`, which have the same field strength. -/
theorem GaugeInvariance.apply_eq {ℒ : LagrangianDensity} (h : GaugeInvariance ℒ) (a : Fin 4 → ℝ)
    (d : Matrix (Fin 4) (Fin 4) ℝ) : ℒ a d = ℒ 0 ((1 / 2 : ℝ) • fieldStrength d) := by
  have hs : ((1 / 2 : ℝ) • (d + dᵀ)).IsSymm := (Matrix.isSymm_add_transpose_self d).smul _
  have hd : (1 / 2 : ℝ) • fieldStrength d + (1 / 2 : ℝ) • (d + dᵀ) = d := by
    unfold fieldStrength
    module
  have key := h 0 a ((1 / 2 : ℝ) • fieldStrength d) _ hs
  rwa [zero_add, hd] at key

/-- **Gauge symmetry holds if and only if the density depends only on the field strength.** -/
theorem gaugeInvariance_iff (ℒ : LagrangianDensity) :
    GaugeInvariance ℒ ↔
      ∃ f : Matrix (Fin 4) (Fin 4) ℝ → ℝ, ∀ a d, ℒ a d = f (fieldStrength d) := by
  constructor
  · exact fun h => ⟨fun F => ℒ 0 ((1 / 2 : ℝ) • F), h.apply_eq⟩
  · rintro ⟨f, hf⟩ a g d s hs
    rw [hf, hf, fieldStrength_add_of_isSymm d hs]

end PhysicsMath.Electromagnetism.GaugeSymmetry
