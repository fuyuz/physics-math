module

public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# Solutions of the wave equation: derivatives and rescaled coordinates

A partial derivative of a `C³` solution of `∂_0² φ = c² Δφ` is again a solution, and the partial
derivatives of a function of rescaled coordinates. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_comp_mul`, `partialDeriv_partialDeriv_comp_mul`
- `wave_partialDeriv`
-/

@[expose] public section

open Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}

/-- `∂_i (g (a y)) = a_i (∂_i g)(a x)` for the componentwise product `a y`. -/
theorem partialDeriv_comp_mul (a : Fin d → ℝ) (i : Fin d) (hg : DifferentiableAt ℝ g (a * x)) :
    partialDeriv i (fun y => g (a * y)) x = a i * partialDeriv i g (a * x) := by
  set M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j => a j • ContinuousLinearMap.proj j with hM
  have e : ∀ y, a * y = M y := fun y => rfl
  have h : HasFDerivAt (fun y => g (M y)) ((fderiv ℝ g (a * x)).comp M) x :=
    hg.hasFDerivAt.comp x M.hasFDerivAt
  have h1 : M (Pi.single i 1) = a i • Pi.single i 1 := by
    rw [← e]
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  simp only [partialDeriv, e] at h ⊢
  rw [h.fderiv, ContinuousLinearMap.comp_apply, h1, map_smul, smul_eq_mul]

/-- The second partial derivative of a function of rescaled coordinates. -/
theorem partialDeriv_partialDeriv_comp_mul (a : Fin d → ℝ) (i : Fin d)
    (hg : ContDiffAt ℝ 2 g (a * x)) :
    partialDeriv i (partialDeriv i fun y => g (a * y)) x
      = a i ^ 2 * partialDeriv i (partialDeriv i g) (a * x) := by
  have hc : Continuous fun y : Fin d → ℝ => a * y := continuous_const.mul continuous_id
  have he : (partialDeriv i fun y => g (a * y))
      =ᶠ[𝓝 x] fun y => a i * partialDeriv i g (a * y) := by
    filter_upwards [hc.continuousAt.eventually (hg.eventually (by simp))] with y hy
    exact partialDeriv_comp_mul a i (hy.differentiableAt two_ne_zero)
  have hd : DifferentiableAt ℝ (partialDeriv i g) (a * x) :=
    differentiableAt_partialDeriv_of_contDiffAt hg i
  have hM : DifferentiableAt ℝ (fun y : Fin d → ℝ => a * y) x :=
    (differentiableAt_const a).mul differentiableAt_id
  rw [partialDeriv_congr_of_eventuallyEq he,
    partialDeriv_const_mul _ (show DifferentiableAt ℝ (fun y => partialDeriv i g (a * y)) x from
      hd.comp x hM), partialDeriv_comp_mul a i hd]
  ring

/-- **A partial derivative of a solution of the wave equation** is again a solution, for a `C³`
solution on an open set. -/
theorem wave_partialDeriv {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ} {s : Set (Fin (n + 1) → ℝ)} {c : ℝ}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ 3 φ s)
    (hw : ∀ x ∈ s, partialDeriv 0 (partialDeriv 0 φ) x = c ^ 2 * spatialLaplacian φ x)
    (μ : Fin (n + 1)) {x : Fin (n + 1) → ℝ} (hx : x ∈ s) :
    partialDeriv 0 (partialDeriv 0 (partialDeriv μ φ)) x
      = c ^ 2 * spatialLaplacian (partialDeriv μ φ) x := by
  have hφ2 : ∀ y ∈ s, ContDiffAt ℝ 2 φ y := fun y hy =>
    (hφ.contDiffAt (hs.mem_nhds hy)).of_le (by norm_num)
  have h1 : ∀ a : Fin (n + 1), ContDiffOn ℝ 2 (partialDeriv a φ) s := fun a =>
    (hφ.fderiv_of_isOpen hs (by norm_num)).clm_apply contDiffOn_const
  have h2 : ∀ a : Fin (n + 1),
      DifferentiableAt ℝ (partialDeriv a (partialDeriv a φ)) x := fun a =>
    differentiableAt_partialDeriv_of_contDiffAt ((h1 a).contDiffAt (hs.mem_nhds hx)) a
  have key : ∀ a : Fin (n + 1), partialDeriv a (partialDeriv a (partialDeriv μ φ)) x
      = partialDeriv μ (partialDeriv a (partialDeriv a φ)) x := by
    intro a
    have he : (partialDeriv a (partialDeriv μ φ)) =ᶠ[𝓝 x] partialDeriv μ (partialDeriv a φ) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact partialDeriv_comm_of_contDiffAt (hφ2 y hy) a μ
    rw [partialDeriv_congr_of_eventuallyEq he,
      partialDeriv_comm_of_contDiffAt ((h1 a).contDiffAt (hs.mem_nhds hx))]
  have he : (partialDeriv 0 (partialDeriv 0 φ)) =ᶠ[𝓝 x]
      fun y => c ^ 2 * ∑ i : Fin n, partialDeriv i.succ (partialDeriv i.succ φ) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hw y hy
  rw [key, partialDeriv_congr_of_eventuallyEq he,
    partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun i _ => h2 _),
    partialDeriv_sum fun i _ => h2 _, spatialLaplacian]
  simp only [key]

end PhysicsMath.Mathematics
