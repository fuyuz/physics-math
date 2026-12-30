module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of a family with respect to its parameter

For a function `F u x` of a real parameter `u` and a point `x`, jointly `C²`, the derivative in the
parameter commutes with the derivative in `x`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_fderiv_param`: `∂_u (D_x F w) = D_x (∂_u F) w`
- `differentiableAt_deriv_param`, `contDiff_deriv_param`: regularity of `∂_u F`
- `contDiffOn_fderiv_point`: regularity of `D_x F w`
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → ℝ}
  {W : Set (ℝ × E)} {u : ℝ} {x : E}

private theorem hasDerivAt_param (hF : DifferentiableAt ℝ (fun p : ℝ × E => F p.1 p.2) (u, x)) :
    HasDerivAt (fun u => F u x) (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (u, x) (1, 0)) u :=
  hF.hasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, x)) u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))

private theorem fderiv_point (hF : DifferentiableAt ℝ (fun p : ℝ × E => F p.1 p.2) (u, x)) (w : E) :
    fderiv ℝ (F u) x w = fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (u, x) (0, w) := by
  have h : HasFDerivAt (F u) ((fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (u, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)
  rw [h.fderiv]
  simp

private theorem hasFDerivAt_deriv_param (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × E => F p.1 p.2) W) (h : (u, x) ∈ W) :
    HasFDerivAt (fun y => deriv (fun u => F u y) u)
      (((fderiv ℝ (fderiv ℝ fun p : ℝ × E => F p.1 p.2) (u, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) x := by
  set G := fun p : ℝ × E => F p.1 p.2 with hG
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (u, x) :=
    ((hF.contDiffAt (hW.mem_nhds h)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h1 : HasFDerivAt (fun y => fderiv ℝ G (u, y))
      ((fderiv ℝ (fderiv ℝ G) (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)
  have h2 := h1.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × E) x)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h2
  refine h2.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ y in 𝓝 x, (u, y) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds h)
  filter_upwards [hmem] with y hy
  exact (hasDerivAt_param ((hF.contDiffAt (hW.mem_nhds hy)).differentiableAt two_ne_zero)).deriv

/-- The derivative in the parameter of a `C²` family is differentiable in the point. -/
theorem differentiableAt_deriv_param (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × E => F p.1 p.2) W) (h : (u, x) ∈ W) :
    DifferentiableAt ℝ (fun y => deriv (fun u => F u y) u) x :=
  (hasFDerivAt_deriv_param hW hF h).differentiableAt

/-- **The derivatives commute**: `∂_u (D_x F w) = D_x (∂_u F) w` for a jointly `C²` family. -/
theorem hasDerivAt_fderiv_param (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × E => F p.1 p.2) W) (h : (u, x) ∈ W) (w : E) :
    HasDerivAt (fun u => fderiv ℝ (F u) x w)
      (fderiv ℝ (fun y => deriv (fun u => F u y) u) x w) u := by
  set G := fun p : ℝ × E => F p.1 p.2 with hG
  have hGx : ContDiffAt ℝ 2 G (u, x) := hF.contDiffAt (hW.mem_nhds h)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (u, x) :=
    (hGx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun v => fderiv ℝ G (v, x)) (fderiv ℝ (fderiv ℝ G) (u, x) (1, 0)) u :=
    hD.hasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, x)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))
  have h2 := h1.clm_apply (hasDerivAt_const u ((0, w) : ℝ × E))
  rw [map_zero, add_zero] at h2
  have hsymm : fderiv ℝ (fderiv ℝ G) (u, x) (1, 0) (0, w)
      = fderiv ℝ (fderiv ℝ G) (u, x) (0, w) (1, 0) :=
    (hGx.isSymmSndFDerivAt (by simp)).eq _ _
  rw [(hasFDerivAt_deriv_param hW hF h).fderiv]
  refine (h2.congr_deriv hsymm).congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ v in 𝓝 u, (v, x) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds h)
  filter_upwards [hmem] with v hv
  exact fderiv_point ((hF.contDiffAt (hW.mem_nhds hv)).differentiableAt two_ne_zero) w

/-- The derivative in the point of a family that is jointly `C^(n+1)` is jointly `C^n`. -/
theorem contDiffOn_fderiv_point {n : ℕ} (hW : IsOpen W)
    (hF : ContDiffOn ℝ (n + 1) (fun p : ℝ × E => F p.1 p.2) W) (w : E) :
    ContDiffOn ℝ n (fun p : ℝ × E => fderiv ℝ (F p.1) p.2 w) W :=
  ((hF.fderiv_of_isOpen hW le_rfl).clm_apply (contDiffOn_const (c := ((0, w) : ℝ × E)))).congr
    fun _ hp => fderiv_point ((hF.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) w

/-- The derivative in the parameter of a family that is jointly `C^(n+1)` is `C^n` in the point. -/
theorem contDiff_deriv_param {U : Set ℝ} {n : ℕ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1) (fun p : ℝ × E => F p.1 p.2) (U ×ˢ univ)) (hu : u ∈ U) :
    ContDiff ℝ n fun y => deriv (fun u => F u y) u := by
  have hW : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hD : ContDiffOn ℝ n (fderiv ℝ fun p : ℝ × E => F p.1 p.2) (U ×ˢ univ) :=
    hF.fderiv_of_isOpen hW le_rfl
  have h : ContDiff ℝ n fun y => fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (u, y) (1, 0) :=
    (hD.comp_contDiff (contDiff_const.prodMk contDiff_id) fun y => ⟨hu, mem_univ y⟩).clm_apply
      contDiff_const
  have e : (fun y => deriv (fun u => F u y) u)
      = fun y => fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (u, y) (1, 0) := funext fun y =>
    (hasDerivAt_param ((hF.contDiffAt (hW.mem_nhds ⟨hu, mem_univ y⟩)).differentiableAt
      (by simp))).deriv
  rw [e]
  exact h

end PhysicsMath.Mathematics
