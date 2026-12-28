module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Convex.Deriv

/-!
# Concave functions on a normed space along lines

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_comp_line`: the derivative of `t ↦ f (X + t • d)`
- `ConcaveOn.comp_line`: the restriction of a concave function to a line is concave
- `ConcaveOn.le_add_fderiv`: a concave function lies below its tangent planes
- `ConcaveOn.fderiv_fderiv_nonpos`: the second derivative of a concave function is negative
  semidefinite
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {S : E → ℝ}

/-- The derivative of `t ↦ f (X + t • d)`. -/
theorem hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {X d : E} {s : ℝ} (hf : DifferentiableAt ℝ f (X + s • d)) :
    HasDerivAt (fun t : ℝ => f (X + t • d)) (fderiv ℝ f (X + s • d) d) s := by
  have hline : HasDerivAt (fun t : ℝ => X + t • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add X
  exact hf.hasFDerivAt.comp_hasDerivAt s hline

/-- The restriction of a concave function to a line is concave. -/
theorem _root_.ConcaveOn.comp_line (hS : ConcaveOn ℝ D S) (X d : E) :
    ConcaveOn ℝ {t : ℝ | X + t • d ∈ D} fun t => S (X + t • d) := by
  have h : (AffineMap.lineMap (k := ℝ) X (X + d) : ℝ → E) = fun t => X + t • d :=
    funext fun t => by rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have := hS.comp_affineMap (AffineMap.lineMap (k := ℝ) X (X + d))
  rw [h] at this
  exact this

/-- A concave function lies below its tangent plane: `S Y ≤ S X + dS_X (Y - X)`. -/
theorem _root_.ConcaveOn.le_add_fderiv (hS : ConcaveOn ℝ D S) {X Y : E} (hX : X ∈ D) (hY : Y ∈ D)
    (hd : DifferentiableAt ℝ S X) : S Y ≤ S X + fderiv ℝ S X (Y - X) := by
  have h0 : (0 : ℝ) ∈ {t : ℝ | X + t • (Y - X) ∈ D} := by simpa using hX
  have h1 : (1 : ℝ) ∈ {t : ℝ | X + t • (Y - X) ∈ D} := by simpa using hY
  have hder : HasDerivAt (fun t : ℝ => S (X + t • (Y - X))) (fderiv ℝ S X (Y - X)) 0 := by
    have := hasDerivAt_comp_line (f := S) (X := X) (d := Y - X) (s := 0) (by simpa using hd)
    simpa using this
  have := (hS.comp_line X (Y - X)).slope_le_of_hasDerivAt h0 h1 one_pos hder
  simp only [slope_def_field, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero,
    div_one] at this
  linarith

/-- For a concave function that is differentiable on an open set and twice
differentiable at `X`, the second derivative at `X` is negative semidefinite. -/
theorem _root_.ConcaveOn.fderiv_fderiv_nonpos (hS : ConcaveOn ℝ D S) (hD : IsOpen D)
    (hd : ∀ Y ∈ D, DifferentiableAt ℝ S Y) {X : E} (hX : X ∈ D)
    (h2 : DifferentiableAt ℝ (fderiv ℝ S) X) (d : E) : fderiv ℝ (fderiv ℝ S) X d d ≤ 0 := by
  set I := {t : ℝ | X + t • d ∈ D} with hI
  have hIopen : IsOpen I := hD.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ I := by simpa [hI] using hX
  set g := fun t : ℝ => S (X + t • d) with hg
  have hgd : ∀ t ∈ I, HasDerivAt g (fderiv ℝ S (X + t • d) d) t := fun t ht =>
    hasDerivAt_comp_line (hd _ ht)
  have hanti : AntitoneOn (deriv g) I :=
    (hS.comp_line X d).antitoneOn_deriv fun t ht => (hgd t ht).differentiableAt
  have hgg : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ S) X d d) 0 := by
    have h := hasDerivAt_comp_line (f := fderiv ℝ S) (X := X) (d := d) (s := 0)
      (by simpa using h2)
    have h' := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
    simp only [zero_smul, add_zero, map_zero] at h'
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hIopen.mem_nhds h0] with t ht
    exact (hgd t ht).deriv
  refine hgg.hasDerivWithinAt.nonpos_of_antitoneOn (s := I) ?_ hanti
  exact accPt_principal_iff_nhdsWithin.mpr (by
    rw [sdiff_eq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hIopen.mem_nhds h0))]
    infer_instance)

end PhysicsMath.Mathematics
