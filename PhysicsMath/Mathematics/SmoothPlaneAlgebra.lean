module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.Derivation.Basic
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# The ring of smooth functions of two real variables

Smooth functions `ℝ × ℝ → ℝ` form a ring on which the two partial derivatives are commuting
derivations, so that identities between partial differential expressions become algebra. Also the
chain rule for a change of variables that is affine and preserves the lines of constant second
variable. Pure analysis; no physical assumption is used.

## Main definitions
- `smoothPlane`, `dX`, `dT`

## Main results
- `dX_dT_comm`
- `fstDeriv_comp_affine`, `sndDeriv_comp_affine`
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The smooth functions of two real variables. -/
def smoothPlane : Subalgebra ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    exact hf.mul hg
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    exact hf.add hg
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq]
    exact contDiff_const

instance : CoeFun smoothPlane fun _ => ℝ × ℝ → ℝ := ⟨Subtype.val⟩

theorem mem_smoothPlane {f : ℝ × ℝ → ℝ} : f ∈ smoothPlane ↔ ContDiff ℝ ∞ f := by
  rw [← Subalgebra.mem_carrier, smoothPlane, Set.mem_ofPred_eq]

theorem smoothPlane_contDiff (f : smoothPlane) : ContDiff ℝ ∞ (f : ℝ × ℝ → ℝ) :=
  mem_smoothPlane.1 f.2

theorem smoothPlane_differentiable (f : smoothPlane) : Differentiable ℝ (f : ℝ × ℝ → ℝ) :=
  (smoothPlane_contDiff f).differentiable (by simp)

theorem contDiff_infty_fstDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fstDeriv f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_infty_sndDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sndDeriv f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative in the direction `v`, as a derivation. -/
noncomputable def partialDerivation (v : ℝ × ℝ) :
    Derivation ℝ smoothPlane smoothPlane :=
  Derivation.mk'
    { toFun := fun f => ⟨fun p => fderiv ℝ f p v,
        mem_smoothPlane.2 (((smoothPlane_contDiff f).fderiv_right (by simp)).clm_apply
          contDiff_const)⟩
      map_add' := fun f g => by
        refine Subtype.ext (funext fun p => ?_)
        change fderiv ℝ (f.1 + g.1) p v = fderiv ℝ f.1 p v + fderiv ℝ g.1 p v
        rw [fderiv_add (smoothPlane_differentiable f p) (smoothPlane_differentiable g p)]
        rfl
      map_smul' := fun c f => by
        refine Subtype.ext (funext fun p => ?_)
        change fderiv ℝ (c • f.1) p v = c • fderiv ℝ f.1 p v
        rw [fderiv_const_smul (smoothPlane_differentiable f p)]
        rfl }
    fun f g => by
      refine Subtype.ext (funext fun p => ?_)
      change fderiv ℝ (f.1 * g.1) p v = f.1 p * fderiv ℝ g.1 p v + g.1 p * fderiv ℝ f.1 p v
      rw [fderiv_mul (smoothPlane_differentiable f p) (smoothPlane_differentiable g p)]
      rfl

/-- The derivative with respect to the first variable, as a derivation. -/
noncomputable def dX : Derivation ℝ smoothPlane smoothPlane := partialDerivation (1, 0)

/-- The derivative with respect to the second variable, as a derivation. -/
noncomputable def dT : Derivation ℝ smoothPlane smoothPlane := partialDerivation (0, 1)

@[simp]
theorem coe_dX (f : smoothPlane) : (dX f : ℝ × ℝ → ℝ) = fstDeriv f := by
  rw [dX, partialDerivation, Derivation.coe_mk']
  rfl

@[simp]
theorem coe_dT (f : smoothPlane) : (dT f : ℝ × ℝ → ℝ) = sndDeriv f := by
  rw [dT, partialDerivation, Derivation.coe_mk']
  rfl

/-- Partial derivatives commute. -/
theorem dX_dT_comm (f : smoothPlane) : dT (dX f) = dX (dT f) :=
  Subtype.ext (by
    simp only [coe_dT, coe_dX]
    exact (fstDeriv_sndDeriv_comm ((smoothPlane_contDiff f).of_le (by norm_cast))).symm)

/-- The derivatives of a number vanish. -/
theorem derivation_ofNat (D : Derivation ℝ smoothPlane smoothPlane) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : smoothPlane) = 0 :=
  D.map_natCast n

/-! ### Affine changes of variables -/

section Affine

variable {f : ℝ × ℝ → ℝ} (a b c d e : ℝ)

/-- The change of variables `(x, t) ↦ (a x + b t + c, d t + e)`. -/
theorem hasFDerivAt_comp_affine (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => f (a * p.1 + b * p.2 + c, d * p.2 + e))
      ((fderiv ℝ f (a * p.1 + b * p.2 + c, d * p.2 + e)).comp
        ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (d • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => (a * p.1 + b * p.2 + c, d * p.2 + e))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (((hasFDerivAt_fst.const_mul a).add (hasFDerivAt_snd.const_mul b)).add_const c).prodMk
      ((hasFDerivAt_snd.const_mul d).add_const e)
  exact (hf _).hasFDerivAt.comp p h

theorem fstDeriv_comp_affine (hf : Differentiable ℝ f) :
    fstDeriv (fun p => f (a * p.1 + b * p.2 + c, d * p.2 + e))
      = fun p => a * fstDeriv f (a * p.1 + b * p.2 + c, d * p.2 + e) := by
  funext p
  rw [fstDeriv, (hasFDerivAt_comp_affine a b c d e hf p).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_partial]
  simp

theorem sndDeriv_comp_affine (hf : Differentiable ℝ f) :
    sndDeriv (fun p => f (a * p.1 + b * p.2 + c, d * p.2 + e))
      = fun p => b * fstDeriv f (a * p.1 + b * p.2 + c, d * p.2 + e)
        + d * sndDeriv f (a * p.1 + b * p.2 + c, d * p.2 + e) := by
  funext p
  rw [sndDeriv, (hasFDerivAt_comp_affine a b c d e hf p).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_partial]
  simp

theorem fstDeriv_const_mul (k : ℝ) (hf : Differentiable ℝ f) :
    fstDeriv (fun p => k * f p) = fun p => k * fstDeriv f p := by
  funext p
  rw [fstDeriv, fderiv_const_mul (hf p), _root_.smul_apply, smul_eq_mul, fstDeriv]

theorem sndDeriv_const_mul (k : ℝ) (hf : Differentiable ℝ f) :
    sndDeriv (fun p => k * f p) = fun p => k * sndDeriv f p := by
  funext p
  rw [sndDeriv, fderiv_const_mul (hf p), _root_.smul_apply, smul_eq_mul, sndDeriv]

theorem fstDeriv_add_const (k : ℝ) : fstDeriv (fun p => f p + k) = fstDeriv f := by
  funext p
  rw [fstDeriv, fderiv_add_const, fstDeriv]

theorem sndDeriv_add_const (k : ℝ) : sndDeriv (fun p => f p + k) = sndDeriv f := by
  funext p
  rw [sndDeriv, fderiv_add_const, sndDeriv]

end Affine

end PhysicsMath.Mathematics
