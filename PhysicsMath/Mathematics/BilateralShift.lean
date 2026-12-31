module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The shift and the reflection on `ℓ²(ℤ)`

The unitary `(S v) n = v (n - 1)`, which moves the basis vector at `m` to `m + 1`, and the
unitary `(R v) n = v (-n)`. Pure mathematics; no physical assumption is used.

## Main definitions
- `shiftEquiv`: `S` as a unitary of `ℓ²(ℤ)`
- `reflectEquiv`: `R` as a unitary of `ℓ²(ℤ)`
- `shiftOp`: `S` as a bounded operator

## Main results
- `shiftOp_apply`, `star_shiftOp_apply`, `shiftOp_single`, `star_shiftOp_single`
- `shiftOp_mul_star`, `star_shiftOp_mul`
-/

@[expose] public section

open scoped ENNReal

namespace PhysicsMath.Mathematics

/-- The square-summable sequences on `ℤ`. -/
abbrev SeqSpace := lp (fun _ : ℤ => ℂ) 2

/-- Reindexing keeps a sequence square-summable. -/
theorem memℓp_comp_equiv (v : SeqSpace) (e : ℤ ≃ ℤ) :
    Memℓp (fun n => v (e n)) 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact memℓp_gen ((e.summable_iff (f := fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal)).2
    ((lp.memℓp v).summable h2))

/-- The shift `(S v) n = v (n - 1)` as a unitary of `ℓ²(ℤ)`. -/
noncomputable def shiftEquiv : SeqSpace ≃ₗᵢ[ℂ] SeqSpace where
  toFun v := ⟨fun n => v (n - 1), memℓp_comp_equiv v (Equiv.subRight 1)⟩
  invFun v := ⟨fun n => v (n + 1), memℓp_comp_equiv v (Equiv.addRight 1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := lp.ext (funext fun n => congrArg v (add_sub_cancel_right n 1))
  right_inv v := lp.ext (funext fun n => congrArg v (sub_add_cancel n 1))
  norm_map' v := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.subRight (1 : ℤ)).tsum_eq fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal)

/-- The reflection `(R v) n = v (-n)` as a unitary of `ℓ²(ℤ)`. -/
noncomputable def reflectEquiv : SeqSpace ≃ₗᵢ[ℂ] SeqSpace where
  toFun v := ⟨fun n => v (-n), memℓp_comp_equiv v (Equiv.neg ℤ)⟩
  invFun v := ⟨fun n => v (-n), memℓp_comp_equiv v (Equiv.neg ℤ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := lp.ext (funext fun n => congrArg v (neg_neg n))
  right_inv v := lp.ext (funext fun n => congrArg v (neg_neg n))
  norm_map' v := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.neg ℤ).tsum_eq fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal)

/-- The shift as a bounded operator. -/
noncomputable def shiftOp : SeqSpace →L[ℂ] SeqSpace :=
  shiftEquiv.toLinearIsometry.toContinuousLinearMap

theorem shiftOp_apply (v : SeqSpace) (n : ℤ) : shiftOp v n = v (n - 1) := rfl

private theorem star_shiftOp_eq (v : SeqSpace) : star shiftOp v = shiftEquiv.symm v := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact congrArg (fun T : SeqSpace →L[ℂ] SeqSpace => T v)
    (LinearIsometryEquiv.adjoint_eq_symm shiftEquiv)

/-- `(S† v) n = v (n + 1)`. -/
theorem star_shiftOp_apply (v : SeqSpace) (n : ℤ) : star shiftOp v n = v (n + 1) := by
  rw [star_shiftOp_eq]
  rfl

/-- `S S† = 1`. -/
theorem shiftOp_mul_star : shiftOp * star shiftOp = 1 :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun n => by
    rw [mul_apply_eq_comp, shiftOp_apply, star_shiftOp_apply, sub_add_cancel, one_apply_eq_self])

/-- `S† S = 1`. -/
theorem star_shiftOp_mul : star shiftOp * shiftOp = 1 :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun n => by
    rw [mul_apply_eq_comp, star_shiftOp_apply, shiftOp_apply, add_sub_cancel_right,
      one_apply_eq_self])

/-- `S` moves the basis vector at `m` to `m + 1`. -/
theorem shiftOp_single (m : ℤ) (c : ℂ) : shiftOp (lp.single 2 m c) = lp.single 2 (m + 1) c := by
  refine lp.ext (funext fun n => ?_)
  rw [shiftOp_apply]
  rcases eq_or_ne n (m + 1) with rfl | h
  · rw [add_sub_cancel_right, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne]
    omega

/-- `S†` moves the basis vector at `m` to `m - 1`. -/
theorem star_shiftOp_single (m : ℤ) (c : ℂ) :
    star shiftOp (lp.single 2 m c) = lp.single 2 (m - 1) c := by
  refine lp.ext (funext fun n => ?_)
  rw [star_shiftOp_apply]
  rcases eq_or_ne n (m - 1) with rfl | h
  · rw [sub_add_cancel, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne]
    omega

end PhysicsMath.Mathematics
