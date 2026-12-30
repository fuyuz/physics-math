module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The inverse of a function with non-vanishing derivative on an open set of the line

For `f` injective on an open set `s` with `f' ≠ 0` there, the image `f '' s` is open and the inverse
`Function.invFunOn f s` has the derivative `1/f'`; it is smooth on the image if `f` is smooth on `s`. Pure analysis; no
physical assumption is used.

## Main results
- `isOpen_image_of_hasStrictDerivAt`
- `hasDerivAt_invFunOn`
- `contDiffOn_invFunOn`
-/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {f f' : ℝ → ℝ} {s : Set ℝ}

theorem isOpen_image_of_hasStrictDerivAt (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasStrictDerivAt f (f' x) x) (h0 : ∀ x ∈ s, f' x ≠ 0) : IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← (hf x hx).map_nhds_eq (h0 x hx)]
  exact image_mem_map (hs.mem_nhds hx)

/-- The derivative of the inverse is `1/f'`. -/
theorem hasDerivAt_invFunOn (hs : IsOpen s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, HasStrictDerivAt f (f' x) x) (h0 : ∀ x ∈ s, f' x ≠ 0) {y : ℝ} (hy : y ∈ f '' s) :
    HasDerivAt (invFunOn f s) (f' (invFunOn f s y))⁻¹ y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hinj.leftInvOn_invFunOn hx]
  exact ((hf x hx).to_local_left_inverse (h0 x hx) (g := invFunOn f s)
    (eventually_of_mem (hs.mem_nhds hx) fun z hz => hinj.leftInvOn_invFunOn hz)).hasDerivAt

/-- The inverse of a smooth function is smooth. -/
theorem contDiffOn_invFunOn (hs : IsOpen s) (hinj : InjOn f s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : ∀ x ∈ s, deriv f x ≠ 0) : ContDiffOn ℝ ∞ (invFunOn f s) (f '' s) := by
  have hf' : ∀ x ∈ s, HasStrictDerivAt f (deriv f x) x := fun x hx =>
    (hf.contDiffAt (hs.mem_nhds hx)).hasStrictDerivAt_deriv (by simp)
  have hopen := isOpen_image_of_hasStrictDerivAt hs hf' h0
  have hd := fun y (hy : y ∈ f '' s) => hasDerivAt_invFunOn hs hinj hf' h0 hy
  have hmaps : MapsTo (invFunOn f s) (f '' s) s := fun y hy => invFunOn_mem hy
  have hdf : ContDiffOn ℝ ∞ (deriv f) s := hf.deriv_of_isOpen hs (by simp)
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero =>
    exact contDiffOn_zero.2 fun y hy => (hd y hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (fun y => (deriv f (invFunOn f s y))⁻¹) (f '' s) :=
      ((hdf.of_le (by exact_mod_cast le_top)).comp ih hmaps).inv fun y hy => h0 _ (hmaps hy)
    exact h1.congr fun y hy => (hd y hy).deriv

end PhysicsMath.Mathematics
