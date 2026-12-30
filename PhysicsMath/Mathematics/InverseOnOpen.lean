module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The inverse of a function with non-vanishing derivative on an open set of the line

For `f` continuous and injective on an open set `s` of the line, the image `f '' s` is open and the
inverse `Function.invFunOn f s` is continuous there. If `f` has a derivative `f' ≠ 0` on `s`, the
inverse has the derivative `1/f'`; it is smooth on the image if `f` is smooth on `s`. The
derivative `f'` need not be continuous. Pure analysis; no physical assumption is used.

## Main results
- `isOpen_image_of_injOn`
- `continuousAt_invFunOn`
- `hasDerivAt_invFunOn`
- `contDiffOn_invFunOn`
-/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {f f' : ℝ → ℝ} {s : Set ℝ}

/-- A continuous injective function on an open set of the line has an open image. -/
theorem isOpen_image_of_injOn (hs : IsOpen s) (hf : ContinuousOn f s) (hinj : InjOn f s) :
    IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, u, hxlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hs.mem_nhds hx)
  obtain ⟨c, hlc, hcx⟩ := exists_between hxlu.1
  obtain ⟨d, hxd, hdu⟩ := exists_between hxlu.2
  have hsub : Icc c d ⊆ s := (Icc_subset_Ioo hlc hdu).trans hlu
  have hcd := hcx.trans hxd
  have hmono := (hf.mono hsub).strictMonoOn_of_injOn_Icc' hcd.le (hinj.mono hsub)
  have hc : c ∈ Icc c d := left_mem_Icc.2 hcd.le
  have hd : d ∈ Icc c d := right_mem_Icc.2 hcd.le
  have hx' : x ∈ Icc c d := ⟨hcx.le, hxd.le⟩
  rcases hmono with h | h
  · refine mem_of_superset (Ioo_mem_nhds (h hc hx' hcx) (h hx' hd hxd)) ?_
    exact (intermediate_value_Ioo hcd.le (hf.mono hsub)).trans
      (image_mono (Ioo_subset_Icc_self.trans hsub))
  · refine mem_of_superset (Ioo_mem_nhds (h hx' hd hxd) (h hc hx' hcx)) ?_
    exact (intermediate_value_Ioo' hcd.le (hf.mono hsub)).trans
      (image_mono (Ioo_subset_Icc_self.trans hsub))

/-- The inverse of a continuous injective function on an open set of the line is continuous. -/
theorem continuousAt_invFunOn (hs : IsOpen s) (hf : ContinuousOn f s) (hinj : InjOn f s) {y : ℝ}
    (hy : y ∈ f '' s) : ContinuousAt (invFunOn f s) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [ContinuousAt, hinj.leftInvOn_invFunOn hx]
  refine (nhds_basis_opens x).tendsto_right_iff.2 fun U ⟨hxU, hU⟩ => ?_
  have h := isOpen_image_of_injOn (hU.inter hs) (hf.mono inter_subset_right)
    (hinj.mono inter_subset_right)
  filter_upwards [h.mem_nhds ⟨x, ⟨hxU, hx⟩, rfl⟩]
  rintro _ ⟨z, hz, rfl⟩
  rw [hinj.leftInvOn_invFunOn hz.2]
  exact hz.1

/-- The derivative of the inverse is `1/f'`. -/
theorem hasDerivAt_invFunOn (hs : IsOpen s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ s, f' x ≠ 0) {y : ℝ} (hy : y ∈ f '' s) :
    HasDerivAt (invFunOn f s) (f' (invFunOn f s y))⁻¹ y := by
  have hc : ContinuousOn f s := HasDerivAt.continuousOn hf
  have hx : invFunOn f s y ∈ s := invFunOn_mem hy
  refine (hf _ hx).of_local_left_inverse (continuousAt_invFunOn hs hc hinj hy) (h0 _ hx) ?_
  filter_upwards [(isOpen_image_of_injOn hs hc hinj).mem_nhds hy] with z hz
  exact invFunOn_eq hz

/-- The inverse of a smooth function is smooth. -/
theorem contDiffOn_invFunOn (hs : IsOpen s) (hinj : InjOn f s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : ∀ x ∈ s, deriv f x ≠ 0) : ContDiffOn ℝ ∞ (invFunOn f s) (f '' s) := by
  have hf' : ∀ x ∈ s, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hopen := isOpen_image_of_injOn hs hf.continuousOn hinj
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
