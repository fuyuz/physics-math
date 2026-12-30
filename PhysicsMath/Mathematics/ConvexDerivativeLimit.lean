module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv

/-!
# Limits of derivatives of convex functions

If convex functions converge pointwise, their derivatives converge at every point of the interior
where the limit is differentiable. Pure real analysis; no physical assumption is used.

## Main results
- `tendsto_hasDerivAt_of_convexOn`

## References
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970), Theorem 25.7
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The derivatives of convex functions converge** to the derivative of their pointwise limit,
at every interior point where that derivative exists. -/
theorem tendsto_hasDerivAt_of_convexOn {ι : Type*} {l : Filter ι} {S : Set ℝ} {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {f' : ι → ℝ} {g' x : ℝ} (hf : ∀ n, ConvexOn ℝ S (f n)) (hx : x ∈ interior S)
    (hlim : ∀ y ∈ S, Tendsto (fun n => f n y) l (𝓝 (g y))) (hg : HasDerivAt g g' x)
    (hf' : ∀ n, HasDerivAt (f n) (f' n) x) : Tendsto f' l (𝓝 g') := by
  have hxS : x ∈ S := interior_subset hx
  have hS : ∀ᶠ y in 𝓝 x, y ∈ S := mem_interior_iff_mem_nhds.1 hx
  have hslope : ∀ y ∈ S, Tendsto (fun n => slope (f n) x y) l (𝓝 (slope g x y)) := by
    intro y hy
    simp only [slope_def_field]
    exact ((hlim y hy).sub (hlim x hxS)).div_const _
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : ∀ᶠ y in 𝓝[<] x, a < slope g x y :=
      ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left
        (nhdsWithin_mono x fun _ h => ne_of_lt h)).eventually_const_lt ha
    obtain ⟨y, hay, hyS, hyx⟩ :=
      (h.and ((hS.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    filter_upwards [(hslope y hyS).eventually_const_lt hay] with n hn
    rw [slope_comm] at hn
    exact hn.trans_le ((hf n).slope_le_of_hasDerivAt hyS hxS hyx (hf' n))
  · have h : ∀ᶠ y in 𝓝[>] x, slope g x y < a :=
      ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left
        (nhdsWithin_mono x fun _ h => ne_of_gt h)).eventually_lt_const ha
    obtain ⟨y, hay, hyS, hxy⟩ :=
      (h.and ((hS.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    filter_upwards [(hslope y hyS).eventually_lt_const hay] with n hn
    exact ((hf n).le_slope_of_hasDerivAt hxS hyS hxy (hf' n)).trans_lt hn

end PhysicsMath.Mathematics
