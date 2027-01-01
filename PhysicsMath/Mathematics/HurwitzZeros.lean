module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping

/-!
# The zeros of a limit of holomorphic functions

Let holomorphic functions converge locally uniformly on an open set, and let `z₀` be a zero of the
limit `f`, which does not vanish near `z₀`. Then the functions have zeros that converge to `z₀`.
This is a part of Hurwitz's theorem. Pure mathematics; no physical assumption is used.

## Main results
- `eventually_exists_zero_of_tendstoLocallyUniformlyOn`
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Zeros of a limit are limits of zeros** (Hurwitz): if holomorphic functions `F n` converge to
`f` locally uniformly on the open set `U`, `f z₀ = 0`, and `f` does not vanish near `z₀`, then for
every `r > 0` almost all `F n` have a zero with a distance of at most `r` from `z₀`. -/
theorem eventually_exists_zero_of_tendstoLocallyUniformlyOn {ι : Type*} {φ : Filter ι} [φ.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hlim : TendstoLocallyUniformlyOn F f φ U)
    (h0 : f z₀ = 0) (hne : ¬∀ᶠ z in 𝓝 z₀, f z = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in φ, ∃ z, F n z = 0 ∧ ‖z - z₀‖ ≤ r := by
  have hf := hlim.differentiableOn (.of_forall hF) hU
  have h1 : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → f z ≠ 0 := eventually_nhdsWithin_iff.1
    ((hf.analyticAt (hU.mem_nhds hz₀)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hne)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz₀) h1)
  set ρ := min r (R / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hr (half_pos hR)
  have hρR : ρ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hB : closedBall z₀ ρ ⊆ ball z₀ R := closedBall_subset_ball hρR
  have hBU : ball z₀ R ⊆ U := fun z hz => (hRU hz).1
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ0.le) ((hf.continuousOn.mono
      (sphere_subset_closedBall.trans (hB.trans hBU))).norm)
  have hm : 0 < ‖f w‖ := norm_pos_iff.2
    ((hRU (hB (sphere_subset_closedBall hw))).2 (ne_of_mem_sphere hw hρ0.ne'))
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim _ (hB.trans hBU)
    (isCompact_closedBall z₀ ρ)
  refine (Metric.tendstoUniformlyOn_iff.1 h2 _ (by positivity : 0 < ‖f w‖ / 4)).mono fun n hn => ?_
  have hc := hn z₀ (mem_closedBall_self hρ0.le)
  rw [h0, dist_zero_left] at hc
  have hs : ∀ z ∈ sphere z₀ ρ, ‖f w‖ / 2 ≤ ‖F n z - F n z₀‖ := fun z hz => by
    have h3 := hn z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h3
    have h4 : ‖f w‖ ≤ ‖f z‖ := hmin hz
    have h5 := norm_sub_norm_le (f z) (F n z)
    have h6 := norm_sub_norm_le (F n z) (F n z₀)
    linarith
  have hfr : ∃ᶠ z in 𝓝 z₀, F n z ≠ F n z₀ := fun h3 => by
    have h4 := (((hF n).mono hBU).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball z₀ R).isPreconnected (mem_ball_self hR)
      (h3.mono fun _ => not_not.1) (hB (sphere_subset_closedBall hw))
    have h5 := hs w hw
    rw [h4, sub_self, norm_zero] at h5
    linarith
  obtain ⟨z, hz, hz'⟩ := DiffContOnCl.ball_subset_image_closedBall
    (((hF n).mono (hB.trans hBU)).diffContOnCl_ball subset_rfl) hρ0 hs hfr
    (by rw [mem_ball, dist_zero_left]; linarith : (0 : ℂ) ∈ ball (F n z₀) (‖f w‖ / 2 / 2))
  exact ⟨z, hz', (mem_closedBall_iff_norm.1 hz).trans (min_le_left _ _)⟩

end PhysicsMath.Mathematics
