module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Convergence of uniformly bounded operators on a set with dense span

If continuous linear maps `T n` with a common bound converge to `S` on a set whose span is
dense, they converge everywhere. Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_of_dense_span`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Convergence on a set with dense span** implies convergence everywhere, for maps with a
common bound. -/
theorem tendsto_of_dense_span {T : ℕ → E →L[𝕜] F} {S : E →L[𝕜] F} {C : ℝ} (hC : ∀ n, ‖T n‖ ≤ C)
    {s : Set E} (hs : (Submodule.span 𝕜 s).topologicalClosure = ⊤)
    (h : ∀ x ∈ s, Tendsto (fun n => T n x) atTop (𝓝 (S x))) (x : E) :
    Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  have hspan : ∀ y ∈ Submodule.span 𝕜 s, Tendsto (fun n => T n y) atTop (𝓝 (S y)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add y z _ _ ihy ihz => simpa only [map_add] using ihy.add ihz
    | smul c y _ ih => simpa only [map_smul] using ih.const_smul c
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set K : ℝ := C + ‖S‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hx : x ∈ closure (Submodule.span 𝕜 s : Set E) := by
    rw [← Submodule.topologicalClosure_coe, hs]
    exact Submodule.mem_top
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2 / K) (by positivity)
  rw [dist_eq_norm] at hxy
  filter_upwards [Metric.tendsto_nhds.1 (hspan y hy) (ε / 2) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have key : T n x - S x = (T n (x - y) - S (x - y)) + (T n y - S y) := by
    rw [map_sub, map_sub]
    abel
  have h1 : ‖T n (x - y) - S (x - y)‖ ≤ K * ‖x - y‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h2 := (T n).le_of_opNorm_le (hC n) (x - y)
    have h3 := S.le_opNorm (x - y)
    rw [hK]
    nlinarith [norm_nonneg (x - y)]
  have h4 : K * ‖x - y‖ ≤ ε / 2 := by
    have := (le_div_iff₀ hK0).1 hxy.le
    rwa [mul_comm]
  rw [key]
  exact (norm_add_le _ _).trans_lt (by linarith)

end PhysicsMath.Mathematics
