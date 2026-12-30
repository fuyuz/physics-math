module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhysicsMath.Mathematics.Tanhc

/-!
# Limits of hyperbolic functions at infinity

Pure analysis; no physical assumption is used.

## Main results
- `tendsto_sinh_atTop`, `tendsto_sinh_atBot`, `tendsto_cosh_atBot`
- `tendsto_cosh_div_sinh_cube`, `tendsto_sinh_div_cosh_cube`
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := Real.sinhOrderIso.tendsto_atTop

theorem tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot := Real.sinhOrderIso.tendsto_atBot

theorem tendsto_cosh_atBot : Tendsto cosh atBot atTop :=
  (tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop).congr fun x => cosh_neg x

theorem tendsto_cosh_div_sinh_cube {l : Filter ℝ} {c : ℝ} (ht : Tendsto tanh l (𝓝 c))
    (hc : c ≠ 0) (hs : Tendsto (fun x => sinh x ^ 2) l atTop) :
    Tendsto (fun x => cosh x / sinh x ^ 3) l (𝓝 0) := by
  have h := (ht.inv₀ hc).mul hs.inv_tendsto_atTop
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [Pi.inv_apply, tanh_eq_sinh_div_cosh, inv_div]
  rcases eq_or_ne (sinh x) 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem tendsto_sinh_div_cosh_cube {l : Filter ℝ} {c : ℝ} (ht : Tendsto tanh l (𝓝 c))
    (hs : Tendsto (fun x => cosh x ^ 2) l atTop) :
    Tendsto (fun x => sinh x / cosh x ^ 3) l (𝓝 0) := by
  have h := ht.mul hs.inv_tendsto_atTop
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  have := (cosh_pos x).ne'
  simp only [Pi.inv_apply, tanh_eq_sinh_div_cosh]
  field_simp

end PhysicsMath.Mathematics
