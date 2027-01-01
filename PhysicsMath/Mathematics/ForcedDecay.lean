module

public import PhysicsMath.Mathematics.LinearDifferentialInequality

/-!
# A linear equation with a source that has a limit

A solution of `y' = -k y + f(t)` with `k > 0` and `f(t) → l` tends to `l/k`. Pure analysis; no
physical assumption is used.

## Main results
- `tendsto_of_hasDerivWithinAt_forced`
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **A damped quantity follows its source**: if `y' = -k y + f` with `k > 0` and `f → l`, then
`y → l/k`. -/
theorem tendsto_of_hasDerivWithinAt_forced {y f : ℝ → ℝ} {k l : ℝ} (hk : 0 < k)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (-k * y t + f t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 l)) : Tendsto y atTop (𝓝 (l / k)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hf.eventually (Metric.closedBall_mem_nhds l (mul_pos hk (half_pos hε)))).and
      (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  have hdecay : Tendsto (fun s => |y T - l / k| * exp (-k * s)) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hk)).const_mul |y T - l / k|
  obtain ⟨S, hS⟩ := eventually_atTop.1
    ((hdecay.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop 0))
  refine ⟨T + S, fun t ht => ?_⟩
  have hS0 : 0 ≤ S := (hS S le_rfl).2
  set s := t - T with hs
  have hsS : S ≤ s := by linarith
  have hs0 : 0 ≤ s := hS0.trans hsS
  -- the difference from the limit, started at the time `T`
  have hmaps : MapsTo (fun r => T + r) (Ici (0 : ℝ)) (Ici 0) := fun r hr =>
    add_nonneg hT0 hr
  have key := abs_le_of_hasDerivWithinAt_neg_mul_add (y := fun r => y (T + r) - l / k)
    (μ := fun _ => k) (f := fun r => f (T + r) - l) (lam := k) (F := k * (ε / 2)) hk
    (fun r hr => by
      have h := ((hy (T + r) (hmaps hr)).comp r
        ((hasDerivAt_id r).const_add T).hasDerivWithinAt hmaps).sub_const (l / k)
      refine h.congr_deriv ?_
      have := hk.ne'
      field_simp
      ring)
    (fun _ _ => le_rfl)
    (fun r hr => by
      have h := (hT (T + r) (le_add_of_nonneg_right hr)).1
      rwa [dist_eq] at h) hs0
  rw [add_zero, show T + s = t by ring, mul_div_cancel_left₀ _ hk.ne'] at key
  rw [dist_eq]
  have h1 := (hS s hsS).1
  have h2 : ε / 2 * (1 - exp (-k * s)) ≤ ε / 2 :=
    mul_le_of_le_one_right (half_pos hε).le (sub_le_self _ (exp_pos _).le)
  linarith

end PhysicsMath.Mathematics
