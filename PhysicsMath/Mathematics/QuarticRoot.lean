module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The root of `x β⁴ + β = 1`

For `x ≥ 0` the equation `x β⁴ + β = 1` has exactly one solution `β ∈ [0, 1]`. Pure analysis; no
physical assumption is used.

## Main definitions
- `quarticRoot x`

## Main results
- `quarticRoot_eq`, `eq_quarticRoot`
- `antitoneOn_quarticRoot`, `strictAntiOn_quarticRoot`
- `tendsto_quarticRoot_zero`, `tendsto_quarticRoot_atTop`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

theorem exists_quarticRoot {x : ℝ} (hx : 0 ≤ x) :
    ∃ β ∈ Icc (0 : ℝ) 1, x * β ^ 4 + β = 1 := by
  have hc : ContinuousOn (fun β : ℝ => x * β ^ 4 + β) (Icc 0 1) := by fun_prop
  exact intermediate_value_Icc zero_le_one hc ⟨by norm_num, by simpa using hx⟩

open Classical in
/-- The solution `β ∈ [0, 1]` of `x β⁴ + β = 1`, for `x ≥ 0`. -/
noncomputable def quarticRoot (x : ℝ) : ℝ :=
  if h : 0 ≤ x then (exists_quarticRoot h).choose else 1

variable {x y β : ℝ}

theorem quarticRoot_mem (hx : 0 ≤ x) : quarticRoot x ∈ Icc (0 : ℝ) 1 := by
  rw [quarticRoot, dite_eq_left hx]
  exact (exists_quarticRoot hx).choose_spec.1

theorem quarticRoot_eq (hx : 0 ≤ x) : x * quarticRoot x ^ 4 + quarticRoot x = 1 := by
  rw [quarticRoot, dite_eq_left hx]
  exact (exists_quarticRoot hx).choose_spec.2

private theorem strictMonoOn_quartic (hx : 0 ≤ x) :
    StrictMonoOn (fun β : ℝ => x * β ^ 4 + β) (Ici 0) := fun _ ha _ _ hab =>
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le 4) hx) hab

/-- There is only one solution that is not negative. -/
theorem eq_quarticRoot (hx : 0 ≤ x) (hβ : 0 ≤ β) (h : x * β ^ 4 + β = 1) : β = quarticRoot x :=
  (strictMonoOn_quartic hx).injOn hβ (quarticRoot_mem hx).1 (h.trans (quarticRoot_eq hx).symm)

theorem quarticRoot_pos (hx : 0 ≤ x) : 0 < quarticRoot x := by
  refine (quarticRoot_mem hx).1.lt_of_ne fun h => ?_
  have := quarticRoot_eq hx
  rw [← h] at this
  norm_num at this

theorem quarticRoot_lt_one (hx : 0 < x) : quarticRoot x < 1 := by
  have h := quarticRoot_eq hx.le
  have := mul_pos hx (pow_pos (quarticRoot_pos hx.le) 4)
  linarith

theorem strictAntiOn_quarticRoot : StrictAntiOn quarticRoot (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  by_contra h
  rw [not_lt] at h
  have h1 := quarticRoot_eq hx
  have h2 := quarticRoot_eq hy
  have hp := pow_pos (quarticRoot_pos hx) 4
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (quarticRoot_pos hx).le h 4) hy
  have h4 := mul_lt_mul_of_pos_right hxy hp
  linarith

theorem tendsto_quarticRoot_zero : Tendsto quarticRoot (𝓝[≥] 0) (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => 1 - x) (𝓝[≥] 0) (𝓝 1) := by
    have hc : Continuous fun x : ℝ => 1 - x := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 ≤ x) => ?_)
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 ≤ x) => (quarticRoot_mem hx).2)
  have h := quarticRoot_eq hx
  have := mul_le_of_le_one_right hx
    (pow_le_one₀ (quarticRoot_mem hx).1 (quarticRoot_mem hx).2 (n := 4))
  linarith

theorem tendsto_quarticRoot_atTop : Tendsto quarticRoot atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (eventually_ge_atTop 0).mono fun x hx =>
    ha.trans_le (quarticRoot_mem hx).1, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (1 / ε ^ 4), eventually_ge_atTop 0] with x h1 hx
  by_contra h
  rw [not_lt] at h
  have h2 := quarticRoot_eq hx
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 4) hx
  rw [div_le_iff₀ (pow_pos hε 4)] at h1
  linarith

end PhysicsMath.Mathematics
