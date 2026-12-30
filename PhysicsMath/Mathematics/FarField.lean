module

public import PhysicsMath.Mathematics.PathSpeed

/-!
# Distances from far away

For a unit vector `s` and `R → ∞`, `|R s - y| = R - s·y + o(1)`. Pure analysis; no physical
assumption is used.

## Main results
- `abs_radius_smul_sub_sub_le`: `| |R s - y| - R | ≤ |y|`
- `tendsto_radius_smul_sub_div`: `|R s - y|/R → 1`
- `tendsto_radius_smul_sub_sub`: `|R s - y| - R → -s·y`
- `abs_radius_smul_sub_sub_dotProduct_le`: `|R s - y| = R - s·y + O(1/R)`
- `exists_radiusSq_sub_mem_Ioo`: a compact set is seen from near a point outside it under
  distances between two positive bounds
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace PhysicsMath.Mathematics

variable {d : ℕ} {s : Fin d → ℝ}

theorem radiusSq_smul_sub (hs : radius s = 1) (R : ℝ) (y : Fin d → ℝ) :
    radius (R • s - y) ^ 2 = R ^ 2 - 2 * R * (s ⬝ᵥ y) + radiusSq y := by
  have h1 : s ⬝ᵥ s = 1 := by rw [← radiusSq_eq_dotProduct, ← radius_sq, hs, one_pow]
  rw [radius_sq, radiusSq_eq_dotProduct, radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_comm y s, h1]
  simp only [smul_eq_mul]
  ring

theorem abs_radius_smul_sub_sub_le (hs : radius s = 1) {R : ℝ} (hR : 0 ≤ R) (y : Fin d → ℝ) :
    |radius (R • s - y) - R| ≤ radius y := by
  have h : radius (R • s) = R := by rw [radius_smul, hs, mul_one, abs_of_nonneg hR]
  have h1 := radius_add_le (R • s - y) y
  have h2 := radius_add_le (R • s) (-y)
  rw [sub_add_cancel, h] at h1
  rw [← sub_eq_add_neg, h, radius_neg] at h2
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_radius_smul_sub_div (hs : radius s = 1) (y : Fin d → ℝ) :
    Tendsto (fun R => radius (R • s - y) / R) atTop (𝓝 1) := by
  have h : Tendsto (fun R => (radius (R • s - y) - R) / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => radius y / R) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_radius_smul_sub_sub_le hs hR.le y) hR.le
  have h' := h.add_const 1
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  field_simp
  ring

/-- **The path difference far away**: `|R s - y| - R → -s·y`. -/
theorem tendsto_radius_smul_sub_sub (hs : radius s = 1) (y : Fin d → ℝ) :
    Tendsto (fun R => radius (R • s - y) - R) atTop (𝓝 (-(s ⬝ᵥ y))) := by
  have h : Tendsto (fun R => (-2 * (s ⬝ᵥ y) + radiusSq y / R) / (radius (R • s - y) / R + 1))
      atTop (𝓝 ((-2 * (s ⬝ᵥ y) + 0) / (1 + 1))) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_add _).div
      ((tendsto_radius_smul_sub_div hs y).add_const 1) (by norm_num)
  have e : (-2 * (s ⬝ᵥ y) + 0) / (1 + 1) = -(s ⬝ᵥ y) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hden : 0 < radius (R • s - y) + R :=
    add_pos_of_nonneg_of_pos (radius_nonneg _) hR
  have h2 : (radius (R • s - y) - R) * (radius (R • s - y) + R)
      = -2 * R * (s ⬝ᵥ y) + radiusSq y := by
    linear_combination radiusSq_smul_sub hs R y
  have h3 : radius (R • s - y) / R + 1 ≠ 0 := by
    rw [div_add_one hR.ne']
    exact (div_pos hden hR).ne'
  rw [eq_comm, eq_div_iff h3]
  field_simp
  linear_combination h2

/-- `|R s - y| = R - s·y + O(1/R)` for `|y| ≤ b ≤ R/2`. -/
theorem abs_radius_smul_sub_sub_dotProduct_le {y : Fin d → ℝ} (hs : radius s = 1) {R b : ℝ}
    (hy : radius y ≤ b) (hR : 2 * b ≤ R) (hR0 : 0 < R) :
    |radius (R • s - y) - (R - s ⬝ᵥ y)| ≤ b ^ 2 / R := by
  have hsq := radiusSq_smul_sub hs R y
  have hy0 := radius_nonneg y
  have hsy : |s ⬝ᵥ y| ≤ radius y := by
    have := abs_dotProduct_le_radius_mul s y
    rwa [hs, one_mul] at this
  have hsy' := abs_le.1 hsy
  have hr := abs_le.1 (abs_radius_smul_sub_sub_le hs hR0.le y)
  have hden : R ≤ radius (R • s - y) + (R - s ⬝ᵥ y) := by linarith [hr.1, hsy'.2]
  have key : (radius (R • s - y) - (R - s ⬝ᵥ y)) * (radius (R • s - y) + (R - s ⬝ᵥ y))
      = radius y ^ 2 - (s ⬝ᵥ y) ^ 2 := by
    have h1 : radius y ^ 2 = radiusSq y := radius_sq y
    linear_combination hsq - h1
  have hnum : |radius y ^ 2 - (s ⬝ᵥ y) ^ 2| ≤ b ^ 2 := by
    have h1 : (s ⬝ᵥ y) ^ 2 ≤ radius y ^ 2 := by
      rw [← sq_abs (s ⬝ᵥ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsy 2
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hy0 hy 2)
  have hpos : 0 < radius (R • s - y) + (R - s ⬝ᵥ y) := hR0.trans_le hden
  rw [le_div_iff₀ hR0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (abs_nonneg _)) ?_
  rw [← abs_of_pos hpos, ← abs_mul, key]
  exact hnum

/-- A compact set that does not contain `x₀` is seen from all points near `x₀` under distances
between two positive bounds. -/
theorem exists_radiusSq_sub_mem_Ioo {K : Set (Fin d → ℝ)} (hK : IsCompact K) {x₀ : Fin d → ℝ}
    (hx : x₀ ∉ K) : ∃ ε > 0, ∃ R : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K,
      2 * ε ^ 2 < radiusSq (x - y) ∧ radiusSq (x - y) < R ^ 2 := by
  have hc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => radiusSq (p.1 - p.2) := by
    unfold radiusSq
    fun_prop
  have hc₀ : Continuous fun y : Fin d → ℝ => radiusSq (x₀ - y) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hpos : ∀ y ∈ K, 0 < radiusSq (x₀ - y) := fun y hy => by
    rw [← radius_sq]
    refine pow_pos (lt_of_le_of_ne (radius_nonneg _) fun h => hx ?_) 2
    rwa [sub_eq_zero.1 (radius_eq_zero.1 h.symm)]
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' hc₀.continuousOn hpos
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc₀.continuousOn
  refine ⟨√m / 2, by positivity, |M| + 1, hK.eventually_forall_of_forall_eventually fun y hy => ?_⟩
  have h1 : 2 * (√m / 2) ^ 2 < radiusSq (x₀ - y) := by
    rw [div_pow, Real.sq_sqrt hm.le]
    linarith [hle y hy]
  have h2 : radiusSq (x₀ - y) < (|M| + 1) ^ 2 := by
    have h3 : radiusSq (x₀ - y) ≤ |M| :=
      (le_abs_self _).trans ((hM y hy).trans (le_abs_self M))
    have h4 : |M| + 1 ≤ (|M| + 1) ^ 2 :=
      le_self_pow₀ (le_add_of_nonneg_left (abs_nonneg M)) two_ne_zero
    linarith
  exact ((hc.tendsto (x₀, y)).eventually_const_lt h1).and
    ((hc.tendsto (x₀, y)).eventually_lt_const h2)

end PhysicsMath.Mathematics
