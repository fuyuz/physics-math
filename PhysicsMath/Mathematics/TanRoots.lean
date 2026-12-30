module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The smallest root of `tan ax tan bx = r`, and `tan x / x → 1`

The equation is written without quotients, `sin ax sin bx = r cos ax cos bx`. Pure analysis; no
physical assumption is used.

## Main results
- `tendsto_tan_div`: `tan x / x → 1` at `0`
- `exists_isLeast_sin_mul_sin`: the smallest positive root `k`, with `k < π/(2 max a b)` and
  `k² a b < r`
- `tendsto_sInf_sin_mul_sin`: `k² a b / r → 1` for `r → 0`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `tan x / x → 1` for `x → 0`, `x ≠ 0`. -/
theorem tendsto_tan_div : Tendsto (fun x => tan x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt tan 1 0 := by
    simpa using hasDerivAt_tan (x := 0) (by rw [cos_zero]; exact one_ne_zero)
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr fun x => ?_
  rw [slope_def_field, tan_zero, sub_zero, sub_zero]

/-- The positive roots of `sin ax sin bx = r cos ax cos bx`. -/
def tanRoots (a b r : ℝ) : Set ℝ :=
  {k | 0 < k ∧ sin (k * a) * sin (k * b) = r * (cos (k * a) * cos (k * b))}

variable {a b r : ℝ}

/-- Below `π/(2 max a b)` the angles `ka`, `kb` are acute. -/
private theorem angles (ha : 0 < a) {k : ℝ} (hk : 0 < k)
    (h : k < π / (2 * max a b)) : k * a < π / 2 ∧ k * b < π / 2 := by
  have hm : 0 < max a b := lt_max_of_lt_left ha
  have h1 : k * max a b < π / 2 := by
    have := (lt_div_iff₀ (mul_pos two_pos hm)).1 h
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left a b) hk.le).trans_lt h1,
    (mul_le_mul_of_nonneg_left (le_max_right a b) hk.le).trans_lt h1⟩

private theorem mul_lt_of_mem (ha : 0 < a) (hb : 0 < b) {k : ℝ} (h : k ∈ tanRoots a b r)
    (hk : k < π / (2 * max a b)) : k ^ 2 * (a * b) < r := by
  obtain ⟨h0, he⟩ := h
  obtain ⟨h1, h2⟩ := angles ha h0 hk
  have c1 : 0 < cos (k * a) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_pos h0 ha, pi_pos], h1⟩
  have c2 : 0 < cos (k * b) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_pos h0 hb, pi_pos], h2⟩
  have t1 := lt_tan (mul_pos h0 ha) h1
  have t2 := lt_tan (mul_pos h0 hb) h2
  have e : tan (k * a) * tan (k * b) = r := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_mul_div_comm, he,
      mul_div_cancel_right₀ _ (mul_pos c1 c2).ne']
  rw [← e, show k ^ 2 * (a * b) = (k * a) * (k * b) by ring]
  exact mul_lt_mul'' t1 t2 (mul_pos h0 ha).le (mul_pos h0 hb).le

/-- **The smallest positive root** exists; it lies below `π/(2 max a b)`, and `k² a b < r`. -/
theorem exists_isLeast_sin_mul_sin (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∃ k, IsLeast (tanRoots a b r) k ∧ k < π / (2 * max a b) ∧ k ^ 2 * (a * b) < r := by
  set K := π / (2 * max a b) with hK
  have hm : 0 < max a b := lt_max_of_lt_left ha
  have hK0 : 0 < K := div_pos pi_pos (mul_pos two_pos hm)
  set g : ℝ → ℝ := fun k => sin (k * a) * sin (k * b) - r * (cos (k * a) * cos (k * b)) with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hKm : K * max a b = π / 2 := by
    rw [hK]
    field_simp
  have hKa : K * a ≤ π / 2 := hKm ▸ mul_le_mul_of_nonneg_left (le_max_left a b) hK0.le
  have hKb : K * b ≤ π / 2 := hKm ▸ mul_le_mul_of_nonneg_left (le_max_right a b) hK0.le
  have hsa : 0 < sin (K * a) :=
    sin_pos_of_pos_of_lt_pi (mul_pos hK0 ha) (by linarith [pi_pos])
  have hsb : 0 < sin (K * b) :=
    sin_pos_of_pos_of_lt_pi (mul_pos hK0 hb) (by linarith [pi_pos])
  have hcz : cos (K * a) * cos (K * b) = 0 := by
    rcases max_choice a b with h | h
    · rw [h] at hKm
      rw [hKm, cos_pi_div_two, zero_mul]
    · rw [h] at hKm
      rw [hKm, cos_pi_div_two, mul_zero]
  have g0 : g 0 < 0 := by simpa [hg] using hr
  have gK : 0 < g K := by
    simp only [hg, hcz, mul_zero, sub_zero]
    exact mul_pos hsa hsb
  obtain ⟨k₁, hk₁, hk₁0⟩ := intermediate_value_Ioo hK0.le hgc.continuousOn ⟨g0, gK⟩
  have hroot : ∀ k, k ∈ tanRoots a b r ↔ 0 < k ∧ g k = 0 := fun k => by
    simp only [tanRoots, mem_ofPred_eq, hg, sub_eq_zero]
  -- the set of roots up to `k₁` is compact
  set S : Set ℝ := Icc 0 k₁ ∩ g ⁻¹' {0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hgc)
  have hSn : S.Nonempty := ⟨k₁, ⟨hk₁.1.le, le_rfl⟩, hk₁0⟩
  obtain ⟨k, hk, hmin⟩ := hSc.exists_isLeast hSn
  have hk0 : 0 < k := by
    refine hk.1.1.lt_of_ne fun h => ?_
    have : g k = 0 := hk.2
    rw [← h] at this
    exact g0.ne this
  have hkK : k < K := hk.1.2.trans_lt hk₁.2
  have hmem : k ∈ tanRoots a b r := (hroot k).2 ⟨hk0, hk.2⟩
  refine ⟨k, ⟨hmem, fun k' hk' => ?_⟩, hkK, mul_lt_of_mem ha hb hmem hkK⟩
  obtain ⟨h0', hg'⟩ := (hroot k').1 hk'
  rcases le_total k' k₁ with h | h
  · exact hmin ⟨⟨h0'.le, h⟩, hg'⟩
  · exact hk.1.2.trans h

/-- **For `r → 0`** the smallest root obeys `k² a b / r → 1`. -/
theorem tendsto_sInf_sin_mul_sin (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r => sInf (tanRoots a b r) ^ 2 * (a * b) / r) (𝓝[>] 0) (𝓝 1) := by
  set k : ℝ → ℝ := fun r => sInf (tanRoots a b r) with hk
  have key : ∀ r, 0 < r → IsLeast (tanRoots a b r) (k r) ∧ k r < π / (2 * max a b) ∧
      k r ^ 2 * (a * b) < r := fun r hr => by
    obtain ⟨k', h1, h2, h3⟩ := exists_isLeast_sin_mul_sin ha hb hr
    have e : k r = k' := h1.csInf_eq
    exact ⟨e ▸ h1, e ▸ h2, e ▸ h3⟩
  have hab := mul_pos ha hb
  have h0 : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun r => √(r / (a * b))) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun r => √(r / (a * b)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [self_mem_nhdsWithin] with r hr using (key r hr).1.1.1.le
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hab]
      exact (key r hr).2.2.le
  have hlim : ∀ c : ℝ, 0 < c → Tendsto (fun r => tan (k r * c) / (k r * c)) (𝓝[>] 0) (𝓝 1) := by
    intro c hc
    refine tendsto_tan_div.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using h0.mul_const c
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (mul_pos (key r hr).1.1.1 hc).ne'
  have h := ((hlim a ha).mul (hlim b hb)).inv₀ (by norm_num)
  rw [mul_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨⟨⟨h1, he⟩, -⟩, h2, -⟩ := key r hr
  obtain ⟨a1, a2⟩ := angles ha h1 h2
  have c1 : 0 < cos (k r * a) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_pos h1 ha, pi_pos], a1⟩
  have c2 : 0 < cos (k r * b) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_pos h1 hb, pi_pos], a2⟩
  have e : tan (k r * a) * tan (k r * b) = r := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_mul_div_comm, he,
      mul_div_cancel_right₀ _ (mul_pos c1 c2).ne']
  rw [div_mul_div_comm, e, inv_div]
  change k r * a * (k r * b) / r = k r ^ 2 * (a * b) / r
  ring

end PhysicsMath.Mathematics
