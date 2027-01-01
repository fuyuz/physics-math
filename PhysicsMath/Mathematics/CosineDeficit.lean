module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The angle of a cosine close to one

If `2(1 - Δ(d))/d² → L` as `d → 0+`, then for `L > 0` the values `Δ(d)` are cosines with
`arccos Δ(d)/d → √L`, and for `L < 0` they are larger than one. Pure analysis; no physical
assumption.

## Main results
- `eventually_one_lt_of_tendsto_deficit`
- `eventually_abs_lt_one_of_tendsto_deficit`, `tendsto_arccos_div_of_tendsto_deficit`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {Δ : ℝ → ℝ} {L : ℝ}

private theorem tendsto_one_sub (h : Tendsto (fun d => 2 * (1 - Δ d) / d ^ 2) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun d => 1 - Δ d) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun d : ℝ => d ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => d ^ 2 / 2) (𝓝 0) (𝓝 (0 ^ 2 / 2)) :=
      (tendsto_id.pow 2).div_const 2
    simpa using this.mono_left nhdsWithin_le_nhds
  have hm := h.mul hd
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have := hd.ne'
  field_simp

theorem eventually_one_lt_of_tendsto_deficit
    (h : Tendsto (fun d => 2 * (1 - Δ d) / d ^ 2) (𝓝[>] 0) (𝓝 L)) (hL : L < 0) :
    ∀ᶠ d in 𝓝[>] 0, 1 < Δ d := by
  filter_upwards [h.eventually_lt_const hL, self_mem_nhdsWithin] with d h1 (hd : 0 < d)
  rw [div_lt_iff₀ (pow_pos hd 2), zero_mul] at h1
  linarith

theorem eventually_abs_lt_one_of_tendsto_deficit
    (h : Tendsto (fun d => 2 * (1 - Δ d) / d ^ 2) (𝓝[>] 0) (𝓝 L)) (hL : 0 < L) :
    ∀ᶠ d in 𝓝[>] 0, |Δ d| < 1 := by
  filter_upwards [h.eventually_const_lt hL, self_mem_nhdsWithin,
    (tendsto_one_sub h).eventually_lt_const one_pos] with d h1 (hd : 0 < d) h2
  rw [lt_div_iff₀ (pow_pos hd 2), zero_mul] at h1
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem tendsto_arccos_div_of_tendsto_deficit
    (h : Tendsto (fun d => 2 * (1 - Δ d) / d ^ 2) (𝓝[>] 0) (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun d => Real.arccos (Δ d) / d) (𝓝[>] 0) (𝓝 √L) := by
  -- `arccos Δ = 2 arcsin √((1 - Δ)/2)`
  set s : ℝ → ℝ := fun d => √((1 - Δ d) / 2) with hs
  have hsd : Tendsto (fun d => s d / d) (𝓝[>] 0) (𝓝 (√L / 2)) := by
    have h1 : Tendsto (fun d => √(2 * (1 - Δ d) / d ^ 2) / 2) (𝓝[>] 0) (𝓝 (√L / 2)) :=
      h.sqrt.div_const 2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    have e : 2 * (1 - Δ d) / d ^ 2 = (2 / d) ^ 2 * ((1 - Δ d) / 2) := by
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos two_pos hd).le, hs]
    ring
  have hpos : ∀ᶠ d in 𝓝[>] 0, 0 < s d ∧ |Δ d| < 1 := by
    filter_upwards [eventually_abs_lt_one_of_tendsto_deficit h hL] with d hd
    exact ⟨Real.sqrt_pos.2 (half_pos (sub_pos.2 (abs_lt.1 hd).2)), hd⟩
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_one_sub h).div_const 2
    rw [zero_div] at this
    have h2 := this.sqrt
    rwa [Real.sqrt_zero] at h2
  have harc : Tendsto (fun x => Real.arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : HasDerivAt Real.arcsin 1 0 := by
      have := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
      simpa using this
    refine h1.tendsto_slope.congr fun x => ?_
    simp [slope_def_field]
  have hcomp : Tendsto (fun d => Real.arcsin (s d) / s d) (𝓝[>] 0) (𝓝 1) :=
    harc.comp (tendsto_nhdsWithin_iff.2 ⟨hs0, hpos.mono fun d hd => hd.1.ne'⟩)
  have hprod := (hcomp.mul hsd).const_mul 2
  have e2 : 2 * (1 * (√L / 2)) = √L := by ring
  rw [e2] at hprod
  refine hprod.congr' ?_
  filter_upwards [hpos] with d hd
  obtain ⟨h1, h2⟩ := abs_lt.1 hd.2
  have hsq : s d ^ 2 = (1 - Δ d) / 2 := Real.sq_sqrt (by linarith)
  have hs1 : s d ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hcos : Real.cos (2 * Real.arcsin (s d)) = Δ d := by
    rw [Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith [hd.1]) hs1, hsq]
    ring
  have ha : Real.arccos (Δ d) = 2 * Real.arcsin (s d) := by
    rw [← hcos, Real.arccos_cos]
    · exact mul_nonneg two_pos.le (Real.arcsin_nonneg.2 hd.1.le)
    · linarith [Real.arcsin_le_pi_div_two (s d)]
  rw [ha]
  have := hd.1.ne'
  field_simp

end PhysicsMath.Mathematics
