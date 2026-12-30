module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Fekete's lemma for a function of a real variable

A continuous subadditive function on `[0, ∞)` whose quotient `g t / t` is bounded below has
`g t / t → inf`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_div_of_subadditive_of_continuousOn`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Fekete's lemma** on the half line. -/
theorem tendsto_div_of_subadditive_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hsub : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) ≤ g s + g t)
    (hbdd : BddBelow ((fun t => g t / t) '' Ioi 0)) :
    Tendsto (fun t => g t / t) atTop (𝓝 (sInf ((fun t => g t / t) '' Ioi 0))) := by
  set l := sInf ((fun t => g t / t) '' Ioi 0) with hl
  have hne : ((fun t => g t / t) '' Ioi 0).Nonempty := Set.Nonempty.image _ nonempty_Ioi
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  obtain ⟨_, ⟨s, (hs : 0 < s), rfl⟩, hsa⟩ := exists_lt_of_csInf_lt hne ha
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := s)).bddAbove_image
    (hg.mono Icc_subset_Ici_self)
  have hn : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → g (n * s + r) ≤ n * g s + g r := by
    intro n r hr
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hsub s (n * s + r) hs.le (by positivity)
      have e : s + (n * s + r) = (n + 1 : ℕ) * s + r := by push_cast; ring
      rw [e] at h
      push_cast at h ⊢
      linarith
  -- `g t / t` is at most `g s / s` up to an error of order `1 / t`
  have hbound : ∀ t, 0 < t → g t / t ≤ g s / s + (M + |g s|) / t := by
    intro t ht
    set n := ⌊t / s⌋₊
    set r := t - n * s with hr
    have h1 : (n : ℝ) ≤ t / s := Nat.floor_le (by positivity)
    have h2 : t / s < n + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hs] at h1
    rw [div_lt_iff₀ hs] at h2
    have hr0 : 0 ≤ r := by linarith
    have hrs : r ≤ s := by linarith
    have h3 := hn n r hr0
    rw [show (n : ℝ) * s + r = t by rw [hr]; ring] at h3
    have h4 : g r ≤ M := hM ⟨r, ⟨hr0, hrs⟩, rfl⟩
    have h5 : (n : ℝ) * g s ≤ t * (g s / s) + |g s| := by
      have e : (n : ℝ) * g s = t * (g s / s) - r / s * g s := by
        rw [hr]
        field_simp
        ring
      have h6 : |r / s * g s| ≤ |g s| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hs.le)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hs).mpr hrs)
      linarith [(abs_le.mp h6).1]
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', mul_comm (g s / s)]
    linarith
  have h0 : Tendsto (fun t => g s / s + (M + |g s|) / t) atTop (𝓝 (g s / s + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h0
  filter_upwards [h0.eventually_lt_const hsa, eventually_gt_atTop 0] with t h1 ht
  exact (hbound t ht).trans_lt h1

end PhysicsMath.Mathematics
