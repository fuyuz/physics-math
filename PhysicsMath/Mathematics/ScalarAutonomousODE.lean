module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Scalar autonomous differential equations

Solutions of `x' = f x` for one real unknown with a Lipschitz continuous `f`, defined at all
times. Pure analysis; no physical assumption is used.

## Main results
- `eq_const_of_eq_zero`: a solution that meets a zero of `f` is constant
- `lt_of_zero_above`, `gt_of_zero_below`: a solution never crosses a zero of `f`
- `monotone_or_antitone_of_autonomous`: a solution is monotone or antitone
- `exists_tendsto_of_bounded`: a bounded solution converges to a zero of `f`
-/

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {f x : ℝ → ℝ} {K : ℝ≥0}

/-- A solution that meets a zero of `f` is constant. -/
theorem eq_const_of_eq_zero (hf : LipschitzWith K f) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {c t₀ : ℝ} (hc : f c = 0) (h₀ : x t₀ = c) (t : ℝ) : x t = c := by
  have h := ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ) (K := K)
    (f := x) (g := fun _ => c) (t₀ := t₀) (fun _ => hf.lipschitzOnWith)
    (fun s => ⟨hx s, mem_univ _⟩) (fun s => ⟨(hasDerivAt_const s c).congr_deriv hc.symm,
      mem_univ _⟩) h₀
  exact congrFun h t

/-- A solution that starts below a zero of `f` stays below it. -/
theorem lt_of_zero_above (hf : LipschitzWith K f) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {c : ℝ} (hc : f c = 0) (h₀ : x 0 < c) (t : ℝ) : x t < c := by
  by_contra h
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h₀.le⟩ ⟨t, not_lt.mp h⟩
  exact h₀.ne (eq_const_of_eq_zero hf hx hc hs 0)

/-- A solution that starts above a zero of `f` stays above it. -/
theorem gt_of_zero_below (hf : LipschitzWith K f) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {c : ℝ} (hc : f c = 0) (h₀ : c < x 0) (t : ℝ) : c < x t := by
  by_contra h
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.mp h⟩ ⟨0, h₀.le⟩
  exact h₀.ne' (eq_const_of_eq_zero hf hx hc hs 0)

/-- **A solution of a scalar autonomous equation is monotone or antitone.** -/
theorem monotone_or_antitone_of_autonomous (hf : LipschitzWith K f)
    (hx : ∀ t, HasDerivAt x (f (x t)) t) : Monotone x ∨ Antitone x := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  have hfx : Continuous fun t => f (x t) := hf.continuous.comp hcont
  by_cases h0 : ∃ t₀, f (x t₀) = 0
  · obtain ⟨t₀, h⟩ := h0
    have hc : ∀ t, x t = x t₀ := eq_const_of_eq_zero hf hx h rfl
    exact Or.inl fun a b _ => ((hc a).trans (hc b).symm).le
  have hsign : (∀ t, 0 ≤ f (x t)) ∨ (∀ t, f (x t) ≤ 0) := by
    by_contra h
    rw [not_or, not_forall, not_forall] at h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h
    exact h0 (mem_range_of_exists_le_of_exists_ge hfx ⟨a, (not_le.mp ha).le⟩
      ⟨b, (not_le.mp hb).le⟩)
  have hd : Differentiable ℝ x := fun t => (hx t).differentiableAt
  exact hsign.imp (fun h => monotone_of_deriv_nonneg hd fun t => (hx t).deriv.symm ▸ h t)
    (fun h => antitone_of_deriv_nonpos hd fun t => (hx t).deriv.symm ▸ h t)

/-- The limit of a solution is a zero of `f`. -/
theorem eq_zero_of_tendsto_solution (hf : Continuous f) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {L : ℝ} (hL : Tendsto x atTop (𝓝 L)) : f L = 0 := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  have hmvt : ∀ t : ℝ, ∃ s ∈ Ioo t (t + 1), f (x s) = x (t + 1) - x t := fun t => by
    obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope x (fun s => f (x s)) (lt_add_one t)
      hcont.continuousOn fun s _ => hx s
    exact ⟨s, hs, by rw [h, add_sub_cancel_left, div_one]⟩
  choose s hs hfs using hmvt
  have hs' : Tendsto s atTop atTop := tendsto_atTop_mono (fun t => (hs t).1.le) tendsto_id
  have h1 : Tendsto (fun t => f (x (s t))) atTop (𝓝 (f L)) :=
    (hf.tendsto L).comp (hL.comp hs')
  have h2 : Tendsto (fun t => x (t + 1) - x t) atTop (𝓝 (L - L)) :=
    (hL.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hL
  rw [sub_self] at h2
  exact tendsto_nhds_unique (h1.congr hfs) h2

/-- **A bounded solution of a scalar autonomous equation converges to a zero of `f`.** -/
theorem exists_tendsto_of_bounded (hf : LipschitzWith K f) (hx : ∀ t, HasDerivAt x (f (x t)) t)
    {a b : ℝ} (ha : ∀ t, a ≤ x t) (hb : ∀ t, x t ≤ b) :
    ∃ L, f L = 0 ∧ Tendsto x atTop (𝓝 L) := by
  have h : ∃ L, Tendsto x atTop (𝓝 L) := by
    rcases monotone_or_antitone_of_autonomous hf hx with h | h
    · exact ⟨_, tendsto_atTop_ciSup h ⟨b, forall_mem_range.mpr hb⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf h ⟨a, forall_mem_range.mpr ha⟩⟩
  obtain ⟨L, hL⟩ := h
  exact ⟨L, eq_zero_of_tendsto_solution hf.continuous hx hL, hL⟩

end PhysicsMath.Mathematics
