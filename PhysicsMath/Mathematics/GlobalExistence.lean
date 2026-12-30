module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Clopen
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# Global solutions from an a priori bound

`z' = F(z)` with a `C¹` field on a finite dimensional space has a solution for all times if every
solution that stays in the ball of radius `R + 1` stays in the ball of radius `R`. Pure analysis; no
physical assumption is used.

## Main results
- `exists_forall_hasDerivAt_of_apriori`
-/

@[expose] public section

open Set Filter Metric
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global existence from an a priori bound**: if a solution of `z' = F(z)`, `z(0) = x₀`, during
an open interval around `0` cannot reach the norm `R + 1` without having left the ball of radius
`R` first, then there is a solution for all times, and it stays in this ball. -/
theorem exists_forall_hasDerivAt_of_apriori {F : E → E} (hF : ContDiff ℝ 1 F) {x₀ : E} {R : ℝ}
    (h₀ : ‖x₀‖ ≤ R)
    (hap : ∀ (z : ℝ → E) (u : Set ℝ), IsOpen u → IsPreconnected u → (0 : ℝ) ∈ u → z 0 = x₀ →
      (∀ t ∈ u, HasDerivAt z (F (z t)) t) → (∀ t ∈ u, ‖z t‖ ≤ R + 1) → ∀ t ∈ u, ‖z t‖ ≤ R) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ ∀ t, HasDerivAt z (F (z t)) t ∧ ‖z t‖ ≤ R := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- cut the field off outside the ball of radius `R + 1`
  obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) (R + 1)) (isCompact_closedBall (0 : E) (R + 1))
  obtain ⟨G, hG, hFG⟩ := hK.extend_finite_dimension
  obtain ⟨Z, -, hZ0, hZ⟩ := exists_isTame_flow (P := E) (b := fun _ => G)
    (hG.continuous.comp continuous_snd) fun _ => hG
  set z : ℝ → E := fun t => Z t x₀ with hz
  have hzd : ∀ t, HasDerivAt z (G (z t)) t := fun t => hZ x₀ t
  have hz0 : z 0 = x₀ := hZ0 _
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hzd t).continuousAt
  have hsol : ∀ t, ‖z t‖ ≤ R + 1 → HasDerivAt z (F (z t)) t := fun t ht =>
    (hFG (mem_closedBall_zero_iff.2 ht)).symm ▸ hzd t
  -- the solution stays in the ball of radius `R` for all times
  set T : Set ℝ := {t | ∀ s ∈ uIcc 0 t, ‖z s‖ ≤ R} with hT
  have hT0 : (0 : ℝ) ∈ T := by
    intro s hs
    rw [uIcc_self, mem_singleton_iff] at hs
    rwa [hs, hz0]
  have hgood : IsClosed {s | ‖z s‖ ≤ R} := isClosed_le hzc.norm continuous_const
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun t ht s hs => ?_
    rw [← segment_eq_uIcc, segment_eq_image] at hs
    obtain ⟨lam, hlam, rfl⟩ := hs
    have h : closure T ⊆ (fun x => lam * x) ⁻¹' {s | ‖z s‖ ≤ R} := by
      refine closure_minimal (fun x hx => hx _ ?_) (hgood.preimage (continuous_const_mul lam))
      rw [← segment_eq_uIcc, segment_eq_image]
      exact ⟨lam, hlam, by simp⟩
    simpa using h ht
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    -- an open interval around `[0, t]` on which the solution stays in the larger ball
    have hsub : uIcc 0 t ⊆ {s | ‖z s‖ < R + 1} := fun s hs => (ht s hs).trans_lt (lt_add_one _)
    obtain ⟨δ, hδ, hth⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
      (isOpen_lt hzc.norm continuous_const) hsub
    set u : Set ℝ := Ioo (min 0 t - δ) (max 0 t + δ) with hu
    have hubox : u ⊆ {s | ‖z s‖ < R + 1} := by
      intro s hs
      refine hth (mem_thickening_iff.2 ?_)
      refine ⟨max (min 0 t) (min (max 0 t) s), ⟨le_max_left _ _,
        max_le min_le_max (min_le_left _ _)⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := hs.1
      have h2 := hs.2
      have hmm : min (0 : ℝ) t ≤ max 0 t := min_le_max
      rcases le_total s (min 0 t) with h | h
      · rw [min_eq_right (h.trans hmm), max_eq_left h]
        constructor <;> linarith
      · rcases le_total s (max 0 t) with h' | h'
        · rw [min_eq_right h', max_eq_right h]
          constructor <;> linarith
        · rw [min_eq_left h', max_eq_right hmm]
          constructor <;> linarith
    have h0u : (0 : ℝ) ∈ u :=
      ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    have htu : t ∈ u :=
      ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
    have hgu := hap z u isOpen_Ioo isPreconnected_Ioo h0u hz0
      (fun s hs => hsol s (hubox hs).le) fun s hs => (hubox hs).le
    filter_upwards [isOpen_Ioo.mem_nhds htu] with x hx s hs
    exact hgu s (ordConnected_Ioo.uIcc_subset h0u hx hs)
  have hTu : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨0, hT0⟩
  have hall : ∀ t, ‖z t‖ ≤ R := fun t => (hTu ▸ mem_univ t : t ∈ T) t right_mem_uIcc
  exact ⟨z, hz0, fun t => ⟨hsol t ((hall t).trans (le_add_of_nonneg_right zero_le_one)), hall t⟩⟩

end PhysicsMath.Mathematics
