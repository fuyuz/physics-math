module

public import PhysicsMath.Mathematics.ProjectionTransport

/-!
# Frames of a family of projections that depends on a parameter

A continuous periodic frame of `P t₀` on a strip extends to frames of `P t` for all `t` near `t₀`,
continuous in the parameter and the point. Pure mathematics; no physical assumption is used.

## Main results
- `exists_nhds_periodic_frame`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Set Filter
open scoped Real Matrix.Norms.L2Operator Topology

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Frames depend continuously on a parameter**: if `V₀` is a continuous periodic frame of
`P t₀` on `ℝ × [a, b]`, then for all `t` near `t₀` there is a continuous periodic frame of `P t`
there, continuous in `(t, k)`. -/
theorem exists_nhds_periodic_frame {T : Type*} [TopologicalSpace T]
    {P : T → ℝ × ℝ → Matrix n n ℂ} (hc : Continuous fun z : T × (ℝ × ℝ) => P z.1 z.2)
    (hh : ∀ t k, (P t k).IsHermitian) (hi : ∀ t k, P t k * P t k = P t k)
    (hper : ∀ t x y, P t (x + 2 * π, y) = P t (x, y)) {a b : ℝ} (hab : a ≤ b) {t₀ : T}
    {V₀ : ℝ × ℝ → Matrix n ι ℂ} (hV₀ : Continuous V₀)
    (hV₀p : ∀ x y, V₀ (x + 2 * π, y) = V₀ (x, y))
    (hf : ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P t₀ (x, y)) (V₀ (x, y))) :
    ∃ N : Set T, IsOpen N ∧ t₀ ∈ N ∧ ∃ V : T → ℝ × ℝ → Matrix n ι ℂ,
      (Continuous fun z : N × (ℝ × ℝ) => V z.1 z.2) ∧ ∀ t ∈ N,
        (∀ x y, V t (x + 2 * π, y) = V t (x, y))
          ∧ ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P t (x, y)) (V t (x, y)) := by
  set c : ℝ → ℝ := fun y => (projIcc a b hab y : ℝ) with hcl
  have hcm : ∀ y, c y ∈ Icc a b := fun y => (projIcc a b _ y).2
  have hcc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have hcy : ∀ y ∈ Icc a b, c y = y := fun y hy => by simp only [hcl, projIcc_of_mem _ hy]
  set d : ℝ × ℝ → ℝ × ℝ := fun k => (k.1, c k.2) with hd
  have hdc : Continuous d := continuous_fst.prodMk (hcc.comp continuous_snd)
  -- near `t₀` the projections are near on the whole strip
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ k : ℝ × ℝ, ‖P t (d k) - P t₀ (d k)‖ < 1 := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have h : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc a b, ‖P t k - P t₀ k‖ < 1 := by
      refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
      have hf : Continuous fun z : T × (ℝ × ℝ) => ‖P z.1 z.2 - P t₀ z.2‖ :=
        (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
      have h0 : ‖P t₀ k - P t₀ k‖ < 1 := by rw [sub_self, norm_zero]; exact one_pos
      exact (hf.tendsto (t₀, k)).eventually (Iio_mem_nhds h0)
    filter_upwards [h] with t ht k
    have hp : ∀ t, Function.Periodic (fun x => P t (x, c k.2)) (2 * π) := fun t x =>
      hper t x (c k.2)
    set x₀ := toIcoMod Real.two_pi_pos 0 k.1 with hx
    have hx₀ : x₀ ∈ Ico 0 (2 * π) := by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 k.1
    have e : ∀ t, P t (k.1, c k.2) = P t (x₀, c k.2) := fun t => by
      rw [hx, toIcoMod]
      exact ((hp t).sub_zsmul_eq _).symm
    have := ht (x₀, c k.2) ⟨Ico_subset_Icc_self hx₀, hcm _⟩
    simpa only [hd, e] using this
  obtain ⟨N, hN, hNo, ht₀⟩ := eventually_nhds_iff.1 hnear
  have hframe₀ : ∀ k, IsProjFrame (P t₀ (d k)) (V₀ (d k)) := fun k => hf _ _ (hcm _)
  have hnear' : ∀ t ∈ N, ∀ k, ‖P t (d k) - V₀ (d k) * (V₀ (d k))ᴴ‖ < 1 := fun t ht k => by
    rw [(hframe₀ k).proj]
    exact hN t ht k
  refine ⟨N, hNo, ht₀, fun t k => transportFrame (P t (d k)) (V₀ (d k)), ?_, fun t ht =>
    ⟨fun x y => ?_, fun x y hy => ?_⟩⟩
  · refine continuous_transportFrame (Y := N × (ℝ × ℝ))
      (hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk (hdc.comp continuous_snd)))
      (hV₀.comp (hdc.comp continuous_snd)) fun z => ?_
    exact posDef_compression (hh _ _) (hi _ _) (hframe₀ _).isometry (hnear' _ z.1.2 _)
  · have h1 : P t (d (x + 2 * π, y)) = P t (d (x, y)) := hper t x (c y)
    have h2 : V₀ (d (x + 2 * π, y)) = V₀ (d (x, y)) := hV₀p x (c y)
    simp only [h1, h2]
  · have h := isProjFrame_transport (hh t (d (x, y))) (hi t _) (hframe₀ (x, y)).isometry
      (hnear' t ht (x, y))
    have e : d (x, y) = (x, y) := by simp only [hd, hcy y hy]
    simpa only [e] using h

end PhysicsMath.Mathematics
