module

public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.ComplexBalance

/-!
# Solutions exist for all times if a complex balanced state exists

In general a solution of the law of mass action need not exist for all times (`2X → 3X`). With a
positive complex balanced state the free energy keeps it bounded.

## Physical assumptions
The law of mass action (`Postulates.lean`).

## Main results
- `exists_obeysMassAction_of_complexBalanced`: from every positive initial state there is a
  solution for all `t ≥ 0`
-/

@[expose] public section

open Set Real
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.SelfOrganization.Network

open Mathematics

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ] {N : Network σ ρ} {cs c₀ : σ → ℝ}

/-- **With a positive complex balanced state, the law of mass action has a solution for all
`t ≥ 0`** from every positive initial state. -/
theorem exists_obeysMassAction_of_complexBalanced (hcs : ∀ s, 0 < cs s)
    (hbal : N.IsComplexBalanced cs) (hc₀ : ∀ s, 0 < c₀ s) :
    ∃ c : ℝ → σ → ℝ, c 0 = c₀ ∧ N.ObeysMassAction c := by
  set g := relEntropy cs c₀ with hg
  have hg0 : 0 ≤ g := relEntropy_nonneg hcs fun s => (hc₀ s).le
  set M : ℝ := g + exp 2 * ∑ s, cs s + 1 with hM
  have hsum : 0 ≤ ∑ s, cs s := Finset.sum_nonneg fun s _ => (hcs s).le
  have hM0 : 0 ≤ M := by positivity
  -- the free energy bounds every concentration strictly below `M`
  have hbound : ∀ x : σ → ℝ, (∀ s, 0 ≤ x s) → relEntropy cs x ≤ g → ∀ s, x s < M := by
    intro x hx h s
    have h1 := relEntropyTerm_le (hcs s) (hx s)
    have h2 : relEntropyTerm (cs s) (x s) ≤ relEntropy cs x :=
      Finset.single_le_sum (f := fun s => relEntropyTerm (cs s) (x s))
        (fun u _ => relEntropyTerm_nonneg (hcs u) (hx u)) (Finset.mem_univ s)
    have h3 : exp 2 * cs s ≤ exp 2 * ∑ s, cs s := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun u _ => (hcs u).le) (Finset.mem_univ s)) (exp_pos _).le
    rw [hM]
    linarith
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    N.contDiff_massActionField.locallyLipschitz hM0
  obtain ⟨Z, _, hZ0, hZ⟩ := exists_isTame_flow (P := σ → ℝ)
    (b := fun _ x => N.massActionField (boxClip M x)) (K := L)
    (hL.continuous.comp continuous_snd) fun _ => hL
  set c : ℝ → σ → ℝ := fun t => Z t c₀ with hc
  have hc0 : c 0 = c₀ := hZ0 c₀
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (N.massActionField (boxClip M (c t))) (Ici 0) t :=
    fun t _ => (hZ c₀ t).hasDerivWithinAt
  have hcont : Continuous c := continuous_iff_continuousAt.mpr fun t => (hZ c₀ t).continuousAt
  have hq : IsQuasipositive fun x => N.massActionField (boxClip M x) :=
    N.isQuasipositive_massActionField.comp_boxClip hM0
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < c t s := fun t ht s =>
    pos_of_quasipositive hL.locallyLipschitz hq hd (hc0 ▸ fun u => (hc₀ u).le) le_rfl ht
      (hc0 ▸ hc₀ s)
  -- the cut-off is never reached
  have hlt : ∀ t, 0 ≤ t → ∀ s, c t s < M := by
    by_contra h
    set B : Set ℝ := Ici 0 ∩ ⋃ s, {t | M ≤ c t s} with hB
    have hBc : IsClosed B := isClosed_Ici.inter (isClosed_iUnion_of_finite fun s =>
      isClosed_le continuous_const ((continuous_apply s).comp hcont))
    have hBne : B.Nonempty := by
      simp only [not_forall, not_lt] at h
      obtain ⟨t, ht, s, hs⟩ := h
      exact ⟨t, ht, mem_iUnion.mpr ⟨s, hs⟩⟩
    have hBb : BddBelow B := ⟨0, fun t ht => ht.1⟩
    obtain ⟨ht0, htm⟩ := hBc.csInf_mem hBne hBb
    set τ := sInf B with hτ
    obtain ⟨s, hs⟩ := mem_iUnion.mp htm
    have hbefore : ∀ t ∈ Ico 0 τ, ∀ u, c t u < M := fun t ht u => by
      by_contra h'
      exact notMem_of_lt_csInf ht.2 hBb ⟨ht.1, mem_iUnion.mpr ⟨u, not_lt.mp h'⟩⟩
    have h0M : ∀ u, c 0 u < M := fun u => by
      rw [hc0]
      exact hbound c₀ (fun u => (hc₀ u).le) le_rfl u
    have hτ0 : 0 < τ := lt_of_le_of_ne ht0 fun h' => (h0M s).not_ge (h' ▸ hs)
    have hle : ∀ t ∈ Icc 0 τ, ∀ u, c t u ≤ M := fun t ht u => by
      have hsub : Icc 0 τ ⊆ {t | c t u ≤ M} := by
        rw [← closure_Ico hτ0.ne]
        exact closure_minimal (fun t ht => (hbefore t ht u).le)
          (isClosed_le ((continuous_apply u).comp hcont) continuous_const)
      exact hsub ht
    have hdG : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => relEntropy cs (c t))
        (N.dissipation cs (c t)) (Icc 0 τ) t := fun t ht => by
      refine HasDerivWithinAt.fun_sum fun u _ => ?_
      have hu := hasDerivWithinAt_pi.mp (hd t ht.1) u
      rw [boxClip_eq_self (fun v => (hpos t ht.1 v).le) (hle t ht)] at hu
      refine ((hasDerivAt_relEntropyTerm (cs u) (hpos t ht.1 u).ne').comp_hasDerivWithinAt
        (h := fun τ => c τ u) t (hu.mono Icc_subset_Ici_self)).congr_deriv ?_
      rw [mul_comm]
    have hanti : AntitoneOn (fun t => relEntropy cs (c t)) (Icc 0 τ) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => N.dissipation cs (c t))
        (convex_Icc 0 τ) (fun t ht => (hdG t ht).continuousWithinAt)
        (fun t ht => (hdG t (interior_subset ht)).mono interior_subset)
        fun t ht => dissipation_nonpos hcs hbal (hpos t (interior_subset ht).1)
    have hG := hanti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
    simp only [hc0] at hG
    exact (hbound (c τ) (fun u => (hpos τ ht0 u).le) hG s).not_ge hs
  refine ⟨c, hc0, fun t ht => ?_⟩
  have h := hd t ht
  rwa [boxClip_eq_self (fun v => (hpos t ht v).le) fun v => (hlt t ht v).le] at h

end PhysicsMath.StatisticalMechanics.SelfOrganization.Network
