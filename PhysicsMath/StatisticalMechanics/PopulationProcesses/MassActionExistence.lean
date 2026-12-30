module

public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.CountingProcess
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# Mass action has solutions for all times if a mass is conserved

A conserved mass bounds every concentration, so no solution escapes to infinity.

## Physical assumptions
The law of mass action (`ReactionNetworks/Postulates.lean`).

## Main results
- `exists_obeysMassAction_of_conservedMass`: from every nonnegative initial state there is a
  solution for all `t ≥ 0`
- `le_of_obeysMassAction`: every concentration stays below the mass divided by its weight
-/

@[expose] public section

open Set
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization Mathematics

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ] {N : Network σ ρ} {m c₀ : σ → ℝ}
  {c : ℝ → σ → ℝ} {t : ℝ}

/-- **Every concentration is at most the mass divided by its weight.** -/
theorem le_of_obeysMassAction (hN : IsConservedMass N m) (hc : N.ObeysMassAction c)
    (h0 : ∀ s, 0 ≤ c 0 s) (ht : 0 ≤ t) (s : σ) : c t s ≤ (∑ u, m u * c 0 u) / m s := by
  rw [le_div_iff₀' (hN.1 s), ← hc.conservation_law hN.2 ht]
  exact Finset.single_le_sum (f := fun u => m u * c t u)
    (fun u _ => mul_nonneg (hN.1 u).le (hc.nonneg h0 ht u)) (Finset.mem_univ s)

/-- **With a conserved mass the law of mass action has a solution for all `t ≥ 0`** from every
nonnegative initial state. -/
theorem exists_obeysMassAction_of_conservedMass (hN : IsConservedMass N m)
    (hc₀ : ∀ s, 0 ≤ c₀ s) : ∃ c : ℝ → σ → ℝ, c 0 = c₀ ∧ N.ObeysMassAction c := by
  set μ : ℝ := ∑ u, m u * c₀ u with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun u _ => mul_nonneg (hN.1 u).le (hc₀ u)
  set M : ℝ := ∑ s, μ / m s with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun s _ => div_nonneg hμ0 (hN.1 s).le
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    N.contDiff_massActionField.locallyLipschitz hM0
  obtain ⟨Z, _, hZ0, hZ⟩ := exists_isTame_flow (P := σ → ℝ)
    (b := fun _ x => N.massActionField (boxClip M x)) (K := L)
    (hL.continuous.comp continuous_snd) fun _ => hL
  set c : ℝ → σ → ℝ := fun t => Z t c₀ with hc
  have hc0 : c 0 = c₀ := hZ0 c₀
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (N.massActionField (boxClip M (c t))) (Ici 0) t :=
    fun t _ => (hZ c₀ t).hasDerivWithinAt
  have hq : IsQuasipositive fun x => N.massActionField (boxClip M x) :=
    N.isQuasipositive_massActionField.comp_boxClip hM0
  have hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ c t s := fun t ht s =>
    nonneg_of_quasipositive hL.locallyLipschitz hq hd (hc0 ▸ hc₀) ht s
  -- the clipped field conserves the mass too, so the cut-off is never reached
  have hmass : ∀ t, 0 ≤ t → ∑ s, m s * c t s = μ := fun t ht => by
    have hdm : ∀ u ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u => ∑ s, m s * c u s) 0 (Ici 0) u := fun u hu => by
      refine (HasDerivWithinAt.fun_sum fun s _ =>
        (hasDerivWithinAt_pi.mp (hd u hu) s).const_mul (m s)).congr_deriv ?_
      simp only [Network.massActionField, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [mul_left_comm (m _), ← Finset.mul_sum, hN.2 r, mul_zero]
    have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu => (hdm u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun u hu => (hdm u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩
    rw [h, hc0]
  have hle : ∀ t, 0 ≤ t → ∀ s, c t s ≤ M := fun t ht s => by
    have h1 : c t s ≤ μ / m s := by
      rw [le_div_iff₀' (hN.1 s), ← hmass t ht]
      exact Finset.single_le_sum (f := fun u => m u * c t u)
        (fun u _ => mul_nonneg (hN.1 u).le (hnn t ht u)) (Finset.mem_univ s)
    exact h1.trans (Finset.single_le_sum (f := fun s => μ / m s)
      (fun u _ => div_nonneg hμ0 (hN.1 u).le) (Finset.mem_univ s))
  refine ⟨c, hc0, fun t ht => ?_⟩
  have hclip : boxClip M (c t) = c t := boxClip_eq_self (hnn t ht) (hle t ht)
  exact hclip ▸ hd t ht

end PhysicsMath.StatisticalMechanics.PopulationProcesses
