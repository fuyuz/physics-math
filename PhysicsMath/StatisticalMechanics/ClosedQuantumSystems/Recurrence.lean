module

public import PhysicsMath.Mathematics.PhaseRecurrence
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Spectrum

/-!
# Quantum recurrence: the state does not converge

The state of an isolated finite system returns arbitrarily close to its initial state, again and
again (Bocchieri and Loinger). Hence `ρ t` has no limit for `t → ∞` unless it is constant: the
equilibration of `Equilibration` can only hold at almost all times, or on average.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian.

## Main results
- `exists_forall_norm_evolve_add_sub_lt`: arbitrarily late almost periods
- `exists_norm_evolve_sub_lt`: **recurrence**, `‖ρ t - ρ 0‖ < ε` for some `t > t₀`
- `evolve_eq_of_tendsto`: if `ρ t` has a limit, it is constant

## Not covered
The recurrence time, which is enormous for a large system; infinite systems, whose spectrum need
not be discrete.

## References
- P. Bocchieri, A. Loinger, *Quantum recurrence theorem*, Phys. Rev. **107**, 337 (1957)
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H) (X : H →L[ℂ] H)

/-- **Almost periods**: there are arbitrarily late times `τ` such that the state at `s + τ` is
close to the state at `s`, for all `s` at once. -/
theorem exists_forall_norm_evolve_add_sub_lt {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) :
    ∃ τ > t₀, ∀ s,
      ‖evolve ħ (fun _ => Ham) X (s + τ) - evolve ħ (fun _ => Ham) X s‖ < ε := by
  set S := energies Ham ×ˢ energies Ham
  set Y : ℝ × ℝ → H →L[ℂ] H := fun p => eigenProj Ham p.1 * X * eigenProj Ham p.2
  set C : ℝ := ∑ p ∈ S, ‖Y p‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  obtain ⟨τ, hτ, h⟩ := exists_norm_exp_sub_one_lt (fun p : S => gapFreq ħ p.1) hδ t₀
  refine ⟨τ, hτ, fun s => ?_⟩
  have hdiff : evolve ħ (fun _ => Ham) X (s + τ) - evolve ħ (fun _ => Ham) X s
      = ∑ p ∈ S, (oscillation (gapFreq ħ p) s * (oscillation (gapFreq ħ p) τ - 1)) • Y p := by
    rw [evolve_eq_sum, evolve_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [oscillation_add, mul_sub, mul_one, sub_smul]
  have hle : ‖evolve ħ (fun _ => Ham) X (s + τ) - evolve ħ (fun _ => Ham) X s‖
      ≤ ε / (C + 1) * C := by
    rw [hdiff, hC, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_smul, norm_mul, norm_oscillation, one_mul]
    exact mul_le_mul_of_nonneg_right (h ⟨p, hp⟩).le (norm_nonneg _)
  refine hle.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one C) hε

/-- **Quantum recurrence**: the state comes back arbitrarily close to its initial value at
arbitrarily late times. -/
theorem exists_norm_evolve_sub_lt {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) :
    ∃ t > t₀, ‖evolve ħ (fun _ => Ham) X t - X‖ < ε := by
  obtain ⟨τ, hτ, h⟩ := exists_forall_norm_evolve_add_sub_lt ħ Ham X hε t₀
  refine ⟨τ, hτ, ?_⟩
  have h0 := h 0
  rwa [zero_add, evolve_zero] at h0

/-- **A state that has a limit for late times never changes.** -/
theorem evolve_eq_of_tendsto {L : H →L[ℂ] H}
    (hL : Tendsto (evolve ħ (fun _ => Ham) X) atTop (𝓝 L)) (s : ℝ) :
    evolve ħ (fun _ => Ham) X s = X := by
  have key : ∀ s, evolve ħ (fun _ => Ham) X s = L := fun s => by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    obtain ⟨τ, hτ, h⟩ := exists_forall_norm_evolve_add_sub_lt ħ Ham X (half_pos hε) (T - s)
    have h1 := hT (s + τ) (by linarith)
    have h2 := h s
    rw [← dist_eq_norm, dist_comm] at h2
    linarith [dist_triangle (evolve ħ (fun _ => Ham) X s)
      (evolve ħ (fun _ => Ham) X (s + τ)) L]
  have h0 := key 0
  rw [evolve_zero] at h0
  rw [key s, h0]

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
