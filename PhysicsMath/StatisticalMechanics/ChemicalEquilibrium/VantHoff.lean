module

public import PhysicsMath.StatisticalMechanics.ChemicalEquilibrium.MassAction

/-!
# Van 't Hoff's equation

The equilibrium constant of `MassAction.lean` depends on the temperature as
**`d log K/dT = ΔU/T²`**, `ΔU = ∑ ν i (ε i + 3T/2)`: heating favours the side with more energy.

## Physical assumptions
Those of `MassAction.lean`.

## Main definitions
- `stateVolume`

## Main results
- `hasDerivAt_log_massActionConstant`: **van 't Hoff's equation**
- `extent_lt_extent_of_heating`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §101–§103
-/

@[expose] public section

open Real Set Filter PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

variable {ι : Type*} [Fintype ι] {N0 ε : ι → ℝ} {ν : ι → ℤ} {T V : ℝ}

/-- `c = λ³/g` for particles of mass `M i` with `g i` internal states: the volume per state at the
temperature `T`. -/
noncomputable def stateVolume (M g : ι → ℝ) (h T : ℝ) (i : ι) : ℝ :=
  thermalWavelength (M i) h T⁻¹ ^ 3 / g i

omit [Fintype ι] in
theorem stateVolume_pos {M g : ι → ℝ} {h : ℝ} (hM : ∀ i, 0 < M i) (hg : ∀ i, 0 < g i)
    (hh : 0 < h) (hT : 0 < T) (i : ι) : 0 < stateVolume M g h T i :=
  div_pos (pow_pos (thermalWavelength_pos (hM i) hh (inv_pos.2 hT)) 3) (hg i)

/-- **Van 't Hoff's equation**: `d log K/dT = ΔU/T²` with `ΔU = ∑ ν i (ε i + 3T/2)`. -/
theorem hasDerivAt_log_massActionConstant {M g : ι → ℝ} {h : ℝ} (hM : ∀ i, 0 < M i)
    (hg : ∀ i, 0 < g i) (hh : 0 < h) (hT : 0 < T) :
    HasDerivAt (fun τ => log (massActionConstant (stateVolume M g h τ) ε ν τ))
      ((∑ i, ν i * (ε i + 3 / 2 * T)) / T ^ 2) T := by
  set A : ℝ := ∑ i, ν i * (log (g i) - 3 * log h + 3 / 2 * log (2 * π * M i)) with hA
  set B : ℝ := ∑ i, (ν i : ℝ) with hB
  set E : ℝ := ∑ i, ν i * ε i with hE
  have key : ∀ τ, 0 < τ → log (massActionConstant (stateVolume M g h τ) ε ν τ)
      = A + 3 / 2 * B * log τ - E / τ := fun τ hτ => by
    have hc := stateVolume_pos hM hg hh hτ
    rw [massActionConstant,
      log_mul (Finset.prod_pos fun i _ => zpow_pos (inv_pos.2 (hc i)) _).ne' (exp_ne_zero _),
      log_exp, log_prod fun i _ => (zpow_pos (inv_pos.2 (hc i)) _).ne']
    have h1 : ∀ i, log ((stateVolume M g h τ i)⁻¹ ^ ν i)
        = ν i * (log (g i) - 3 * log h + 3 / 2 * log (2 * π * M i))
          + 3 / 2 * (ν i) * log τ := fun i => by
      have h2 : 0 < 2 * π * M i * τ := by
        have := hM i
        positivity
      have hl := thermalWavelength_pos (hM i) hh (inv_pos.2 hτ)
      have h3 : log (thermalWavelength (M i) h τ⁻¹)
          = log h - (log (2 * π * M i) + log τ) / 2 := by
        rw [thermalWavelength, div_inv_eq_mul, log_div hh.ne' (sqrt_pos.mpr h2).ne',
          log_sqrt h2.le, log_mul (by have := hM i; positivity) hτ.ne']
      rw [log_zpow, stateVolume, inv_div, log_div (hg i).ne' (pow_ne_zero 3 hl.ne'), log_pow, h3]
      push_cast
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hA, ← hB, ← hE]
    ring
  have hd := (((hasDerivAt_log hT.ne').const_mul (3 / 2 * B)).const_add A).sub
    ((hasDerivAt_const T E).fun_div (hasDerivAt_id T) hT.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hT] with τ hτ
    rw [key τ hτ, Pi.sub_apply, id_eq]
  · have h1 : ∑ i, (ν i : ℝ) * (ε i + 3 / 2 * T) = E + 3 / 2 * T * B := by
      rw [hE, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, id_eq]
    have := hT.ne'
    field_simp
    ring

/-- **Heating favours the side with more energy**: if `ΔU = ∑ ν i (ε i + 3T/2) > 0` between two
temperatures, the equilibrium extent is larger at the higher one. -/
theorem extent_lt_extent_of_heating {M g : ι → ℝ} {h T₁ T₂ ξ₁ ξ₂ : ℝ}
    (hM : ∀ i, 0 < M i) (hg : ∀ i, 0 < g i) (hh : 0 < h) (hν : ∀ i, ν i ≠ 0) (hV : 0 < V)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : ∀ T ∈ Icc T₁ T₂, 0 < ∑ i, ν i * (ε i + 3 / 2 * T))
    (h₁ : ∀ i, 0 < particleCount N0 ν i ξ₁) (h₂ : ∀ i, 0 < particleCount N0 ν i ξ₂)
    (hK₁ : reactionQuotient N0 ν V ξ₁ = massActionConstant (stateVolume M g h T₁) ε ν T₁)
    (hK₂ : reactionQuotient N0 ν V ξ₂ = massActionConstant (stateVolume M g h T₂) ε ν T₂) :
    ξ₁ < ξ₂ := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hU T₁ (left_mem_Icc.2 hT.le)
  have hpos : ∀ τ ∈ Icc T₁ T₂, 0 < τ := fun τ hτ => hT₁.trans_le hτ.1
  have hmono : StrictMonoOn (fun τ => log (massActionConstant (stateVolume M g h τ) ε ν τ))
      (Icc T₁ T₂) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun τ => (∑ i, ν i * (ε i + 3 / 2 * τ)) / τ ^ 2) (convex_Icc _ _)
      (fun τ hτ => (hasDerivAt_log_massActionConstant hM hg hh
        (hpos τ hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ => (hasDerivAt_log_massActionConstant hM hg hh
        (hpos τ (interior_subset hτ))).hasDerivWithinAt) fun τ hτ => ?_
    exact div_pos (hU τ (interior_subset hτ)) (pow_pos (hpos τ (interior_subset hτ)) 2)
  have h := hmono (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT
  have hK := (log_lt_log_iff (massActionConstant_pos (stateVolume_pos hM hg hh hT₁))
    (massActionConstant_pos (stateVolume_pos hM hg hh (hT₁.trans hT)))).1 h
  rw [← hK₁, ← hK₂] at hK
  exact (strictMonoOn_reactionQuotient hν hV).lt_iff_lt h₁ h₂ |>.1 hK

end PhysicsMath.StatisticalMechanics.ChemicalEquilibrium
