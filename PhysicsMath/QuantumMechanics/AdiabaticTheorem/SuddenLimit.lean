module

public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic

/-!
# The sudden change

The opposite limit of the adiabatic theorem: if the Hamiltonian is changed in a time `T` that is
short compared with `ħ / ‖K‖`, the state has no time to change.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here.

## Main results
- `norm_propagator_apply_sub_le`: `‖U(t) ψ - ψ‖ ≤ (M t / ħ) ‖ψ‖` if `‖H(u)‖ ≤ M` for `u ≤ t`
- `norm_slowPropagator_apply_sub_le`: `‖U(T) ψ - ψ‖ ≤ (M T / ħ) ‖ψ‖` if `‖K s‖ ≤ M` for
  `0 ≤ s ≤ 1`

## References
- M. Born, V. Fock, *Beweis des Adiabatensatzes*, Z. Phys. **51**, 165 (1928)
-/

@[expose] public section

open Set

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In a time `t` a state changes by at most `M t / ħ`, where `M` bounds the Hamiltonian. -/
theorem norm_propagator_apply_sub_le {ħ M t : ℝ} {Ham : ℝ → Observable H} (hħ : 0 < ħ)
    (hcont : Continuous fun t => (Ham t : H →L[ℂ] H)) (ht : 0 ≤ t)
    (hM : ∀ u ∈ Icc 0 t, ‖(Ham u : H →L[ℂ] H)‖ ≤ M) (ψ : H) :
    ‖propagator ħ Ham t ψ - ψ‖ ≤ M * t / ħ * ‖ψ‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr ht))
  have hd : ∀ u, HasDerivAt (fun u => propagator ħ Ham u ψ)
      (generator ħ Ham u (propagator ħ Ham u ψ)) u := fun u =>
    ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_propagator (ħ := ħ) hcont u)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun u _ => (hd u).hasDerivWithinAt) (C := M / ħ * ‖ψ‖) (fun u hu => by
      have hUψ : ‖propagator ħ Ham u ψ‖ = ‖ψ‖ :=
        ContinuousLinearMap.norm_map_of_mem_unitary (𝕜 := ℂ) (u := propagator ħ Ham u)
          (Unitary.mem_iff.mpr ⟨star_propagator_mul_self hcont u,
            PhysicsMath.Mathematics.mul_star_self_eq_one_of_hasDerivAt
              (continuous_generator hcont) (fun s => star_generator s)
              (hasDerivAt_propagator hcont) propagator_zero hu.1⟩) ψ
      have hg : ‖generator ħ Ham u‖ ≤ M / ħ := by
        rw [generator, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hħ.le, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hM u (Ico_subset_Icc_self hu)) hħ.le
      rw [← hUψ]
      exact (generator ħ Ham u).le_of_opNorm_le hg _) t (right_mem_Icc.mpr ht)
  rw [propagator_zero, one_apply_eq_self, sub_zero] at hmv
  exact hmv.trans_eq (by ring)

/-- **The sudden change**: if the family `K s`, `0 ≤ s ≤ 1`, is run through in a short time `T`,
the state stays as it is, up to `M T / ħ`. -/
theorem norm_slowPropagator_apply_sub_le {ħ M T : ℝ} {K : ℝ → Observable H} (hħ : 0 < ħ)
    (hK : Continuous fun s => (K s : H →L[ℂ] H)) (hT : 0 < T)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖(K s : H →L[ℂ] H)‖ ≤ M) (ψ : H) :
    ‖propagator ħ (slowHamiltonian K T) T ψ - ψ‖ ≤ M * T / ħ * ‖ψ‖ := by
  refine norm_propagator_apply_sub_le (Ham := slowHamiltonian K T) hħ
    (hK.comp (continuous_id.div_const T)) hT.le (fun u hu => ?_) ψ
  exact hM _ ⟨div_nonneg hu.1 hT.le, (div_le_one hT).mpr hu.2⟩

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
