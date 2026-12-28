module

public import PhysicsMath.Mathematics.GaussianLatticeSum
public import PhysicsMath.StatisticalMechanics.IdealGases.BoseCondensation.CountableStates
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# Bosons in a periodic box

A periodic box of side `L` in `d` dimensions. The one-particle states are the plane waves with
wave numbers `k ∈ ℤ^d`, of momentum `h k/L` and energy `h² |k|²/(2 M L²)`, where `M` is the mass of
a particle. In units of the temperature the energy is `β ε = π λ² |k|²/L²`, with the thermal
wavelength `λ = h/√(2πMT)`. The ground state is `k = 0`, so the chemical potential is negative.

The results of `CountableStates.lean` apply: the grand canonical distribution exists for every
`μ < 0` and is an equilibrium state.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- Indistinguishable particles without interaction.
- The momenta `h k/L` allowed by periodic boundary conditions and the energy `p²/(2M)`, inputs from
  quantum mechanics.

## Main results
- `summable_exp_box`: the Boltzmann factors are summable
- `meanOccupation_box`, `meanNumber_box`, `isEquilibrium_box`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §62
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {d : ℕ} {M h β μ L : ℝ}

/-- The energy `h² |k|²/(2 M L²)` of the plane wave with wave numbers `k` in a periodic box of
side `L`. -/
noncomputable def boxEnergy (M h L : ℝ) (k : Fin d → ℤ) : ℝ :=
  h ^ 2 * (∑ i, (k i : ℝ) ^ 2) / (2 * M * L ^ 2)

theorem boxEnergy_zero (M h L : ℝ) : boxEnergy M h L (0 : Fin d → ℤ) = 0 := by
  simp [boxEnergy]

theorem boxEnergy_nonneg (hM : 0 ≤ M) (k : Fin d → ℤ) : 0 ≤ boxEnergy M h L k :=
  div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _))

/-- Only the ground state has energy zero. -/
theorem boxEnergy_pos (hM : 0 < M) (hh : h ≠ 0) (hL : L ≠ 0) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < boxEnergy M h L k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hki : (k i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have hsum : 0 < ∑ j, (k j : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  exact div_pos (mul_pos (by positivity) hsum) (mul_pos (mul_pos two_pos hM) (by positivity))

/-- `β ε = π λ² |k|²/L²` with the thermal wavelength `λ`. -/
theorem beta_mul_boxEnergy (hM : 0 < M) (hβ : 0 < β) (k : Fin d → ℤ) :
    β * boxEnergy M h L k
      = π * thermalWavelength M h β ^ 2 / L ^ 2 * ∑ i, (k i : ℝ) ^ 2 := by
  have hπ := pi_ne_zero
  have hw : thermalWavelength M h β ^ 2 = h ^ 2 * β / (2 * π * M) := by
    rw [thermalWavelength, div_pow, sq_sqrt (by positivity), div_div_eq_mul_div]
  rw [boxEnergy, hw]
  field_simp

/-- **The Boltzmann factors of the states in the box are summable.** -/
theorem summable_exp_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0) (μ : ℝ) :
    Summable fun k : Fin d → ℤ => exp (-β * (boxEnergy M h L k - μ)) := by
  have ht : 0 < π * thermalWavelength M h β ^ 2 / L ^ 2 := by
    have := thermalWavelength_pos hM hh hβ
    have := pi_pos
    positivity
  refine ((hasSum_latticeGaussian d ht).summable.mul_left (exp (β * μ))).congr fun k => ?_
  rw [← exp_add, neg_mul (π * _ / _), ← beta_mul_boxEnergy hM hβ]
  congr 1
  ring

/-- The Boltzmann factors times the energies are summable, so that the mean energy is finite. -/
theorem summable_energy_mul_exp_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ ≤ 0) :
    Summable fun k : Fin d → ℤ =>
      (boxEnergy M h L k - μ) * exp (-β * (boxEnergy M h L k - μ)) := by
  have hy : ∀ k : Fin d → ℤ, 0 ≤ boxEnergy M h L k - μ := fun k =>
    sub_nonneg.mpr (hμ.trans (boxEnergy_nonneg hM.le k))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hy k) (exp_pos _).le) (fun k => ?_)
    ((summable_exp_box (β := β / 2) hM hh (half_pos hβ) hL μ).mul_left (2 / β))
  set y := boxEnergy M h L k - μ with hydef
  have h1 : y ≤ 2 / β * exp (β / 2 * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith [add_one_le_exp (β / 2 * y)]
  have h2 : exp (β / 2 * y) * exp (-β * y) = exp (-(β / 2) * y) := by
    rw [← exp_add]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, h2]

/-- A negative chemical potential is below all energies of the states in the box. -/
theorem lt_boxEnergy (hM : 0 ≤ M) (hμ : μ < 0) (k : Fin d → ℤ) : μ < boxEnergy M h L k :=
  hμ.trans_le (boxEnergy_nonneg hM k)

section Expectation

variable [MeasurableSpace ((Fin d → ℤ) →₀ ℕ)] [MeasurableSingletonClass ((Fin d → ℤ) →₀ ℕ)]

/-- The mean occupation of a plane wave is the Bose–Einstein distribution. -/
theorem meanOccupation_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0) (hμ : μ < 0)
    (k : Fin d → ℤ) :
    expectation Measure.count (fockDistribution (boxEnergy (d := d) M h L) β μ) (fun n => n k)
      = boseOccupation (boxEnergy M h L) β μ k :=
  meanOccupation_fock hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ) k

/-- The mean particle number of the gas in the box is the sum of the mean occupations. -/
theorem meanNumber_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0) (hμ : μ < 0) :
    expectation Measure.count (fockDistribution (boxEnergy (d := d) M h L) β μ) fockNumber
      = ∑' k, boseOccupation (boxEnergy (d := d) M h L) β μ k :=
  meanNumber_fock hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ)

/-- **The grand canonical distribution of the gas in the box is an equilibrium state.** -/
theorem isEquilibrium_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0) (hμ : μ < 0) :
    IsEquilibrium Measure.count
      (grandEnergy (fockEnergy (boxEnergy (d := d) M h L)) fockNumber μ)
      (expectation Measure.count (fockDistribution (boxEnergy (d := d) M h L) β μ)
        (grandEnergy (fockEnergy (boxEnergy (d := d) M h L)) fockNumber μ))
      (fockDistribution (boxEnergy (d := d) M h L) β μ) :=
  isEquilibrium_fock hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ)
    (summable_energy_mul_exp_box hM hh hβ hL hμ.le)

end Expectation

end PhysicsMath.StatisticalMechanics.IdealGases
