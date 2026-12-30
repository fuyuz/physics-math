module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.StatisticalMechanics.ChemicalEquilibrium.MassAction

/-!
# Saha's equation

The reaction `H ⇌ p + e` between protons, electrons and hydrogen atoms in equilibrium. Let `n` be
the density of protons and atoms together, the gas neutral, and `x` the ionized fraction. The law
of mass action (`MassAction.lean`) is **Saha's equation** `x²/(1 - x) = S` with
`S = n⁻¹ (m_e T/(2πħ²))^{3/2} e^{-B/T}`, and `x = 2/(1 + √(1 + 4/S))`.

Units with `k_B = 1`.

## Physical assumptions
- Those of `MassAction.lean`.

## Inputs
Only the ground state of the atom, with the binding energy `B`; `g_p = g_e = 2`, `g_H = 4`, so that
`g_p g_e/g_H = 1`; the mass of the atom is that of the proton in the thermal wavelength; no
interaction between the particles.

## Main definitions
- `sahaFraction`: the ionized fraction as a function of `S`
- `sahaParameter`: `S`

## Main results
- `sahaFraction_spec`, `eq_sahaFraction`: the only solution in `[0, 1)`
- `strictMonoOn_sahaFraction`
- `isMinOn_hydrogen_iff`: the free energy of the mixture is smallest at `ξ = x n V`
- `not_summable_excitedStates`: without a cutoff the sum over the excited states diverges

## Not covered
The excited states and their cutoff by the density, helium, the Coulomb interaction of the plasma.

## References
- M. N. Saha, *Ionization in the solar chromosphere*, Philos. Mag. 40, 472 (1920)
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §104
-/

@[expose] public section

open Real Set Filter PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

variable {S x : ℝ}

/-- The ionized fraction `x = 2/(1 + √(1 + 4/S))`. -/
noncomputable def sahaFraction (S : ℝ) : ℝ := 2 / (1 + √(1 + 4 / S))

/-- For `S > 0` it lies in `(0, 1)` and solves `x²/(1 - x) = S`. -/
theorem sahaFraction_spec (hS : 0 < S) :
    0 < sahaFraction S ∧ sahaFraction S < 1 ∧
      sahaFraction S ^ 2 / (1 - sahaFraction S) = S := by
  have h1 : 1 < √(1 + 4 / S) := by
    have : 0 < 4 / S := by positivity
    exact lt_sqrt_of_sq_lt (by linarith)
  have hsq : √(1 + 4 / S) ^ 2 = 1 + 4 / S := sq_sqrt (by positivity)
  have h0 : 0 < sahaFraction S := by
    unfold sahaFraction
    positivity
  have hlt : sahaFraction S < 1 := by
    rw [sahaFraction, div_lt_one (by positivity)]
    linarith
  refine ⟨h0, hlt, ?_⟩
  rw [div_eq_iff (sub_pos.2 hlt).ne', sahaFraction]
  set r := √(1 + 4 / S) with hr
  have h2 : S * r ^ 2 = S + 4 := by
    rw [hsq]
    field_simp
  have h3 : 0 < 1 + r := by positivity
  field_simp
  linear_combination -h2

/-- `x²/(1 - x)` grows strictly on `[0, 1)`. -/
theorem strictMonoOn_sq_div_one_sub : StrictMonoOn (fun x : ℝ => x ^ 2 / (1 - x)) (Ico 0 1) := by
  intro a ha b hb hab
  have h : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.1 two_ne_zero
  exact div_lt_div₀ h (by linarith) (sq_nonneg _) (by linarith [hb.2])

/-- **The solution is unique** in `[0, 1)`. -/
theorem eq_sahaFraction (hx : x ∈ Ico (0 : ℝ) 1) (h : x ^ 2 / (1 - x) = S) (hS : 0 < S) :
    x = sahaFraction S := by
  obtain ⟨h0, h1, h2⟩ := sahaFraction_spec hS
  exact strictMonoOn_sq_div_one_sub.injOn hx ⟨h0.le, h1⟩ (h.trans h2.symm)

/-- **The ionized fraction grows strictly** with `S`. -/
theorem strictMonoOn_sahaFraction : StrictMonoOn sahaFraction (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨a0, a1, a2⟩ := sahaFraction_spec (show 0 < a from ha)
  obtain ⟨b0, b1, b2⟩ := sahaFraction_spec (show 0 < b from hb)
  refine (strictMonoOn_sq_div_one_sub.lt_iff_lt ⟨a0.le, a1⟩ ⟨b0.le, b1⟩).1 ?_
  rwa [a2, b2]

/-- `S = n⁻¹ (m_e T/(2πħ²))^{3/2} e^{-B/T}` at the density `n` of protons and atoms. -/
noncomputable def sahaParameter (n mₑ ħ B T : ℝ) : ℝ :=
  n⁻¹ * (mₑ * T / (2 * π * ħ ^ 2)) ^ (3 / 2 : ℝ) * exp (-B / T)

theorem sahaParameter_pos {n mₑ ħ B T : ℝ} (hn : 0 < n) (hm : 0 < mₑ) (hħ : 0 < ħ)
    (hT : 0 < T) : 0 < sahaParameter n mₑ ħ B T := by
  unfold sahaParameter
  positivity

/-- `λ⁻³ = (M T/(2πħ²))^{3/2}` with `h = 2πħ`. -/
theorem inv_thermalWavelength_cube {M ħ T : ℝ} (hM : 0 < M) (hħ : 0 < ħ) (hT : 0 < T) :
    (thermalWavelength M (2 * π * ħ) T⁻¹ ^ 3)⁻¹ = (M * T / (2 * π * ħ ^ 2)) ^ (3 / 2 : ℝ) := by
  have h1 : 0 < M * T / (2 * π * ħ ^ 2) := by positivity
  have h2 : (thermalWavelength M (2 * π * ħ) T⁻¹)⁻¹ = √(M * T / (2 * π * ħ ^ 2)) := by
    rw [thermalWavelength, inv_div, div_inv_eq_mul, eq_comm, sqrt_eq_iff_eq_sq h1.le (by positivity),
      div_pow, sq_sqrt (by positivity)]
    field_simp
  rw [← inv_pow, h2, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul h1.le]
  norm_num

/-- **Saha's equation**: the free energy of protons, electrons and atoms (in this order) is smallest
exactly at the extent `ξ = x n V` of the ionization `H → p + e`, `x = sahaFraction S`. -/
theorem isMinOn_hydrogen_iff {n V mₚ mₑ ħ B Eₚ Eₑ T ξ : ℝ} (hn : 0 < n) (hV : 0 < V)
    (hp : 0 < mₚ) (he : 0 < mₑ) (hħ : 0 < ħ) (hT : 0 < T) :
    ξ ∈ extentSet ![0, 0, n * V] ![1, 1, -1] ∧
        IsMinOn (mixtureFreeEnergy ![0, 0, n * V]
          (stateVolume ![mₚ, mₑ, mₚ] ![2, 2, 4] (2 * π * ħ) T) ![Eₚ, Eₑ, Eₚ + Eₑ - B]
          ![1, 1, -1] T V) (extentSet ![0, 0, n * V] ![1, 1, -1]) ξ
      ↔ ξ = sahaFraction (sahaParameter n mₑ ħ B T) * (n * V) := by
  set N0 : Fin 3 → ℝ := ![0, 0, n * V] with hN0
  set ν : Fin 3 → ℤ := ![1, 1, -1] with hνdef
  set c := stateVolume ![mₚ, mₑ, mₚ] ![2, 2, 4] (2 * π * ħ) T with hcdef
  set ε : Fin 3 → ℝ := ![Eₚ, Eₑ, Eₚ + Eₑ - B] with hε
  have hc : ∀ i, 0 < c i := fun i => by
    refine stateVolume_pos (fun i => ?_) (fun i => ?_) (by positivity) hT i
    · fin_cases i <;> simpa
    · fin_cases i <;> norm_num
  have hν : ∀ i, ν i ≠ 0 := fun i => by fin_cases i <;> simp [hνdef]
  have hS := sahaParameter_pos (B := B) hn he hħ hT
  obtain ⟨x0, x1, x2⟩ := sahaFraction_spec hS
  set x := sahaFraction (sahaParameter n mₑ ħ B T) with hx
  have hnV : 0 < n * V := mul_pos hn hV
  have hmem : ∀ y : ℝ, y ∈ extentSet N0 ν ↔ 0 ≤ y ∧ y ≤ n * V := fun y => by
    simp [extentSet, particleCount, hN0, hνdef, Fin.forall_fin_succ]
  have hxmem : x * (n * V) ∈ extentSet N0 ν :=
    (hmem _).2 ⟨(mul_pos x0 hnV).le, mul_le_of_le_one_left hnV.le x1.le⟩
  have hK : massActionConstant c ε ν T = n * sahaParameter n mₑ ħ B T := by
    have h1 := inv_thermalWavelength_cube he hħ hT
    have h2 : thermalWavelength mₚ (2 * π * ħ) T⁻¹ ≠ 0 :=
      (thermalWavelength_pos hp (by positivity) (inv_pos.2 hT)).ne'
    have h3 : thermalWavelength mₑ (2 * π * ħ) T⁻¹ ≠ 0 :=
      (thermalWavelength_pos he (by positivity) (inv_pos.2 hT)).ne'
    have h4 : (∑ i, (ν i : ℝ) * ε i) = B := by
      simp [hνdef, hε, Fin.sum_univ_three]
    have h5 : ∏ i, (c i)⁻¹ ^ ν i = (thermalWavelength mₑ (2 * π * ħ) T⁻¹ ^ 3)⁻¹ := by
      simp [Fin.prod_univ_three, hνdef, hcdef, stateVolume]
      generalize thermalWavelength mₚ (2 * π * ħ) T⁻¹ = lp at h2 ⊢
      generalize thermalWavelength mₑ (2 * π * ħ) T⁻¹ = le at h3 ⊢
      field_simp
      ring
    rw [massActionConstant, h4, h5, h1, sahaParameter]
    field_simp
  have hQ : reactionQuotient N0 ν V (x * (n * V)) = massActionConstant c ε ν T := by
    have h1 : (1 - x) ≠ 0 := (sub_pos.2 x1).ne'
    rw [hK, ← x2]
    simp [reactionQuotient, particleCount, hN0, hνdef, Fin.prod_univ_three]
    have h2 : n * V + -(x * (n * V)) = (1 - x) * (n * V) := by ring
    rw [h2]
    have := hV.ne'
    have := hn.ne'
    field_simp
  have hnt : (extentSet N0 ν).Nontrivial :=
    ⟨0, (hmem 0).2 ⟨le_rfl, hnV.le⟩, n * V, (hmem _).2 ⟨hnV.le, le_rfl⟩, hnV.ne⟩
  have hmin : IsMinOn (mixtureFreeEnergy N0 c ε ν T V) (extentSet N0 ν) (x * (n * V)) :=
    (reactionQuotient_eq_massActionConstant_iff hc hν hT hV hnt hxmem).1 hQ
  refine ⟨fun h => ?_, fun h => h ▸ ⟨hxmem, hmin⟩⟩
  exact (strictConvexOn_mixtureFreeEnergy hc hν hT hV).eq_of_isMinOn h.2 hmin h.1 hxmem

/-- **The excited states have to be cut off**: the sum `∑ n² e^{B/(n²T)}` over the levels of the
atom, with their degeneracies, diverges. -/
theorem not_summable_excitedStates (B T : ℝ) :
    ¬ Summable fun n : ℕ => (n : ℝ) ^ 2 * exp (B / ((n : ℝ) ^ 2 * T)) := by
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : Tendsto (fun n : ℕ => B / ((n : ℝ) ^ 2 * T)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => B / T * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (B / T * 0 ^ 2)) :=
      (tendsto_inv_atTop_nhds_zero_nat.pow 2).const_mul _
    rw [zero_pow two_ne_zero, mul_zero] at h2
    exact h2.congr fun n => by ring
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * exp (B / ((n : ℝ) ^ 2 * T))) atTop atTop :=
    Tendsto.atTop_mul_pos (exp_pos 0)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      ((continuous_exp.tendsto 0).comp h1)
  exact not_tendsto_atTop_of_tendsto_nhds h0 h3

end PhysicsMath.StatisticalMechanics.ChemicalEquilibrium
