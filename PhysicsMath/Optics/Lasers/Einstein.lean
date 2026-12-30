module

public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody

/-!
# Einstein's argument: absorption, spontaneous and stimulated emission

Atoms with two levels, of `g₁` and `g₂` states and the energy difference `ħω > 0`, are in
equilibrium at the temperature `T` with radiation of the spectral energy density `u(T)`. An upper
atom emits by itself at the rate `A` and, stimulated by the radiation, at the rate `B₂₁ u`; a lower
atom absorbs at the rate `B₁₂ u`. In equilibrium the numbers of the two processes agree,
`A n₂ + B₂₁ n₂ u = B₁₂ n₁ u`, where `n₁`, `n₂` are given by Boltzmann. If `u` grows without bound
with the temperature, this fixes `g₁ B₁₂ = g₂ B₂₁` and `u = (A/B₂₁)/(e^{ħω/T} - 1)`.
Without the stimulated emission (`B₂₁ = 0`) one would get Wien's law.

## Physical assumptions
- The canonical distribution for the states of an atom (`Canonical/Postulates.lean`).
- The three processes with rates proportional to the number of atoms and, for the induced ones, to
  `u`, and the balance of emission and absorption in equilibrium (`IsEinsteinBalance`). They are
  inputs that describe the model. `k_B = c = 1`.

## Main results
- `lowerOccupation_eq`, `upperOccupation_eq`, `upperOccupation_div_lt`: no inversion in equilibrium
- `einstein_degeneracy`: `g₁ B₁₂ = g₂ B₂₁`
- `einstein_spectrum`: `u = (A/B₂₁)/(e^{ħω/T} - 1)`
- `einstein_coefficient_ratio`: with Planck's law, `A/B₂₁ = ħω³/π²`
- `isEinsteinBalance_of_degeneracy`: conversely, these relations give the balance

## Not covered
The calculation of `A` and `B` from the matrix elements of the atom; line shapes.

## References
- A. Einstein, *Zur Quantentheorie der Strahlung*, Phys. Z. 18, 121 (1917)
-/

@[expose] public section

open Real Filter PhysicsMath.StatisticalMechanics.Canonical
  PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.Optics.Lasers

variable (g₁ g₂ : ℕ) (q β : ℝ)

/-- The energies of the states of an atom with `g₁` states of energy `0` and `g₂` states of
energy `q`. -/
def atomEnergy : Fin g₁ ⊕ Fin g₂ → ℝ := Sum.elim (fun _ => 0) (fun _ => q)

/-- The probability that an atom is in one of the lower states. -/
noncomputable def lowerOccupation : ℝ :=
  ∑ a : Fin g₁, canonical (atomEnergy g₁ g₂ q) β (.inl a)

/-- The probability that an atom is in one of the upper states. -/
noncomputable def upperOccupation : ℝ :=
  ∑ a : Fin g₂, canonical (atomEnergy g₁ g₂ q) β (.inr a)

/-- `n₁ = g₁/Z`. -/
theorem lowerOccupation_eq :
    lowerOccupation g₁ g₂ q β = g₁ / partitionFunction (atomEnergy g₁ g₂ q) β := by
  simp [lowerOccupation, canonical, atomEnergy, div_eq_mul_inv]

/-- `n₂ = g₂ e^{-βq}/Z`. -/
theorem upperOccupation_eq :
    upperOccupation g₁ g₂ q β
      = g₂ * exp (-(β * q)) / partitionFunction (atomEnergy g₁ g₂ q) β := by
  simp [upperOccupation, canonical, atomEnergy, mul_div_assoc]

variable {g₁ g₂ q β}

private theorem partitionFunction_atom_pos [NeZero g₁] :
    0 < partitionFunction (atomEnergy g₁ g₂ q) β :=
  partitionFunction_pos _ _

/-- **No equilibrium at a positive temperature has inversion**: `n₂/g₂ < n₁/g₁`. -/
theorem upperOccupation_div_lt [NeZero g₁] [NeZero g₂] (hq : 0 < q) (hβ : 0 < β) :
    upperOccupation g₁ g₂ q β / g₂ < lowerOccupation g₁ g₂ q β / g₁ := by
  have h1 : (g₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have h2 : (g₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [upperOccupation_eq, lowerOccupation_eq, div_div_cancel_left₀ h1, mul_div_assoc,
    mul_div_cancel_left₀ _ h2, inv_eq_one_div]
  exact div_lt_div_of_pos_right (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hq)))
    partitionFunction_atom_pos

/-- **Einstein's balance** of the atoms with the radiation: the spontaneous and stimulated
emissions of the `n₂` upper atoms equal the absorptions of the `n₁` lower ones. -/
def IsEinsteinBalance (A B₂₁ B₁₂ n₂ n₁ u : ℝ) : Prop :=
  A * n₂ + B₂₁ * n₂ * u = B₁₂ * n₁ * u

variable {A B₂₁ B₁₂ : ℝ}

/-- The balance in equilibrium at the temperature `T`: `A g₂ = u (g₁ B₁₂ e^{q/T} - g₂ B₂₁)`. -/
theorem isEinsteinBalance_iff [NeZero g₁] (T u : ℝ) :
    IsEinsteinBalance A B₂₁ B₁₂ (upperOccupation g₁ g₂ q T⁻¹) (lowerOccupation g₁ g₂ q T⁻¹) u
      ↔ A * g₂ = u * (g₁ * B₁₂ * exp (q / T) - g₂ * B₂₁) := by
  have hZ := (partitionFunction_atom_pos (g₁ := g₁) (g₂ := g₂) (q := q) (β := T⁻¹)).ne'
  have he : exp (-(T⁻¹ * q)) = (exp (q / T))⁻¹ := by rw [← exp_neg, inv_mul_eq_div]
  rw [IsEinsteinBalance, upperOccupation_eq, lowerOccupation_eq, he]
  have hE := (exp_pos (q / T)).ne'
  generalize partitionFunction (atomEnergy g₁ g₂ q) T⁻¹ = Z at hZ ⊢
  generalize exp (q / T) = E at hE ⊢
  field_simp
  constructor <;> intro h <;> linear_combination h

variable {u : ℝ → ℝ}

/-- **The degeneracies and the coefficients of the induced processes**: if the balance holds at
every temperature and the spectral density grows without bound, then `g₁ B₁₂ = g₂ B₂₁`. -/
theorem einstein_degeneracy [NeZero g₁] (hu : Tendsto u atTop atTop)
    (hbal : ∀ T, 0 < T → IsEinsteinBalance A B₂₁ B₁₂ (upperOccupation g₁ g₂ q T⁻¹)
      (lowerOccupation g₁ g₂ q T⁻¹) (u T)) :
    g₁ * B₁₂ = g₂ * B₂₁ := by
  have h1 : Tendsto (fun T => g₁ * B₁₂ * exp (q / T) - g₂ * B₂₁) atTop
      (𝓝 (g₁ * B₁₂ * exp 0 - g₂ * B₂₁)) :=
    (((continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _).sub_const _
  have h2 : Tendsto (fun T => g₁ * B₁₂ * exp (q / T) - g₂ * B₂₁) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := A * g₂)).div_atTop hu |>.congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0, eventually_gt_atTop 0] with T hT hT0
    rw [div_eq_iff hT.ne', mul_comm _ (u T)]
    exact (isEinsteinBalance_iff T (u T)).1 (hbal T hT0)
  have h := tendsto_nhds_unique h1 h2
  rw [exp_zero, mul_one] at h
  exact sub_eq_zero.1 h

/-- **The spectrum of the radiation**: `u(T) = (A/B₂₁)/(e^{q/T} - 1)`. -/
theorem einstein_spectrum [NeZero g₁] [NeZero g₂] (hq : q ≠ 0) (hB : B₂₁ ≠ 0)
    (hu : Tendsto u atTop atTop)
    (hbal : ∀ T, 0 < T → IsEinsteinBalance A B₂₁ B₁₂ (upperOccupation g₁ g₂ q T⁻¹)
      (lowerOccupation g₁ g₂ q T⁻¹) (u T)) {T : ℝ} (hT : 0 < T) :
    u T = A / B₂₁ / (exp (q / T) - 1) := by
  have h := (isEinsteinBalance_iff T (u T)).1 (hbal T hT)
  rw [einstein_degeneracy hu hbal] at h
  have hg : (g₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : exp (q / T) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, exp_eq_one_iff]
    exact div_ne_zero hq hT.ne'
  rw [eq_div_iff he, eq_div_iff hB]
  exact mul_left_cancel₀ hg (by linear_combination -h)

/-- Conversely, with `g₁ B₁₂ = g₂ B₂₁` the spectrum `(A/B₂₁)/(e^{q/T} - 1)` is in balance with
the atoms. -/
theorem isEinsteinBalance_of_degeneracy [NeZero g₁] (hq : q ≠ 0) (hB : B₂₁ ≠ 0)
    (hg : g₁ * B₁₂ = g₂ * B₂₁) {T : ℝ} (hT : 0 < T) :
    IsEinsteinBalance A B₂₁ B₁₂ (upperOccupation g₁ g₂ q T⁻¹) (lowerOccupation g₁ g₂ q T⁻¹)
      (A / B₂₁ / (exp (q / T) - 1)) := by
  have he : exp (q / T) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, exp_eq_one_iff]
    exact div_ne_zero hq hT.ne'
  rw [isEinsteinBalance_iff, hg]
  field_simp

/-- Planck's spectral density at `c = 1`: `u = (ħω³/π²)/(e^{ħω/T} - 1)`. -/
theorem spectralEnergyDensity_one_eq {ħ ω T : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (hT : 0 < T) :
    spectralEnergyDensity ħ 1 T⁻¹ ω = ħ * ω ^ 3 / π ^ 2 / (exp (ħ * ω / T) - 1) := by
  rw [spectralEnergyDensity, photonModeDensity, modeEnergy_eq (mul_pos hħ hω) (inv_pos.mpr hT),
    ← div_eq_inv_mul]
  ring

/-- Planck's spectral density grows without bound with the temperature. -/
theorem tendsto_spectralEnergyDensity_atTop {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    Tendsto (fun T => spectralEnergyDensity ħ 1 T⁻¹ ω) atTop atTop := by
  have h0 : Tendsto (fun T : ℝ => exp (ħ * ω / T) - 1) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_exp.tendsto 0).comp
        ((tendsto_const_nhds (x := ħ * ω)).div_atTop tendsto_id)).sub_const 1
      rwa [exp_zero, sub_self] at this
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact sub_pos.mpr (one_lt_exp_iff.mpr (div_pos (mul_pos hħ hω) hT))
  have h := h0.inv_tendsto_nhdsGT_zero.const_mul_atTop
    (show 0 < ħ * ω ^ 3 / π ^ 2 by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [spectralEnergyDensity_one_eq hħ hω hT, Pi.inv_apply, div_eq_mul_inv (ħ * ω ^ 3 / π ^ 2)]

/-- **The ratio of spontaneous to stimulated emission**, `A/B₂₁ = ħω³/π²`: it follows if the
radiation of the balance is Planck's. -/
theorem einstein_coefficient_ratio [NeZero g₁] [NeZero g₂] {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (hB : B₂₁ ≠ 0)
    (hbal : ∀ T, 0 < T → IsEinsteinBalance A B₂₁ B₁₂ (upperOccupation g₁ g₂ (ħ * ω) T⁻¹)
      (lowerOccupation g₁ g₂ (ħ * ω) T⁻¹) (spectralEnergyDensity ħ 1 T⁻¹ ω)) :
    g₁ * B₁₂ = g₂ * B₂₁ ∧ A / B₂₁ = ħ * ω ^ 3 / π ^ 2 := by
  have hu := tendsto_spectralEnergyDensity_atTop hħ hω
  refine ⟨einstein_degeneracy hu hbal, ?_⟩
  have h := einstein_spectrum (mul_pos hħ hω).ne' hB hu hbal one_pos
  rw [spectralEnergyDensity_one_eq hħ hω one_pos] at h
  have he : exp (ħ * ω / 1) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos (mul_pos hħ hω) one_pos))).ne'
  exact ((div_left_inj₀ he).1 h).symm

end PhysicsMath.Optics.Lasers
