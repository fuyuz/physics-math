module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.CondensedMatter.ElectronPhonon.NumberStates
public import PhysicsMath.Mathematics.CollectiveSpin

/-!
# The Dicke Hamiltonian and the energy per atom

`N` two-level atoms coupled to one mode of light, on the states of the atoms with values in the
Fock space of the mode, and the energy per atom as a function of the direction of the collective
spin. That its least value bounds the ground state energy is in `GroundState.lean`.

## Physical assumptions
The Dicke Hamiltonian is an input.

## Main definitions
- `DickeStates`, `lower`, `raise`, `dickeHamiltonian`, `dickeEnergy`
- `dickePerAtom`, `dickeAngle`

## Main results
- `inner_dickeHamiltonian`
- `isLeast_dickePerAtom`: the least energy per atom

## References
- R. H. Dicke, *Coherence in Spontaneous Radiation Processes*, Phys. Rev. **93** (1954) 99
-/

@[expose] public section

open Set Filter Matrix
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.Optics.DickeModel

open Mathematics CondensedMatter.ElectronPhonon

/-- The states of `N` two-level atoms and one mode of light. -/
abbrev DickeStates (N : ℕ) := SpinWords (Fin N) (rapidStates Unit)

variable {N : ℕ} {ω ω₀ l g : ℝ}

/-- The annihilation operator of the photons. -/
noncomputable def lower : DickeStates N →ₗ[ℂ] DickeStates N where
  toFun ψ := WithLp.toLp 2 fun s => lowerState () (ψ s)
  map_add' ψ φ := by
    refine PiLp.ext fun s => ?_
    exact map_add (lowerState ()) (ψ s) (φ s)
  map_smul' c ψ := by
    refine PiLp.ext fun s => ?_
    exact map_smul (lowerState ()) c (ψ s)

/-- The creation operator of the photons. -/
noncomputable def raise : DickeStates N →ₗ[ℂ] DickeStates N where
  toFun ψ := WithLp.toLp 2 fun s => raiseState () (ψ s)
  map_add' ψ φ := by
    refine PiLp.ext fun s => ?_
    exact map_add (raiseState ()) (ψ s) (φ s)
  map_smul' c ψ := by
    refine PiLp.ext fun s => ?_
    exact map_smul (raiseState ()) c (ψ s)

@[simp] theorem lower_apply (ψ : DickeStates N) (s) : lower ψ s = lowerState () (ψ s) := rfl

@[simp] theorem raise_apply (ψ : DickeStates N) (s) : raise ψ s = raiseState () (ψ s) := rfl

/-- Scalars in the second argument of the scalar product of `DickeStates`. -/
theorem inner_smul_states (c : ℂ) (φ ψ : DickeStates N) : ⟪φ, c • ψ⟫_ℂ = c * ⟪φ, ψ⟫_ℂ :=
  inner_smul_right φ ψ c

/-- The norm of a multiple of a state. -/
theorem norm_smul_states (c : ℂ) (ψ : DickeStates N) : ‖c • ψ‖ = ‖c‖ * ‖ψ‖ :=
  norm_smul c ψ

theorem inner_raise (φ ψ : DickeStates N) : ⟪raise φ, ψ⟫_ℂ = ⟪φ, lower ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, raise_apply, lower_apply]
  exact Finset.sum_congr rfl fun s _ => (numberModes Unit).inner_adag () (φ s) (ψ s)

theorem inner_lower (φ ψ : DickeStates N) : ⟪lower φ, ψ⟫_ℂ = ⟪φ, raise ψ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_raise, inner_conj_symm]

/-- The spins and the mode are independent. -/
theorem lower_totalSpin (k : Fin 3) (ψ : DickeStates N) :
    lower (totalSpinAt k ψ) = totalSpinAt k (lower ψ) := by
  refine PiLp.ext fun s => ?_
  simp only [lower_apply, totalSpinAt, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    spinAt_apply, map_sum, map_smul]

/-- **The Dicke Hamiltonian** `ω a†a + ω₀ J_z + (λ/√N)(a + a†) 2J_x`. -/
noncomputable def dickeHamiltonian (N : ℕ) (ω ω₀ l : ℝ) : DickeStates N →ₗ[ℂ] DickeStates N :=
  (ω : ℂ) • (raise ∘ₗ lower) + (ω₀ : ℂ) • totalSpinAt 2
    + ((l / √N : ℝ) : ℂ) • ((lower + raise) ∘ₗ ((2 : ℂ) • totalSpinAt 0))

/-- The energy `ω‖aψ‖² + ω₀⟨J_z⟩ + (4λ/√N) Re⟨J_x ψ, aψ⟩`. -/
noncomputable def dickeEnergy (ω ω₀ l : ℝ) (ψ : DickeStates N) : ℝ :=
  ω * ‖lower ψ‖ ^ 2 + ω₀ * (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re
    + 4 * l / √N * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re

/-- `⟨ψ, Hψ⟩` is the energy. -/
theorem inner_dickeHamiltonian (ψ : DickeStates N) :
    (⟪ψ, dickeHamiltonian N ω ω₀ l ψ⟫_ℂ).re = dickeEnergy ω ω₀ l ψ := by
  have h1 : (⟪ψ, raise (lower ψ)⟫_ℂ).re = ‖lower ψ‖ ^ 2 := by
    rw [← inner_lower]
    exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (lower ψ)).symm
  have h2 : ⟪ψ, lower (totalSpinAt 0 ψ)⟫_ℂ = ⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ := by
    rw [lower_totalSpin, ← inner_totalSpinAt]
  have h3 : ⟪ψ, raise (totalSpinAt 0 ψ)⟫_ℂ = ⟪lower ψ, totalSpinAt 0 ψ⟫_ℂ :=
    (inner_lower _ _).symm
  have h4 : (⟪ψ, raise (totalSpinAt 0 ψ)⟫_ℂ).re = (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re := by
    rw [h3, ← inner_conj_symm, Complex.conj_re]
  simp only [dickeHamiltonian, dickeEnergy, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_smul, inner_add_right, inner_smul_states, Complex.add_re,
    Complex.re_ofReal_mul]
  rw [h1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.re_ofReal_mul]
  rw [h2, Complex.add_re, h4]
  ring

/-! ### The energy per atom -/

/-- The energy per atom as a function of `g = λ²/ω`. -/
noncomputable def dickePerAtom (ω₀ g : ℝ) : ℝ :=
  if g ≤ ω₀ / 4 then -(ω₀ / 2) else -(g + ω₀ ^ 2 / (16 * g))

/-- The value of `c = 2J_z/N` at which the minimum is taken. -/
noncomputable def dickeAngle (ω₀ g : ℝ) : ℝ :=
  if g ≤ ω₀ / 4 then -1 else -(ω₀ / (4 * g))

theorem abs_dickeAngle_le (h₀ : 0 ≤ ω₀) : |dickeAngle ω₀ g| ≤ 1 := by
  unfold dickeAngle
  split_ifs with h
  · simp
  · have hg : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [not_le.1 h]

theorem dickePerAtom_eq_angle (h₀ : 0 ≤ ω₀) :
    ω₀ * dickeAngle ω₀ g / 2 - g * (1 - dickeAngle ω₀ g ^ 2) = dickePerAtom ω₀ g := by
  unfold dickeAngle dickePerAtom
  split_ifs with h
  · ring
  · have hg : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    have := hg.ne'
    field_simp
    ring

/-- `e = min_{|c| ≤ 1} (ω₀c/2 - g(1 - c²))`. -/
theorem isLeast_dickePerAtom (h₀ : 0 ≤ ω₀) (hg : 0 ≤ g) :
    IsLeast ((fun c => ω₀ * c / 2 - g * (1 - c ^ 2)) '' Icc (-1) 1) (dickePerAtom ω₀ g) := by
  refine ⟨⟨dickeAngle ω₀ g, abs_le.1 (abs_dickeAngle_le h₀), dickePerAtom_eq_angle h₀⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  unfold dickePerAtom
  split_ifs with h
  · have h1 : 0 ≤ (c + 1) * (ω₀ / 2 - g * (1 - c)) := by
      refine mul_nonneg (by linarith [hc.1]) ?_
      have := mul_le_mul_of_nonneg_left (show 1 - c ≤ 2 by linarith [hc.1]) hg
      linarith
    linear_combination h1
  · have hg' : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    have e : ω₀ * c / 2 - g * (1 - c ^ 2) - -(g + ω₀ ^ 2 / (16 * g))
        = g * (c + ω₀ / (4 * g)) ^ 2 := by
      have := hg'.ne'
      field_simp
      ring
    have : 0 ≤ g * (c + ω₀ / (4 * g)) ^ 2 := by positivity
    linarith

end PhysicsMath.Optics.DickeModel
