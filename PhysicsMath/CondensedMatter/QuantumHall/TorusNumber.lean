module

public import PhysicsMath.CondensedMatter.QuantumHall.TorusLevels

/-!
# The number operator `a† a` on the torus

Consequences of `[a, a†] = 1` and of the dimensions of the levels: `a†` kills no state, the
eigenvalues of `a† a` are the natural numbers, and each of them occurs on a torus with at least one
flux quantum.

## Physical assumptions
Those of `TorusLevels.lean`.

## Main results
- `torusRaise_injective`
- `eq_natCast_of_torus_number`: an eigenvalue of `a† a` is a natural number
- `exists_torus_number_state`: every natural number is one

## References
- F. D. M. Haldane, E. H. Rezayi, *Periodic Laughlin–Jastrow wave functions for the fractional
  quantized Hall effect*, Phys. Rev. B **31**, 2529 (1985)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumHall

open Complex Module
open scoped Real

variable {p : ChargedParticle} {L₁ L₂ θ₁ θ₂ : ℝ} {N : ℕ}

/-- `a a† = a† a + 1` on the torus. -/
theorem ladder_torus : torusLower p L₁ L₂ θ₁ θ₂ * torusRaise p L₁ L₂ θ₁ θ₂
    = torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂ + 1 := by
  refine LinearMap.ext fun w => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self]
  linear_combination (norm := module) torusLower_torusRaise p L₁ L₂ θ₁ θ₂ w

/-- `a a† w = a† a w + w`. -/
theorem lower_raise_apply (w : torusStates p L₁ L₂ θ₁ θ₂) :
    torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ w)
      = torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) + w :=
  LinearMap.congr_fun ladder_torus w

/-- `a† w = 0` only for `w = 0`, even after `a`: `a a† = a†a + 1` is positive. -/
theorem eq_zero_of_lower_raise (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {w : torusStates p L₁ L₂ θ₁ θ₂}
    (h : torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ w) = 0) : w = 0 := by
  by_contra h0
  have h' : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) = (-1 : ℂ) • w := by
    rw [lower_raise_apply] at h
    linear_combination (norm := module) h
  have := torus_number_nonneg h₁ h₂ (-1) w h0 h'
  norm_num at this

/-- `a†` kills no state. -/
theorem torusRaise_injective (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    Function.Injective (torusRaise p L₁ L₂ θ₁ θ₂) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => eq_zero_of_lower_raise h₁ h₂ ?_
  rw [hw, map_zero]

/-- A torus of positive area is pierced by at least one flux quantum. -/
theorem pos_of_flux (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) : 0 < N := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, Nat.cast_zero, mul_zero, zero_mul] at hflux
  exact (mul_pos h₁ h₂).ne' hflux

/-- An eigenvalue of `a† a` on the torus is a natural number. -/
theorem eq_natCast_of_torus_number (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {u : torusStates p L₁ L₂ θ₁ θ₂} (hu : u ≠ 0) {ν : ℂ}
    (h : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) = ν • u) : ∃ n : ℕ, ν = n := by
  have hH : torusHamiltonian p L₁ L₂ θ₁ θ₂ u
      = (((p.hbar * p.cyclotronFreq : ℝ) : ℂ) * (ν + 1 / 2)) • u := by
    have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ u = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
        • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) + (1 / 2 : ℂ) • u) := rfl
    rw [e, h, ← add_smul, smul_smul]
  obtain ⟨n, hn⟩ := exists_torus_energy_eq h₁ h₂ hu hH
  refine ⟨n, ?_⟩
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  rw [ofReal_mul (p.hbar * p.cyclotronFreq)] at hn
  have := mul_left_cancel₀ hw hn
  push_cast at this
  linear_combination this

/-- There is a state with `a† a = n` for every `n`. -/
theorem exists_torus_number_state (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (n : ℕ) :
    ∃ u : torusStates p L₁ L₂ θ₁ θ₂, u ≠ 0
      ∧ torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) = (n : ℂ) • u := by
  have d := finrank_torusHamiltonian_eigenspace (θ₁ := θ₁) (θ₂ := θ₂) h₁ h₂ hflux n
  have ne : Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
      (torusHamiltonian p L₁ L₂ θ₁ θ₂) ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)
      ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at d
    exact (pos_of_flux h₁ h₂ hflux).ne d
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨u, u0, ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hu
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ u = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
      • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) + (1 / 2 : ℂ) • u) := rfl
  have e' : ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) • u
      = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) • ((n : ℂ) • u + (1 / 2 : ℂ) • u) := by
    rw [← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [e, e'] at hu
  exact add_right_cancel (smul_right_injective _ hw hu)

end PhysicsMath.CondensedMatter.QuantumHall
