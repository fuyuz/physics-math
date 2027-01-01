module

public import PhysicsMath.CondensedMatter.QuantumHall.HallConductance
public import PhysicsMath.CondensedMatter.QuantumHall.TorusLevels

/-!
# Filled Landau levels saturate the bound on the gap

For `ν` filled Landau levels on a torus the density of electrons is `n = ν/(2πℓ²)`, the Hall
conductance is `ν q²/h`, so that `|C| = ν`, and the gap above the filled levels is `ħω_c`. Hence

`ħω_c = 2πħ² n / (m |C|)`

for **every** number of filled levels: the bound `E_g ≤ 2πħ²n/(m|C|)` of Onishi and Fu is an
equality for each of them.

## Physical assumptions
Those of `QuantumHall/Basic.lean` and `QuantumHall/HallConductance.lean`: non-interacting spinless
electrons in a uniform magnetic field, with filled levels. The Chern number is read off from the
Hall conductance `σ = |C| q²/h`.

## Main results
- `landau_gap_eq_bound`

## Not covered
A Landau level has no crystal momentum here, so that `C` is not computed as the Chern number of a
band, and the general bound for the continuum is not proved (`GapBound.lean` treats finitely many
orbitals).

## References
- Y. Onishi, L. Fu, *Fundamental bound on topological gap*, Phys. Rev. X **14**, 011052 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open PhysicsMath.CondensedMatter.QuantumHall
open scoped Real

/-- **Filled Landau levels saturate the bound on the gap.** On a torus with `N` flux quanta let the
`ν` lowest levels be filled. The density `n` is the number of states in these levels per area, and
the Chern number is the Hall conductance in units of `q²/h`. Then the gap between the highest
filled and the lowest empty level is `2πħ² n / (m |C|)`. -/
theorem landau_gap_eq_bound (p : ChargedParticle) {F L₁ L₂ : ℝ} {ν N : ℕ} (hν : 0 < ν)
    (hF : F ≠ 0) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (θ₁ θ₂ θ : ℝ)
    (hN : p.charge * p.field * (L₁ * L₂) = 2 * π * p.hbar * N) :
    p.hbar * p.cyclotronFreq * (ν + 1 / 2) - p.hbar * p.cyclotronFreq * ((ν - 1 : ℕ) + 1 / 2)
      = 2 * π * p.hbar ^ 2
        * ((∑ j ∈ Finset.range ν, (Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
            (M := torusStates p L₁ L₂ θ₁ θ₂) (torusHamiltonian p L₁ L₂ θ₁ θ₂)
            ((p.hbar * p.cyclotronFreq * (j + 1 / 2) : ℝ) : ℂ)) : ℝ)) / (L₁ * L₂))
        / (p.mass * |currentDensity p F ν N L₁ L₂ θ / F / (p.charge ^ 2 / (2 * π * p.hbar))|) := by
  have hq : p.charge ≠ 0 := left_ne_zero_of_mul p.charge_field_pos.ne'
  have hB := p.field_ne_zero
  have hħ := p.hbar_pos.ne'
  have hm := p.mass_pos.ne'
  have hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2 := by
    rw [p.magneticLength_sq]
    field_simp [p.charge_field_pos.ne']
    linear_combination hN
  have dim : ∀ j : ℕ, Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
      (M := torusStates p L₁ L₂ θ₁ θ₂) (torusHamiltonian p L₁ L₂ θ₁ θ₂)
      ((p.hbar * p.cyclotronFreq * (j + 1 / 2) : ℝ) : ℂ)) = N := fun j =>
    finrank_torusHamiltonian_eigenspace h₁ h₂ hflux j
  have chern : currentDensity p F ν N L₁ L₂ θ / F / (p.charge ^ 2 / (2 * π * p.hbar)) = ν := by
    rw [currentDensity_eq p F ν N θ h₁.ne' h₂.ne' hN]
    field_simp [Real.pi_ne_zero]
  have hν' : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hν.ne'
  have area : L₁ * L₂ ≠ 0 := (mul_pos h₁ h₂).ne'
  have density : (N : ℝ) / (L₁ * L₂) = p.charge * p.field / (2 * π * p.hbar) := by
    rw [div_eq_div_iff area (by positivity)]
    linear_combination -hN
  simp only [dim, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [chern, Nat.abs_cast, mul_div_assoc (ν : ℝ), density, Nat.cast_pred hν,
    ChargedParticle.cyclotronFreq]
  field_simp [Real.pi_ne_zero]
  ring

end PhysicsMath.CondensedMatter.BandGeometry
