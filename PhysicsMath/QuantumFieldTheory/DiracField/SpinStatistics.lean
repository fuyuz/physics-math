module

public import PhysicsMath.QuantumFieldTheory.DiracField.BosonicDirac
public import PhysicsMath.QuantumFieldTheory.DiracField.Locality

/-!
# Spin and statistics for the free scalar and Dirac fields

Two free fields, each quantized in two ways, compared at test functions `g₁, g₂ ≥ 0`, both not
zero, with disjoint supports, taken at the same time and hence spacelike separated:

| field | commutators (bosons) | anticommutators (fermions) |
|---|---|---|
| scalar, spin `0` | local: the Weyl operators commute | **not local**: `{φ, φ} ≠ 0`, `[φ, φ] ≠ 0` |
| Dirac, spin `1/2` | **not local**: `[Ψ, Ψ†] ≠ 0` | local: `{ψ, ψ†} = 0` |

This is a theorem about these free fields and these two ways of quantizing them. It is **not** the
general spin–statistics theorem of Pauli, Lüders, Zumino and Burgoyne, which holds for all local
relativistic quantum fields with positive energy and a positive-definite state space.

## Physical assumptions
- Those of `FockSpace/`, `FreeField/`, `FermionicFock/ScalarField.lean` and of the Dirac field.
- That a field is local means: fields, or for fermions products of an even number of fields, in
  spacelike separated regions commute.

## Main results
- `spin_statistics_free_fields`: the four statements
- `exists_nonneg_disjoint_tsupport` (`FermionicFock/ScalarField.lean`): such test functions exist
- `exists_beta_eq_self` (`BosonicDirac.lean`): such spinors exist

## Not covered
Other choices of the fields; interactions; Lorentz boosts and rotations (so "spin `0`" and "spin
`1/2`" name the two fields and are not derived); massless fields; the general theorem.

## References
- W. Pauli, *The connection between spin and statistics*, Phys. Rev. **58**, 716 (1940)
- G. Lüders, B. Zumino, *Connection between spin and statistics*, Phys. Rev. **110**, 1450 (1958)
- N. Burgoyne, *On the connection of spin with statistics*, Nuovo Cimento **8**, 607 (1958)
-/

@[expose] public noncomputable section

open Matrix
open PhysicsMath.QuantumFieldTheory.FermionicFock PhysicsMath.QuantumFieldTheory.FreeField
open PhysicsMath.QuantumFieldTheory.FockSpace
open scoped InnerProductSpace

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]
  {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-- **Spin and statistics for free fields**: for test functions `g₁, g₂ ≥ 0`, both not zero, with
disjoint supports, the scalar field is local with commutators and not with anticommutators, and the
Dirac field, smeared with `g₁ u` and `g₂ u` where `β u = u`, is local with anticommutators and not
with commutators. -/
theorem spin_statistics_free_fields (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) {g₁ g₂ : TestFunction 3}
    (h₁ : ∀ x, 0 ≤ g₁ x) (h₂ : ∀ x, 0 ≤ g₂ x) (h₁0 : (g₁ : Space 3 → ℝ) ≠ 0)
    (h₂0 : (g₂ : Space 3 → ℝ) ≠ 0) (hd : Disjoint (tsupport g₁) (tsupport g₂))
    {u : Spinor m} (hu : toEuclideanCLM (𝕜 := ℂ) β u = u) (hu1 : ‖u‖ = 1) :
    -- the scalar field with commutators is local
    Commute (weylOp (Complex.I • oneParticle hM t g₁))
        (weylOp (Complex.I • oneParticle hM t g₂)) ∧
    -- the scalar field with anticommutators is not
    (anticommutingField hM t g₁ * anticommutingField hM t g₂
          + anticommutingField hM t g₂ * anticommutingField hM t g₁ ≠ 0 ∧
        ¬ Commute (anticommutingField hM t g₁) (anticommutingField hM t g₂)) ∧
    -- the Dirac field with anticommutators is local
    (diracField κ α β M t (spinorTest u g₁) * diracField κ α β M t (spinorTest u g₂)
          + diracField κ α β M t (spinorTest u g₂) * diracField κ α β M t (spinorTest u g₁) = 0 ∧
        diracField κ α β M t (spinorTest u g₁) * star (diracField κ α β M t (spinorTest u g₂))
          + star (diracField κ α β M t (spinorTest u g₂)) * diracField κ α β M t (spinorTest u g₁)
          = 0) ∧
    -- the Dirac field with commutators is not
    ∀ k₁ k₂ : ParticleSpace κ (positiveSubspace α β M),
      ⟪bosonicDiracStarExp κ α β M t (spinorTest u g₁) k₁,
            bosonicDiracStarExp κ α β M t (spinorTest u g₂) k₂⟫_ℂ
          - ⟪bosonicDiracExp κ α β M t (spinorTest u g₂) k₁,
            bosonicDiracExp κ α β M t (spinorTest u g₁) k₂⟫_ℂ ≠ 0 := by
  have hs : Spacelike t t (tsupport g₁) (tsupport g₂) := fun x hx y hy => by
    rw [sub_self, abs_zero, norm_sub_pos_iff]
    exact fun hxy => Set.disjoint_left.1 hd hx (hxy ▸ hy)
  have hsub : ∀ g : TestFunction 3, tsupport (spinorTest u g) ⊆ tsupport g := fun g =>
    closure_mono fun x hx hg => hx (by rw [spinorTest_apply, hg, Complex.ofReal_zero, zero_smul])
  refine ⟨commute_weyl_of_spacelike hM hs,
    ⟨anticomm_anticommutingField_ne_zero hM t h₁ h₂ h₁0 h₂0,
      not_commute_anticommutingField hM t h₁ h₂ h₁0 h₂0 hd⟩,
    ⟨anticomm_diracField κ t t _ _, anticomm_diracField_star_of_spacelike κ h hM
      fun x hx y hy => hs x (hsub g₁ hx) y (hsub g₂ hy)⟩,
    fun k₁ k₂ => commutator_bosonicDirac_ne_zero κ h hM t hu hu1 h₁ h₂ h₁0 h₂0 k₁ k₂⟩

end PhysicsMath.QuantumFieldTheory.DiracField
