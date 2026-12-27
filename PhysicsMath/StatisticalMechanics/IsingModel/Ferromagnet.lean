module

public import PhysicsMath.Mathematics.GriffithsInequalities
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# Griffiths' inequalities for a finite ferromagnet

A finite set of sites carries spins `±1` with arbitrary pair couplings `J x y` and fields `h x`,
and the energy `-∑ J x y σ_x σ_y - ∑ h x σ_x`. The Gibbs state is the canonical distribution.

## Physical assumptions
- The model is ferromagnetic: `0 ≤ J x y` and `0 ≤ h x`, at inverse temperature `0 ≤ β`.

## Main results
- `correlation_nonneg`: the first inequality `0 ≤ ⟨σ_A⟩`
- `correlation_mul_le`: the second inequality `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`
- `correlation_mono`: `⟨σ_A⟩` increases with every coupling and every field

## References
- R. B. Griffiths, J. Math. Phys. **8**, 478 (1967); D. G. Kelly, S. Sherman, J. Math. Phys. **9**,
  466 (1968)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The energy `-∑ J x y σ_x σ_y - ∑ h x σ_x` of the spin configuration `σ`. -/
def ferromagnetEnergy (J : V → V → ℝ) (h : V → ℝ) (σ : V → ℤˣ) : ℝ :=
  -(∑ x, ∑ y, J x y * (signValue (σ x) * signValue (σ y))) - ∑ x, h x * signValue (σ x)

/-- The product `σ_A` of the spins in the set `A`, as a character of the configurations. -/
def spinProduct (A : Finset V) : (V → ℤˣ) →* ℤˣ :=
  ∏ x ∈ A, Pi.evalMonoidHom (fun _ : V => ℤˣ) x

/-- The correlation `⟨σ_A⟩` in the Gibbs state at inverse temperature `β`. -/
noncomputable def correlation (J : V → V → ℝ) (h : V → ℝ) (β : ℝ) (A : Finset V) : ℝ :=
  ∑ σ, canonical (ferromagnetEnergy J h) β σ * signValue (spinProduct A σ)

/-- The couplings of the pairs and the fields, times `β`. -/
private def coupling (J : V → V → ℝ) (h : V → ℝ) (β : ℝ) : (V × V) ⊕ V → ℝ :=
  Sum.elim (fun p => β * J p.1 p.2) fun x => β * h x

/-- The characters that the couplings multiply. -/
private def interaction : (V × V) ⊕ V → (V → ℤˣ) →* ℤˣ :=
  Sum.elim
    (fun p => Pi.evalMonoidHom (fun _ : V => ℤˣ) p.1 * Pi.evalMonoidHom (fun _ : V => ℤˣ) p.2)
    fun x => Pi.evalMonoidHom (fun _ : V => ℤˣ) x

private theorem correlation_eq (J : V → V → ℝ) (h : V → ℝ) (β : ℝ) (A : Finset V) :
    correlation J h β A = characterExpect (coupling J h β) interaction
      fun σ => signValue (spinProduct A σ) := by
  have hw : ∀ σ : V → ℤˣ, exp (-β * ferromagnetEnergy J h σ)
      = characterWeight (coupling J h β) interaction σ := fun σ => by
    refine congrArg _ ?_
    simp only [ferromagnetEnergy, coupling, interaction, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_prod_type, MonoidHom.mul_apply, Pi.evalMonoidHom_apply, map_mul,
      mul_assoc, ← mul_sum]
    ring
  simp only [correlation, canonical, partitionFunction, characterExpect, hw, div_mul_eq_mul_div,
    ← sum_div, mul_comm (characterWeight _ _ _)]

variable {J J' : V → V → ℝ} {h h' : V → ℝ} {β : ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem coupling_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hh : ∀ x, 0 ≤ h x) (hβ : 0 ≤ β) :
    ∀ b, 0 ≤ coupling J h β b
  | .inl _ => mul_nonneg hβ (hJ _ _)
  | .inr _ => mul_nonneg hβ (hh _)

/-- **First Griffiths inequality**: `0 ≤ ⟨σ_A⟩`. -/
theorem correlation_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hh : ∀ x, 0 ≤ h x) (hβ : 0 ≤ β)
    (A : Finset V) : 0 ≤ correlation J h β A := by
  rw [correlation_eq]
  exact characterExpect_nonneg (coupling_nonneg hJ hh hβ) _

/-- **Second Griffiths inequality**: `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`. Here `σ_A σ_B` is the product
of the two products of spins, which is `σ_C` for the symmetric difference `C` of `A` and `B`. -/
theorem correlation_mul_le (hJ : ∀ x y, 0 ≤ J x y) (hh : ∀ x, 0 ≤ h x) (hβ : 0 ≤ β)
    (A B : Finset V) :
    correlation J h β A * correlation J h β B
      ≤ ∑ σ, canonical (ferromagnetEnergy J h) β σ
          * (signValue (spinProduct A σ) * signValue (spinProduct B σ)) := by
  have := correlation_eq J h β
  have hAB : ∑ σ, canonical (ferromagnetEnergy J h) β σ
        * (signValue (spinProduct A σ) * signValue (spinProduct B σ))
      = characterExpect (coupling J h β) interaction
          fun σ => signValue (spinProduct A σ) * signValue (spinProduct B σ) := by
    have hw : ∀ σ : V → ℤˣ, exp (-β * ferromagnetEnergy J h σ)
        = characterWeight (coupling J h β) interaction σ := fun σ => by
      refine congrArg _ ?_
      simp only [ferromagnetEnergy, coupling, interaction, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fintype.sum_prod_type, MonoidHom.mul_apply, Pi.evalMonoidHom_apply, map_mul,
        mul_assoc, ← mul_sum]
      ring
    simp only [canonical, partitionFunction, characterExpect, hw, div_mul_eq_mul_div,
      ← sum_div, mul_comm (characterWeight _ _ _)]
  rw [hAB, this, this]
  exact characterExpect_mul_le (coupling_nonneg hJ hh hβ) _ _

/-- **The correlations increase with every coupling and every field.** -/
theorem correlation_mono (hJ : ∀ x y, 0 ≤ J x y) (hh : ∀ x, 0 ≤ h x) (hβ : 0 ≤ β)
    (hJJ : ∀ x y, J x y ≤ J' x y) (hhh : ∀ x, h x ≤ h' x) (A : Finset V) :
    correlation J h β A ≤ correlation J' h' β A := by
  rw [correlation_eq, correlation_eq]
  refine characterExpect_mono (coupling_nonneg hJ hh hβ) (fun b => ?_) _
  cases b with
  | inl p => exact mul_le_mul_of_nonneg_left (hJJ _ _) hβ
  | inr x => exact mul_le_mul_of_nonneg_left (hhh _) hβ

end PhysicsMath.StatisticalMechanics.IsingModel
