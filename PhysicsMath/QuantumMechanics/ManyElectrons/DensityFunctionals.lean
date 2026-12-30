module

public import Mathlib.LinearAlgebra.Vandermonde
public import PhysicsMath.QuantumMechanics.ManyElectrons.GroundState

/-!
# The density as the basic variable: Levy's search and Lieb's functional

The ground state energy can be found by minimizing over densities alone:

* **Levy**: `F(ρ) = min {⟨ψ, H ψ⟩ : ρ_ψ = ρ}` does not depend on the potential, and
  `E(v) = min_ρ (F(ρ) + ∑ v ρ)`;
* **Lieb**: `F_L(ρ) = sup_v (E(v) - ∑ v ρ)` is convex, `F_L ≤ F`, with equality at the density of
  every ground state, and again `E(v) = min_ρ (F_L(ρ) + ∑ v ρ)`.

Here `ρ` runs over the densities of states (`IsRepresentable`). They form a convex set.

## Physical assumptions
Those of `Basic.lean`. Both formulas are exact. Neither gives `F` in a closed form; approximate
functionals are used in practice (Kohn–Sham scheme).

## Main definitions
- `IsRepresentable N ρ`: `ρ` is the density of a state of `N` electrons
- `levyFunctional h W N ρ`, `liebFunctional h W N ρ`

## Main results
- `convex_isRepresentable`
- `levyFunctional_addPotential`, `isLeast_levy`
- `liebFunctional_le_levyFunctional`, `convexOn_liebFunctional`,
  `IsGroundState.liebFunctional_eq`, `isLeast_lieb`

## Not covered
The description of the representable densities (all `0 ≤ ρ ≤ 1` with `∑ ρ = N`), mixed states,
the Kohn–Sham scheme.

## References
- M. Levy, *Universal variational functionals of electron densities, first-order density
  matrices, and natural spin-orbitals and solution of the v-representability problem*, Proc.
  Natl. Acad. Sci. USA 76, 6062 (1979)
- E. H. Lieb, *Density functionals for Coulomb systems*, Int. J. Quantum Chem. 24, 243 (1983)
- W. Kohn, L. J. Sham, *Self-Consistent Equations Including Exchange and Correlation Effects*,
  Phys. Rev. 140, A1133 (1965)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
  {h : Matrix X X ℂ} {W : X → X → ℝ} {ρ : X → ℝ} {ψ : (Fin N → X) → ℂ}

/-- `ρ` is the density of some state of `N` electrons. -/
def IsRepresentable (N : ℕ) (ρ : X → ℝ) : Prop :=
  ∃ ψ : (Fin N → X) → ℂ, IsState ψ ∧ density ψ = ρ

theorem IsState.isRepresentable (hψ : IsState ψ) : IsRepresentable N (density ψ) :=
  ⟨ψ, hψ, rfl⟩

/-- **The densities of states form a convex set.** -/
theorem convex_isRepresentable : Convex ℝ {ρ : X → ℝ | IsRepresentable N ρ} := by
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩ a b ha hb hab
  -- an antisymmetric sign: the Vandermonde determinant of the labels of the basis states
  let d : (Fin N → X) → ℂ := fun c =>
    (vandermonde fun j => ((Fintype.equivFin X (c j) : ℕ) : ℂ)).det
  have d0 : ∀ c : Fin N → X, Function.Injective c → d c ≠ 0 := fun c hc => by
    refine det_vandermonde_ne_zero_iff.2 fun i j e => hc ?_
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective e))
  have dswap : ∀ i j, i ≠ j → ∀ c, d (c ∘ Equiv.swap i j) = -d c := fun i j hij c => by
    have e : vandermonde (fun k => ((Fintype.equivFin X ((c ∘ Equiv.swap i j) k) : ℕ) : ℂ))
        = (vandermonde fun k => ((Fintype.equivFin X (c k) : ℕ) : ℂ)).submatrix
          (Equiv.swap i j) id := rfl
    simp only [d]
    rw [e, det_permute, Equiv.Perm.sign_swap hij]
    push_cast
    ring
  set p : (Fin N → X) → ℝ := fun c => a * ‖ψ c‖ ^ 2 + b * ‖φ c‖ ^ 2 with hp
  have p0 : ∀ c, 0 ≤ p c := fun c => by positivity
  set χ : (Fin N → X) → ℂ := fun c => (√(p c) : ℂ) * (d c / ‖d c‖) with hχ
  have normχ : ∀ c, ‖χ c‖ ^ 2 = p c := fun c => by
    by_cases hc : Function.Injective c
    · rw [hχ]
      dsimp only
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (d0 c hc)), mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (p0 c)]
    · have h1 : ψ c = 0 := not_not.1 fun e => hc (hψ.antisymm.injective_of_ne_zero e)
      have h2 : φ c = 0 := not_not.1 fun e => hc (hφ.antisymm.injective_of_ne_zero e)
      have : p c = 0 := by simp [hp, h1, h2]
      simp [hχ, this]
  have sum : ∀ f : (Fin N → X) → ℝ, ∑ c, ‖χ c‖ ^ 2 * f c
      = a * ∑ c, ‖ψ c‖ ^ 2 * f c + b * ∑ c, ‖φ c‖ ^ 2 * f c := fun f => by
    simp only [mul_sum, ← sum_add_distrib, normχ, hp]
    exact sum_congr rfl fun c _ => by ring
  refine ⟨χ, ⟨fun i j hij c => ?_, ?_⟩, funext fun x => ?_⟩
  · have e : p (c ∘ Equiv.swap i j) = p c := by
      simp only [hp, hψ.antisymm i j hij, hφ.antisymm i j hij, norm_neg]
    simp only [hχ, e, dswap i j hij, norm_neg, neg_div, mul_neg]
  · have := sum fun _ => 1
    simp only [mul_one] at this
    rw [this, hψ.norm_eq, hφ.norm_eq, mul_one, mul_one, hab]
  · exact sum fun c => (#{j | c j = x} : ℝ)

/-! ### Levy's constrained search -/

/-- **Levy's functional**: the lowest energy of the states with the density `ρ`. -/
noncomputable def levyFunctional (h : Matrix X X ℂ) (W : X → X → ℝ) (N : ℕ) (ρ : X → ℝ) : ℝ :=
  sInf (energy h W '' {ψ : (Fin N → X) → ℂ | IsState ψ ∧ density ψ = ρ})

private theorem isCompact_densityClass (ρ : X → ℝ) :
    IsCompact {ψ : (Fin N → X) → ℂ | IsState ψ ∧ density ψ = ρ} :=
  isCompact_isState.inter_right (isClosed_eq (by unfold density; fun_prop) continuous_const)

theorem levyFunctional_le (hψ : IsState ψ) :
    levyFunctional h W N (density ψ) ≤ energy h W ψ :=
  csInf_le ((isCompact_densityClass _).image (continuous_energy h W)).bddBelow
    ⟨ψ, ⟨hψ, rfl⟩, rfl⟩

/-- The minimum in Levy's search is attained. -/
theorem IsRepresentable.exists_levyFunctional (hρ : IsRepresentable N ρ) (h : Matrix X X ℂ)
    (W : X → X → ℝ) : ∃ ψ : (Fin N → X) → ℂ,
      IsState ψ ∧ density ψ = ρ ∧ energy h W ψ = levyFunctional h W N ρ := by
  obtain ⟨ψ, hψ, e⟩ := ((isCompact_densityClass ρ).image (continuous_energy h W)).sInf_mem
    (Set.Nonempty.image (energy h W) hρ)
  exact ⟨ψ, hψ.1, hψ.2, e⟩

/-- **The potential enters only through the density**: `F_v(ρ) = F(ρ) + ∑ v ρ`. -/
theorem levyFunctional_addPotential (hρ : IsRepresentable N ρ) (v : X → ℝ) :
    levyFunctional (addPotential h v) W N ρ = levyFunctional h W N ρ + ∑ x, v x * ρ x := by
  obtain ⟨ψ, hψ, rfl, e⟩ := hρ.exists_levyFunctional h W
  obtain ⟨ψ', hψ', hρ', e'⟩ := hρ.exists_levyFunctional (addPotential h v) W
  apply le_antisymm
  · rw [← e, ← energy_addPotential]
    exact levyFunctional_le hψ
  · rw [← e', energy_addPotential, hρ', add_le_add_iff_right, ← hρ']
    exact levyFunctional_le hψ'

/-- `E(v) ≤ F(ρ) + ∑ v ρ`. -/
theorem groundEnergy_le_levy (hρ : IsRepresentable N ρ) (v : X → ℝ) :
    groundEnergy (addPotential h v) W N ≤ levyFunctional h W N ρ + ∑ x, v x * ρ x := by
  obtain ⟨ψ, hψ, rfl, e⟩ := hρ.exists_levyFunctional h W
  rw [← e, ← energy_addPotential]
  exact groundEnergy_le hψ

/-- At the density of a ground state Levy's search gives the ground state. -/
theorem IsGroundState.levyFunctional_add {v : X → ℝ}
    (hψ : IsGroundState (addPotential h v) W ψ) :
    levyFunctional h W N (density ψ) + ∑ x, v x * density ψ x
      = groundEnergy (addPotential h v) W N := by
  refine le_antisymm ?_ (groundEnergy_le_levy hψ.toIsState.isRepresentable v)
  rw [← hψ.energy_eq, energy_addPotential, add_le_add_iff_right]
  exact levyFunctional_le hψ.toIsState

/-- **Levy**: `E(v) = min_ρ (F(ρ) + ∑ v ρ)`. -/
theorem isLeast_levy (hN : N ≤ Fintype.card X) (v : X → ℝ) :
    IsLeast ((fun ρ => levyFunctional h W N ρ + ∑ x, v x * ρ x) '' {ρ | IsRepresentable N ρ})
      (groundEnergy (addPotential h v) W N) := by
  obtain ⟨ψ, hψ⟩ := exists_isGroundState hN (addPotential h v) W
  refine ⟨⟨_, hψ.toIsState.isRepresentable, hψ.levyFunctional_add⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact groundEnergy_le_levy hρ v

/-! ### Lieb's functional -/

/-- **Lieb's functional** `sup_v (E(v) - ∑ v ρ)`. It is meant for densities of states; for other
`ρ` the supremum can be infinite. -/
noncomputable def liebFunctional (h : Matrix X X ℂ) (W : X → X → ℝ) (N : ℕ) (ρ : X → ℝ) : ℝ :=
  ⨆ v : X → ℝ, (groundEnergy (addPotential h v) W N - ∑ x, v x * ρ x)

private theorem bddAbove_lieb (hρ : IsRepresentable N ρ) :
    BddAbove (Set.range fun v : X → ℝ =>
      groundEnergy (addPotential h v) W N - ∑ x, v x * ρ x) := by
  refine ⟨levyFunctional h W N ρ, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact sub_le_iff_le_add.2 (groundEnergy_le_levy hρ v)

/-- `E(v) ≤ F_L(ρ) + ∑ v ρ`. -/
theorem groundEnergy_le_lieb (hρ : IsRepresentable N ρ) (v : X → ℝ) :
    groundEnergy (addPotential h v) W N ≤ liebFunctional h W N ρ + ∑ x, v x * ρ x :=
  sub_le_iff_le_add.1 (le_ciSup (bddAbove_lieb hρ) v)

/-- **Lieb's functional is at most Levy's.** -/
theorem liebFunctional_le_levyFunctional (hρ : IsRepresentable N ρ) :
    liebFunctional h W N ρ ≤ levyFunctional h W N ρ :=
  ciSup_le fun v => sub_le_iff_le_add.2 (groundEnergy_le_levy hρ v)

/-- **Lieb's functional is convex.** -/
theorem convexOn_liebFunctional :
    ConvexOn ℝ {ρ : X → ℝ | IsRepresentable N ρ} (liebFunctional h W N) := by
  refine ⟨convex_isRepresentable, fun ρ hρ ρ' hρ' a b ha hb hab => ciSup_le fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_lieb (h := h) (W := W) hρ) v) ha
  have h2 := mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_lieb (h := h) (W := W) hρ') v) hb
  refine le_of_eq_of_le ?_ (add_le_add h1 h2)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_left_comm (v _), ← mul_sum]
  linear_combination (-groundEnergy (addPotential h v) W N) * hab

/-- **At the density of a ground state the two functionals agree.** -/
theorem IsGroundState.liebFunctional_eq {v : X → ℝ}
    (hψ : IsGroundState (addPotential h v) W ψ) :
    liebFunctional h W N (density ψ) = levyFunctional h W N (density ψ) := by
  have hρ := hψ.toIsState.isRepresentable
  refine le_antisymm (liebFunctional_le_levyFunctional hρ) ?_
  have h1 := groundEnergy_le_lieb (h := h) (W := W) hρ v
  rw [← hψ.levyFunctional_add] at h1
  exact le_of_add_le_add_right h1

/-- **Lieb**: `E(v) = min_ρ (F_L(ρ) + ∑ v ρ)`. -/
theorem isLeast_lieb (hN : N ≤ Fintype.card X) (v : X → ℝ) :
    IsLeast ((fun ρ => liebFunctional h W N ρ + ∑ x, v x * ρ x) '' {ρ | IsRepresentable N ρ})
      (groundEnergy (addPotential h v) W N) := by
  obtain ⟨ψ, hψ⟩ := exists_isGroundState hN (addPotential h v) W
  refine ⟨⟨_, hψ.toIsState.isRepresentable, ?_⟩, ?_⟩
  · dsimp only
    rw [hψ.liebFunctional_eq, hψ.levyFunctional_add]
  rintro _ ⟨ρ, hρ, rfl⟩
  exact groundEnergy_le_lieb hρ v

end PhysicsMath.QuantumMechanics.ManyElectrons
