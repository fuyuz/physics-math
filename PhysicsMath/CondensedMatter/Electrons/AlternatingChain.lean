module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhysicsMath.CondensedMatter.Electrons.TwoOrbital

/-!
# The chain with alternating hoppings

Two sites per cell, with the hopping `t₁` inside the cell and `t₂` to the next cell (the model of
Su, Schrieffer and Heeger). It has the two bands `±|t₁ + t₂ e^{iθ}|`. The smallest distance
between them is `2 ||t₁| - |t₂||`: the chain is an insulator at half filling exactly if
`|t₁| ≠ |t₂|`.

## Physical assumptions
None beyond the description of the system: non-interacting electrons in the given hopping
Hamiltonian, with real hoppings.

## Not covered
The topological properties of the two insulating phases (winding number and edge states) are in
`TopologicalChains/`. The dimerization is given; why a chain
dimerizes is shown in `PeierlsInstability/`.

## Main results
- `charpoly_alternatingChain`: the spectrum of the finite chain
- `isLeast_norm_chainFactor`: the band gap
- `exists_chainFactor_eq_zero_iff`: the gap closes exactly for `|t₁| = |t₂|`

## References
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex Polynomial Set
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open scoped Real

/-- The function `t₁ + t₂ e^{iθ}`; the energies of the chain are `±` its absolute value. -/
noncomputable def chainFactor (t₁ t₂ θ : ℝ) : ℂ := t₁ + t₂ * exp (θ * I)

/-- The Hamiltonian of the chain of `N` cells with alternating hoppings. -/
noncomputable def alternatingChain (N : ℕ) (t₁ t₂ : ℝ) :
    Matrix (Site 1 N × Fin 2) (Site 1 N × Fin 2) ℂ :=
  bipartiteHamiltonian 0 ![t₁, t₂] ![0, step 0]

/-- **The two bands** of the chain are `±|t₁ + t₂ e^{2πiκ/N}|`. -/
theorem charpoly_alternatingChain (N : ℕ) [NeZero N] (t₁ t₂ : ℝ) :
    (alternatingChain N t₁ t₂).charpoly
      = ∏ κ : Site 1 N,
        (X - C (‖chainFactor t₁ t₂ (2 * π * latticePoint κ 0)‖ : ℂ))
          * (X + C (‖chainFactor t₁ t₂ (2 * π * latticePoint κ 0)‖ : ℂ)) := by
  rw [alternatingChain, charpoly_bipartite]
  refine Finset.prod_congr rfl fun κ _ => ?_
  have h : ∑ b, ((![t₁, t₂] b : ℝ) : ℂ) * planeWave κ ((![0, step 0] : Fin 2 → Site 1 N) b)
      = chainFactor t₁ t₂ (2 * π * latticePoint κ 0) := by
    have zero : planeWave κ 0 = 1 := by simp [planeWave]
    simp [Fin.sum_univ_two, zero, planeWave_step_eq_exp, chainFactor]
  rw [h, chiralEnergy_zero_mass]

theorem norm_exp_mul_I_mul (t θ : ℝ) : ‖(t : ℂ) * exp (θ * I)‖ = |t| := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]

theorem norm_chainFactor_le (t₁ t₂ θ : ℝ) : ‖chainFactor t₁ t₂ θ‖ ≤ |t₁| + |t₂| := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_real, Real.norm_eq_abs, norm_exp_mul_I_mul]

/-- **The band gap**: the smallest value of the upper band is `||t₁| - |t₂||`, so the two bands
are separated by `2 ||t₁| - |t₂||`. -/
theorem isLeast_norm_chainFactor (t₁ t₂ : ℝ) :
    IsLeast (range fun θ => ‖chainFactor t₁ t₂ θ‖) (|(|t₁| - |t₂|)|) := by
  have zero : ‖chainFactor t₁ t₂ 0‖ = |t₁ + t₂| := by
    rw [chainFactor, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← ofReal_add, norm_real,
      Real.norm_eq_abs]
  have pi : ‖chainFactor t₁ t₂ π‖ = |t₁ - t₂| := by
    rw [chainFactor, exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, ← ofReal_sub, norm_real,
      Real.norm_eq_abs]
  constructor
  · have h : |t₁ + t₂| = |(|t₁| - |t₂|)| ∨ |t₁ - t₂| = |(|t₁| - |t₂|)| := by
      rcases abs_cases t₁ with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases abs_cases t₂ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
      · exact Or.inr rfl
      · left
        rw [sub_neg_eq_add]
      · left
        rw [← abs_neg]
        congr 1
        ring
      · right
        rw [← abs_neg]
        congr 1
        ring
    rcases h with h | h
    · exact ⟨0, zero.trans h⟩
    · exact ⟨π, pi.trans h⟩
  · rintro _ ⟨θ, rfl⟩
    have h := abs_norm_sub_norm_le (t₁ : ℂ) (-((t₂ : ℂ) * exp (θ * I)))
    rwa [norm_neg, norm_exp_mul_I_mul, norm_real, Real.norm_eq_abs, sub_neg_eq_add] at h

/-- **The gap closes** exactly if the two hoppings have the same strength. -/
theorem exists_chainFactor_eq_zero_iff (t₁ t₂ : ℝ) :
    (∃ θ, chainFactor t₁ t₂ θ = 0) ↔ |t₁| = |t₂| := by
  have least := isLeast_norm_chainFactor t₁ t₂
  constructor
  · rintro ⟨θ, h⟩
    have := least.2 ⟨θ, rfl⟩
    simp only [h, norm_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · intro h
    obtain ⟨θ, hθ⟩ := least.1
    exact ⟨θ, norm_eq_zero.1 (hθ.trans (by rw [h, sub_self, abs_zero]))⟩

end PhysicsMath.CondensedMatter.Electrons
