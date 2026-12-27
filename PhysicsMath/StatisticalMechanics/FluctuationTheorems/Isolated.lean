module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Jarzynski

/-!
# Jarzynski's equality for an isolated system

An isolated system is driven from outside. Its dynamics is deterministic and reversible: the
microstate `x` at the start determines the microstate `φ x` at the end, where `φ` is a bijection of
the microstates. A bijection preserves the counting measure, the finite counterpart of the
conservation of phase-space volume in Liouville's theorem. The work is the whole change of the
energy.

## Physical assumptions
- The dynamics is a bijection `φ` of the microstates. This is part of the type of `φ`.
- `StartsInEquilibrium`: the initial microstate is canonically distributed, for example because the
  system was in contact with a bath before the start.

No assumption about stochastic dynamics is made.

## Main results
- `jarzynski_isolated`: `⟨exp (-β (E' (φ x) - E x))⟩ = Z' / Z`
- `freeEnergy_sub_le_expect_isolated`: `⟨E' (φ x) - E x⟩ ≥ F' - F`

## References
- C. Jarzynski, *Comparison of far-from-equilibrium work relations*, C. R. Phys. **8**, 495 (2007)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E E' p : ι → ℝ} {β : ℝ}

omit [Nonempty ι] in
/-- **Jarzynski's equality for an isolated system**: `⟨exp (-β W)⟩ = Z' / Z` with
`W x = E' (φ x) - E x`. It holds for every real `β`. -/
theorem jarzynski_isolated (h₀ : StartsInEquilibrium E β p) (φ : ι ≃ ι) (E' : ι → ℝ) :
    expect p (fun x => exp (-β * (E' (φ x) - E x)))
      = partitionFunction E' β / partitionFunction E β := by
  have h : ∀ x, p x * exp (-β * (E' (φ x) - E x))
      = exp (-β * E' (φ x)) / partitionFunction E β := fun x => by
    rw [h₀, canonical, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  simp only [expect, h, ← Finset.sum_div]
  rw [φ.sum_comp fun y => exp (-β * E' y)]
  rfl

/-- The second law for an isolated system: the mean work is at least `F' - F`. -/
theorem freeEnergy_sub_le_expect_isolated (hβ : 0 < β) (h₀ : StartsInEquilibrium E β p)
    (φ : ι ≃ ι) (E' : ι → ℝ) :
    freeEnergy E' β⁻¹ - freeEnergy E β⁻¹ ≤ expect p (fun x => E' (φ x) - E x) := by
  set ΔF := freeEnergy E' β⁻¹ - freeEnergy E β⁻¹ with hΔF
  have hP : IsDistribution p := h₀ ▸ isDistribution_canonical E β
  have h₁ : expect p (fun x => exp (-(β * (E' (φ x) - E x - ΔF)))) = 1 := by
    have h : ∀ x, p x * exp (-(β * (E' (φ x) - E x - ΔF)))
        = p x * exp (-β * (E' (φ x) - E x)) * exp (β * ΔF) := fun x => by
      rw [mul_assoc, ← exp_add]; congr 2; ring
    have hj := jarzynski_isolated h₀ φ E'
    rw [← exp_neg_mul_freeEnergy_sub E E' hβ.ne', ← hΔF, expect] at hj
    simp only [expect, h, ← Finset.sum_mul, hj, ← exp_add]
    rw [neg_mul, neg_add_cancel, exp_zero]
  have h := expect_nonneg_of_expect_exp_neg_le_one hP h₁.le
  have hsplit : expect p (fun x => β * (E' (φ x) - E x - ΔF))
      = β * (expect p (fun x => E' (φ x) - E x) - ΔF) := by
    have hx : ∀ x, p x * (β * (E' (φ x) - E x - ΔF))
        = β * (p x * (E' (φ x) - E x)) - β * ΔF * p x := fun x => by ring
    simp only [expect, hx, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.sum_eq_one]
    ring
  rw [hsplit] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hβ)

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
