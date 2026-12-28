module

public import PhysicsMath.Mathematics.FourPointInequality
public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Graph

/-!
# The four-point function with free boundary conditions

With free boundary conditions the Ising model in a finite region is the ferromagnet without field
on the graph of the bonds with both ends in the region. So the fourth cumulant of the spins is not
positive:

`⟨σ_x σ_y σ_z σ_w⟩ ≤ ⟨σ_x σ_y⟩⟨σ_z σ_w⟩ + ⟨σ_x σ_z⟩⟨σ_y σ_w⟩ + ⟨σ_x σ_w⟩⟨σ_y σ_z⟩`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
  which follows from the principle of maximum entropy.

## Main definitions
- `freeEnds`: the graph of the bonds inside a region

## Main results
- `expectation_free_setChar`: the free state is that of the random currents on this graph
- `fourPoint_le`: the inequality

## References
- J. L. Lebowitz, Commun. Math. Phys. **35**, 87 (1974)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Finset PhysicsMath.Mathematics
open scoped NNReal symmDiff

variable {d : ℕ} {β : ℝ}

/-- The bonds with both ends in `Λ`. -/
abbrev FreeEdge (Λ : Finset (Site d)) := {b : Bond d // b.1 ∈ Λ ∧ b.head ∈ Λ}

/-- There are finitely many bonds inside a finite region. -/
noncomputable instance (Λ : Finset (Site d)) : Fintype (FreeEdge Λ) :=
  Fintype.subtype ((bonds Λ).filter fun b => b.1 ∈ Λ ∧ b.head ∈ Λ) fun b => by
    rw [mem_filter, mem_bonds]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl h.1, h⟩⟩

/-- The graph of the bonds inside `Λ`. -/
def freeEnds (Λ : Finset (Site d)) (e : FreeEdge Λ) : Λ × Λ :=
  (⟨e.1.1, e.2.1⟩, ⟨e.1.head, e.2.2⟩)

/-- With free boundary conditions only the bonds inside `Λ` carry energy. -/
private theorem characterWeight_free (hβ : 0 ≤ β) (Λ : Finset (Site d)) (σ : Config Λ) :
    characterWeight (fun b : bonds Λ => β * bondFactor Λ 0 b.1) (fun b => bondChar Λ b.1) σ
      = characterWeight (fun _ : FreeEdge Λ => (β.toNNReal : ℝ))
          (fun e => setChar (edgeSet (freeEnds Λ) e)) σ := by
  unfold characterWeight
  refine congrArg _ ?_
  have hinner : ∀ e : FreeEdge Λ,
      (β.toNNReal : ℝ) * signValue (setChar (edgeSet (freeEnds Λ) e) σ)
        = β * bondFactor Λ 0 e.1 * signValue (bondChar Λ e.1 σ) := by
    intro e
    rw [edgeSet, setChar_pair, Real.coe_toNNReal β hβ, bondFactor, ite_eq_left e.2, mul_one,
      bondChar, MonoidHom.mul_apply, siteChar, siteChar, dite_eq_left e.2.1, dite_eq_left e.2.2]
    simp only [freeEnds, Pi.evalMonoidHom_apply]
  simp only [hinner]
  have hfree : ∑ e : FreeEdge Λ, β * bondFactor Λ 0 e.1 * signValue (bondChar Λ e.1 σ)
      = ∑ b ∈ (bonds Λ).filter fun b => b.1 ∈ Λ ∧ b.head ∈ Λ,
          β * bondFactor Λ 0 b * signValue (bondChar Λ b σ) :=
    (sum_subtype _ (fun b => by
      rw [mem_filter, mem_bonds]
      exact ⟨fun h => h.2, fun h => ⟨Or.inl h.1, h⟩⟩)
      fun b => β * bondFactor Λ 0 b * signValue (bondChar Λ b σ)).symm
  rw [hfree, sum_filter, ← sum_coe_sort (bonds Λ)]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · rw [bondFactor, ite_eq_right h, mul_zero, zero_mul]

/-- **The free state** of `Λ` is the state of the graph of the bonds inside `Λ`. -/
theorem expectation_free_setChar (hβ : 0 ≤ β) (Λ : Finset (Site d)) (A : Finset Λ) :
    expectation Λ 0 (fun _ => β) (fun σ => signValue (setChar A σ))
      = currentCorr (freeEnds Λ) (fun _ => β.toNNReal) A := by
  unfold expectation currentCorr characterExpect
  simp only [characterWeight_free hβ]

/-- The product of two spins inside the region, as a character. -/
theorem spin_mul_spin_eq_setChar {Λ : Finset (Site d)} {x y : Site d} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (η : ℝ) (σ : Config Λ) :
    spin Λ η σ x * spin Λ η σ y
      = signValue (setChar ({⟨x, hx⟩} ∆ {⟨y, hy⟩}) σ) := by
  rw [setChar_pair, map_mul, spin, spin, dite_eq_left hx, dite_eq_left hy]

/-- The two-point function as a correlation of the graph of the bonds inside `Λ`. -/
theorem twoPoint_eq_currentCorr (hβ : 0 ≤ β) {Λ : Finset (Site d)} {x y : Site d} (hx : x ∈ Λ)
    (hy : y ∈ Λ) :
    twoPoint Λ β x y
      = currentCorr (freeEnds Λ) (fun _ => β.toNNReal) ({⟨x, hx⟩} ∆ {⟨y, hy⟩}) := by
  rw [← expectation_free_setChar hβ, twoPoint]
  simp only [spin_mul_spin_eq_setChar hx hy]

/-- **The four-point function** of the free state is at most the sum of the three products of
two-point functions. -/
theorem fourPoint_le (hβ : 0 ≤ β) (Λ : Finset (Site d)) (x y z w : Site d) :
    expectation Λ 0 (fun _ => β)
        (fun σ => spin Λ 0 σ x * spin Λ 0 σ y * (spin Λ 0 σ z * spin Λ 0 σ w))
      ≤ twoPoint Λ β x y * twoPoint Λ β z w + twoPoint Λ β x z * twoPoint Λ β y w
        + twoPoint Λ β x w * twoPoint Λ β y z := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ
  · obtain ⟨hx, hy, hz, hw⟩ := h
    have h4 : ∀ σ : Config Λ,
        spin Λ 0 σ x * spin Λ 0 σ y * (spin Λ 0 σ z * spin Λ 0 σ w)
          = signValue (setChar (({⟨x, hx⟩} ∆ {⟨y, hy⟩}) ∆ ({⟨z, hz⟩} ∆ {⟨w, hw⟩})) σ) := by
      intro σ
      rw [spin_mul_spin_eq_setChar hx hy, spin_mul_spin_eq_setChar hz hw, ← map_mul,
        ← MonoidHom.mul_apply, setChar_mul]
    simp only [h4]
    rw [expectation_free_setChar hβ, twoPoint_eq_currentCorr hβ hx hy,
      twoPoint_eq_currentCorr hβ hz hw, twoPoint_eq_currentCorr hβ hx hz,
      twoPoint_eq_currentCorr hβ hy hw, twoPoint_eq_currentCorr hβ hx hw,
      twoPoint_eq_currentCorr hβ hy hz]
    exact currentCorr_four_le _ _ _ _ _
  · have h0 : ∀ σ : Config Λ,
        spin Λ 0 σ x * spin Λ 0 σ y * (spin Λ 0 σ z * spin Λ 0 σ w) = 0 := by
      intro σ
      simp only [not_and_or] at h
      rcases h with h | h | h | h <;> rw [spin_of_notMem h] <;> ring
    simp only [h0]
    rw [show expectation Λ 0 (fun _ => β) (fun _ => 0) = 0 from characterExpect_const 0]
    have h2 : ∀ a b, 0 ≤ twoPoint Λ β a b := fun a b => twoPoint_nonneg hβ Λ a b
    exact add_nonneg (add_nonneg (mul_nonneg (h2 _ _) (h2 _ _)) (mul_nonneg (h2 _ _) (h2 _ _)))
      (mul_nonneg (h2 _ _) (h2 _ _))

end PhysicsMath.StatisticalMechanics.IsingModel
