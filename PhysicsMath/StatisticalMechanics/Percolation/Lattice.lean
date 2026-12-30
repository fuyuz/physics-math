module

public import PhysicsMath.StatisticalMechanics.Percolation.PathCounting
public import PhysicsMath.StatisticalMechanics.Percolation.ZeroOne

/-!
# Percolation on `ℤ^d`

The bonds of the lattice `ℤ^d` join nearest neighbours. Each site has at most `2d` neighbours, so
`p_c ≥ 1/(2d - 1)`; on the line this gives `p_c = 1`, there is no transition. The lattice of
dimension `d` is part of that of every larger dimension, so `p_c` decreases with `d`.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on the nearest-neighbour bonds of `ℤ^d`.

## Main definitions
- `latticeGraph d`

## Main results
- `theta_latticeGraph_eq`: `θ` is the same at every site
- `inv_le_criticalProbability_latticeGraph`: `p_c ≥ 1/(2d - 1)`
- `criticalProbability_latticeGraph_one`: `p_c = 1` on the line
- `criticalProbability_latticeGraph_anti`: `p_c` does not increase with the dimension

Not covered: the behaviour of `p_c` in high dimensions.

## References
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*,
  Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory SimpleGraph Finset unitInterval

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {d d' : ℕ} {p : I}

/-- The unit vector `e_i` of `ℤ^d`. -/
abbrev latticeStep (i : Fin d) : Fin d → ℤ := Pi.single i 1

theorem latticeStep_ne_zero (i : Fin d) : latticeStep i ≠ 0 := fun h => by
  simpa using congrFun h i

/-- The **hypercubic lattice**: `x` and `y` are neighbours if they differ by a unit vector. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∃ i, y = x + latticeStep i ∨ x = y + latticeStep i
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, h⟩ => latticeStep_ne_zero i (by simp at h)⟩

theorem latticeGraph_adj_add_step (x : Fin d → ℤ) (i : Fin d) :
    (latticeGraph d).Adj x (x + latticeStep i) := ⟨i, Or.inl rfl⟩

/-- The `2d` candidates for the neighbours of `x`. -/
def latticeNeighbors (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  univ.image (fun i => x + latticeStep i) ∪ univ.image (fun i => x - latticeStep i)

theorem neighborSet_latticeGraph_subset (x : Fin d → ℤ) :
    (latticeGraph d).neighborSet x ⊆ latticeNeighbors x := fun y ⟨i, h⟩ => by
  simp only [latticeNeighbors, coe_union, coe_image, coe_univ, Set.image_univ]
  rcases h with rfl | h
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, by rw [h]; exact add_sub_cancel_right _ _⟩

noncomputable instance : (latticeGraph d).LocallyFinite := fun x =>
  ((latticeNeighbors x).finite_toSet.subset (neighborSet_latticeGraph_subset x)).fintype

/-- A site of `ℤ^d` has at most `2d` neighbours. -/
theorem degree_latticeGraph_le (x : Fin d → ℤ) : (latticeGraph d).degree x ≤ 2 * d := by
  rw [← card_neighborFinset_eq_degree]
  have h : (latticeGraph d).neighborFinset x ⊆ latticeNeighbors x := fun y hy =>
    neighborSet_latticeGraph_subset x ((mem_neighborFinset _ _ _).1 hy)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (card_image_le.trans_eq (by simp)) (card_image_le.trans_eq (by simp))

/-- The translation by `v` is an automorphism of the lattice. -/
def latticeTranslation (v : Fin d → ℤ) : latticeGraph d ≃g latticeGraph d where
  toEquiv := Equiv.addRight v
  map_rel_iff' {a b} := by
    change (∃ i, b + v = a + v + latticeStep i ∨ a + v = b + v + latticeStep i)
      ↔ ∃ i, b = a + latticeStep i ∨ a = b + latticeStep i
    simp only [add_right_comm _ v, add_left_inj]

/-- **Translation invariance**: `θ` is the same at every site. -/
theorem theta_latticeGraph_eq (p : I) (x y : Fin d → ℤ) :
    theta (latticeGraph d) p x = theta (latticeGraph d) p y := by
  have h : ∀ a b : Fin d → ℤ, theta (latticeGraph d) p a ≤ theta (latticeGraph d) p b :=
    fun a b => by
      have := theta_le_of_hom (latticeTranslation (b - a)).toEmbedding.toHom
        (latticeTranslation (b - a)).toEquiv.injective p a
      have hab : (latticeTranslation (b - a)).toEmbedding.toHom a = b := add_sub_cancel a b
      rwa [hab] at this
  exact le_antisymm (h x y) (h y x)

theorem criticalProbability_latticeGraph_eq (x y : Fin d → ℤ) :
    criticalProbability (latticeGraph d) x = criticalProbability (latticeGraph d) y := by
  simp only [criticalProbability, theta_latticeGraph_eq _ x y]

/-- The lattice is connected. -/
theorem preconnected_latticeGraph (d : ℕ) : (latticeGraph d).Preconnected := by
  have hline : ∀ (x : Fin d → ℤ) (i : Fin d) (n : ℤ),
      (latticeGraph d).Reachable x (x + Pi.single i n) := by
    intro x i n
    have hstep : ∀ m : ℤ, (latticeGraph d).Reachable (x + Pi.single i m)
        (x + Pi.single i (m + 1)) := fun m => by
      rw [Pi.single_add, ← add_assoc]
      exact (latticeGraph_adj_add_step _ i).reachable
    induction n using Int.induction_on with
    | zero => rw [Pi.single_zero, add_zero]
    | succ n ih => exact ih.trans (hstep n)
    | pred n ih =>
      have := (hstep (-n - 1)).symm
      rw [sub_add_cancel] at this
      exact ih.trans this
  have key : ∀ (x v : Fin d → ℤ) (s : Finset (Fin d)),
      (latticeGraph d).Reachable x (x + ∑ i ∈ s, Pi.single i (v i)) := by
    intro x v s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, add_zero]
    | insert a s ha ih =>
      rw [sum_insert ha, add_comm (Pi.single a (v a) : Fin d → ℤ), ← add_assoc]
      exact ih.trans (hline _ a (v a))
  intro x y
  have := key x (y - x) univ
  rwa [univ_sum_single, add_sub_cancel] at this

/-- **`p_c ≥ 1/(2d - 1)`** on `ℤ^d`. -/
theorem inv_le_criticalProbability_latticeGraph (hd : d ≠ 0) (x : Fin d → ℤ) :
    (2 * (d : ℝ) - 1)⁻¹ ≤ criticalProbability (latticeGraph d) x := by
  have h := inv_le_criticalProbability (G := latticeGraph d) degree_latticeGraph_le
    (by omega) x
  have hc : (((2 * d - 1 : ℕ)) : ℝ) = 2 * d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rwa [hc] at h

/-- **On the line there is no transition**: `p_c = 1`. -/
theorem criticalProbability_latticeGraph_one (x : Fin 1 → ℤ) :
    criticalProbability (latticeGraph 1) x = 1 := by
  refine le_antisymm (criticalProbability_mem_Icc _ x).2 ?_
  have h := inv_le_criticalProbability_latticeGraph one_ne_zero x
  norm_num at h
  exact h

/-- The lattice of dimension `d` lies in that of dimension `d' ≥ d`. -/
noncomputable def latticeInclusion (h : d ≤ d') : latticeGraph d →g latticeGraph d' where
  toFun x := Function.extend (Fin.castLE h) x 0
  map_rel' := by
    have hinj := Fin.castLE_injective h
    have hadd : ∀ (a : Fin d → ℤ) (i : Fin d),
        Function.extend (Fin.castLE h) (a + latticeStep i) 0
          = Function.extend (Fin.castLE h) a 0 + latticeStep (Fin.castLE h i) := by
      intro a i
      funext j
      by_cases hj : ∃ k, Fin.castLE h k = j
      · obtain ⟨k, rfl⟩ := hj
        simp only [Pi.add_apply, hinj.extend_apply, latticeStep, Pi.single_apply, hinj.eq_iff]
      · have hji : j ≠ Fin.castLE h i := fun e => hj ⟨i, e.symm⟩
        simp [Function.extend_apply' _ _ _ hj, hji]
    rintro a b ⟨i, rfl | rfl⟩
    · exact ⟨Fin.castLE h i, Or.inl (hadd a i)⟩
    · exact ⟨Fin.castLE h i, Or.inr (hadd b i)⟩

theorem latticeInclusion_injective (h : d ≤ d') : Function.Injective (latticeInclusion h) :=
  fun a b hab => by
    funext i
    have := congrFun hab (Fin.castLE h i)
    simpa only [latticeInclusion, RelHom.coeFn_mk,
      (Fin.castLE_injective h).extend_apply] using this

/-- **Percolation is easier in higher dimension.** -/
theorem theta_latticeGraph_mono (h : d ≤ d') (p : I) :
    theta (latticeGraph d) p 0 ≤ theta (latticeGraph d') p 0 := by
  have := theta_le_of_hom (latticeInclusion h) (latticeInclusion_injective h) p 0
  rwa [theta_latticeGraph_eq p (latticeInclusion h 0) 0] at this

/-- **The critical probability does not increase with the dimension.** -/
theorem criticalProbability_latticeGraph_anti (h : d ≤ d') :
    criticalProbability (latticeGraph d') 0 ≤ criticalProbability (latticeGraph d) 0 := by
  have := criticalProbability_le_of_hom (latticeInclusion h) (latticeInclusion_injective h) 0
  rwa [criticalProbability_latticeGraph_eq (latticeInclusion h 0) 0] at this

end PhysicsMath.StatisticalMechanics.Percolation
