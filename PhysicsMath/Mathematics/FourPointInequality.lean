module

public import PhysicsMath.Mathematics.CurrentInequalities

/-!
# The four-point function of a ferromagnet without field

For a finite ferromagnet without magnetic field

`⟨σ_x σ_y σ_z σ_w⟩ ≤ ⟨σ_x σ_y⟩⟨σ_z σ_w⟩ + ⟨σ_x σ_z⟩⟨σ_y σ_w⟩ + ⟨σ_x σ_w⟩⟨σ_y σ_z⟩`,

the fourth cumulant being not positive. With random currents, each product on the right is, by the
switching lemma, the weight of the pairs of currents with the sources `x, y, z, w` in which one of
`x, y, z` is connected to `w`; and one of them always is, because every cluster contains an even
number of sources. The points need not be different. No physical assumption is used.

## Main results
- `currentCorr_four_le`: the inequality

## References
- J. L. Lebowitz, *GHS and other inequalities*, Commun. Math. Phys. **35**, 87 (1974)
- M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Commun. Math. Phys. **86**, 1
  (1982)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset
open scoped NNReal ENNReal symmDiff

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V}

omit [DecidableEq E] in
/-- One of three vertices is connected to the fourth, `w`, in every current whose sources are
`{x} ∆ {y} ∆ {z} ∆ {w}`. -/
theorem connected_of_sources_four {n : E → ℕ} {x y z w : V}
    (hn : sources ends n = ({x} ∆ {y}) ∆ ({z} ∆ {w})) :
    Connected ends univ n x w ∨ Connected ends univ n y w ∨ Connected ends univ n z w := by
  classical
  by_contra h
  simp only [not_or] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hmem : ∀ v, ¬Connected ends univ n v w → v ∉ univ.filter (Connected ends univ n w) :=
    fun v hv hmem => hv (mem_filter.mp hmem).2.symm
  have hw : w ∈ univ.filter (Connected ends univ n w) :=
    mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hne : ∀ v, ¬Connected ends univ n v w → w ≠ v := fun v hv h => hv (h ▸ .refl)
  have hsingle : sources ends n ∩ univ.filter (Connected ends univ n w) = {w} := by
    ext v
    rw [hn, mem_inter, mem_singleton]
    constructor
    · rintro ⟨hv, hC⟩
      have h1 : v ≠ x := fun h => hmem x hx (h ▸ hC)
      have h2 : v ≠ y := fun h => hmem y hy (h ▸ hC)
      have h3 : v ≠ z := fun h => hmem z hz (h ▸ hC)
      simpa [mem_symmDiff, h1, h2, h3] using hv
    · rintro rfl
      exact ⟨by simp [mem_symmDiff, hne x hx, hne y hy, hne z hz], hw⟩
  have heven := even_card_sources_cluster (ends := ends) n w
  rw [hsingle, card_singleton] at heven
  exact Nat.not_even_one heven

omit [DecidableEq E] in
/-- A product of two correlations as a sum over currents with the four sources: the sum is
restricted to the currents that connect the two points of the second pair. -/
private theorem ofReal_mul_corr_eq (J : E → ℝ≥0) (A : Finset V) (a b : V)
    [DecidablePred fun N => Connected ends univ N a b] :
    ENNReal.ofReal (currentCorr ends J A * currentCorr ends J ({a} ∆ {b}))
        * (currentSum ends J ∅ * currentSum ends J ∅)
      = pairSum ends J J (A ∆ ({a} ∆ {b})) ∅
          (fun N => if Connected ends univ N a b then 1 else 0) := by
  rw [← pairSum_one_eq, switching_pair]

omit [DecidableEq E] in
/-- **The fourth cumulant of a ferromagnet without field is not positive**:
`⟨x y z w⟩ ≤ ⟨x y⟩⟨z w⟩ + ⟨x z⟩⟨y w⟩ + ⟨x w⟩⟨y z⟩`. Here `⟨x y⟩` stands for
`⟨σ_{{x} ∆ {y}}⟩`. -/
theorem currentCorr_four_le (J : E → ℝ≥0) (x y z w : V) :
    currentCorr ends J (({x} ∆ {y}) ∆ ({z} ∆ {w}))
      ≤ currentCorr ends J ({x} ∆ {y}) * currentCorr ends J ({z} ∆ {w})
        + currentCorr ends J ({x} ∆ {z}) * currentCorr ends J ({y} ∆ {w})
        + currentCorr ends J ({x} ∆ {w}) * currentCorr ends J ({y} ∆ {z}) := by
  classical
  classical
  set A : Finset V := ({x} ∆ {y}) ∆ ({z} ∆ {w}) with hA
  set Z := currentSum ends J ∅ * currentSum ends J ∅ with hZ
  have hZ0 : Z ≠ 0 := mul_ne_zero (currentSum_empty_ne_zero _ _) (currentSum_empty_ne_zero _ _)
  have hZt : Z ≠ ⊤ := ENNReal.mul_ne_top (currentSum_ne_top _ _ _) (currentSum_ne_top _ _ _)
  have h2 : ({x} ∆ {z}) ∆ ({y} ∆ {w}) = A := by rw [hA, symmDiff_symmDiff_symmDiff_comm]
  have h3 : ({y} ∆ {z}) ∆ ({x} ∆ {w}) = A := by
    rw [hA, symmDiff_symmDiff_symmDiff_comm, symmDiff_comm ({y} : Finset V)]
  have hpos : ∀ a b c d : V,
      0 ≤ currentCorr ends J ({a} ∆ {b}) * currentCorr ends J ({c} ∆ {d}) := fun _ _ _ _ =>
    mul_nonneg (currentCorr_nonneg _ _ _) (currentCorr_nonneg _ _ _)
  have key : ENNReal.ofReal (currentCorr ends J A) * Z
      ≤ (ENNReal.ofReal (currentCorr ends J ({x} ∆ {y}) * currentCorr ends J ({z} ∆ {w}))
        + ENNReal.ofReal (currentCorr ends J ({x} ∆ {z}) * currentCorr ends J ({y} ∆ {w}))
        + ENNReal.ofReal (currentCorr ends J ({y} ∆ {z}) * currentCorr ends J ({x} ∆ {w}))) * Z
        := by
    have h0 : currentCorr ends J (∅ : Finset V) = 1 := by
      have h := currentSum_eq_currentCorr ends J ∅
      have h1 : ENNReal.ofReal (currentCorr ends J ∅) = 1 :=
        (ENNReal.mul_left_inj (currentSum_empty_ne_zero _ _) (currentSum_ne_top _ _ _)).mp
          (by rw [one_mul]; exact h.symm)
      rwa [ENNReal.ofReal_eq_one] at h1
    have hlhs : ENNReal.ofReal (currentCorr ends J A) * Z
        = pairSum ends J J A ∅ (fun _ => 1) := by
      rw [pairSum_one_eq, h0, mul_one]
    rw [add_mul, add_mul, hZ, ofReal_mul_corr_eq, ofReal_mul_corr_eq, ofReal_mul_corr_eq,
      ← hA, h2, h3, ← hZ, hlhs, ← pairSum_add, ← pairSum_add]
    refine pairSum_mono ends J J A ∅ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    rcases connected_of_sources_four hN with h | h | h
    · exact le_add_left (by rw [ite_eq_left h])
    · exact le_add_right (le_add_left (by rw [ite_eq_left h]))
    · exact le_add_right (le_add_right (by rw [ite_eq_left h]))
  rw [ENNReal.mul_le_mul_iff_left hZ0 hZt, ← ENNReal.ofReal_add (hpos _ _ _ _) (hpos _ _ _ _),
    ← ENNReal.ofReal_add (add_nonneg (hpos _ _ _ _) (hpos _ _ _ _)) (hpos _ _ _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (hpos _ _ _ _) (hpos _ _ _ _))
      (hpos _ _ _ _))] at key
  rwa [mul_comm (currentCorr ends J ({x} ∆ {w}))]

end PhysicsMath.Mathematics
