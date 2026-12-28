module

public import PhysicsMath.Mathematics.ConcaveLines
public import PhysicsMath.Thermodynamics.Equilibrium.Postulates

/-!
# Concavity of the entropy

## Main results
- `isSuperadditive_iff_concaveOn`: for an extensive entropy, the second law for equilibrium states
  is the same as concavity

The tangent plane and second derivative inequalities for concave functions are in
`Mathematics/ConcaveLines.lean`.

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., §4-1 (superadditivity), §8-1
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Equilibrium

open Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {S : E → ℝ}

/-- A state cone is convex. -/
theorem IsStateCone.convex (hD : IsStateCone D) : Convex ℝ D :=
  convex_iff_forall_pos.mpr fun X hX Y hY a b ha hb _ =>
    hD.add_mem _ (hD.smul_mem a ha X hX) _ (hD.smul_mem b hb Y hY)

/-- **Second law ↔ concavity**: an extensive entropy is superadditive if and only if it is
concave. -/
theorem isSuperadditive_iff_concaveOn (hD : IsStateCone D) (hS : IsExtensive D S) :
    IsSuperadditive D S ↔ ConcaveOn ℝ D S := by
  constructor
  · intro h
    refine concaveOn_iff_forall_pos.mpr ⟨hD.convex, fun X hX Y hY a b ha hb _ => ?_⟩
    have := h _ (hD.smul_mem a ha X hX) _ (hD.smul_mem b hb Y hY)
    rwa [hS a ha X hX, hS b hb Y hY] at this
  · intro h X hX Y hY
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have hmid := h.2 hX hY h2.le h2.le (by norm_num)
    rw [← smul_add (1 / 2 : ℝ) X Y, hS _ h2 _ (hD.add_mem X hX Y hY)] at hmid
    simp only [smul_eq_mul] at hmid
    linarith

end PhysicsMath.Thermodynamics.Equilibrium
