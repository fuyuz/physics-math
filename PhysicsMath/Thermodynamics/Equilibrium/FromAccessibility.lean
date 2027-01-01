module

public import Mathlib.Topology.Algebra.Order.Field
public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Concavity
public import PhysicsMath.Thermodynamics.Equilibrium.Postulates

/-!
# The postulates of equilibrium thermodynamics from adiabatic accessibility

The theory of adiabatic accessibility gives an entropy `s x` per unit of matter, a concave function
of the extensive quantities `x` per unit, such as energy and volume. A system of `n` units with the
total quantities `X` has the entropy `S (X, n) = n s (X / n)`. This entropy is extensive and does
not decrease when two systems are joined, so these two postulates of equilibrium thermodynamics
follow from the axioms on adiabatic accessibility.

## Physical assumptions
- Those of `AdiabaticAccessibility/Postulates.lean`, including convex combination (A7).
- The states of one unit of matter form an open convex set.

## Main definitions
- `totalStates K`, `totalEntropy s`: a system of any size, from the states and entropy of one unit

## Main results
- `isStateCone_totalStates`, `isExtensive_totalEntropy`, `isSuperadditive_totalEntropy`
- `exists_extensive_superadditive_entropy`: the postulates from adiabatic accessibility

## Not covered
- That the temperature is positive, and that the entropy is differentiable.

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Phys.
  Rep. 310 (1999) 1, §2
-/

@[expose] public section

open scoped NNReal

namespace PhysicsMath.Thermodynamics.Equilibrium

open AdiabaticAccessibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {s : E → ℝ}

/-- The states `(X, n)` of `n > 0` units of matter with the total quantities `X`, if `K` is the set
of possible quantities `X / n` per unit. -/
def totalStates (K : Set E) : Set (E × ℝ) := {Z | 0 < Z.2 ∧ Z.2⁻¹ • Z.1 ∈ K}

/-- The entropy `n s (X / n)` of `n` units of matter with the total quantities `X`, if `s` is the
entropy per unit. -/
noncomputable def totalEntropy (s : E → ℝ) (Z : E × ℝ) : ℝ := Z.2 * s (Z.2⁻¹ • Z.1)

/-- The quantities per unit of a joined system are the average over its parts. -/
theorem inv_smul_add_eq {X Y : E} {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (m + n)⁻¹ • (X + Y) = (m / (m + n)) • m⁻¹ • X + (n / (m + n)) • n⁻¹ • Y := by
  rw [smul_smul, smul_smul, smul_add]
  congr 2 <;> field_simp

/-- The possible states of any size form a state cone. -/
theorem isStateCone_totalStates (hK : IsOpen K) (hc : Convex ℝ K) :
    IsStateCone (totalStates K) where
  isOpen := by
    have hcont : ContinuousOn (fun Z : E × ℝ => Z.2⁻¹ • Z.1) {Z | 0 < Z.2} :=
      (continuousOn_snd.inv₀ fun _ hZ => (ne_of_gt hZ)).smul continuousOn_fst
    exact hcont.isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd) hK
  add_mem := by
    rintro ⟨X, m⟩ ⟨hm, hX⟩ ⟨Y, n⟩ ⟨hn, hY⟩
    have hmn : 0 < m + n := add_pos hm hn
    refine ⟨hmn, ?_⟩
    change (m + n)⁻¹ • (X + Y) ∈ K
    rw [inv_smul_add_eq hm hn]
    exact hc hX hY (div_pos hm hmn).le (div_pos hn hmn).le (by rw [← add_div, div_self hmn.ne'])
  smul_mem := by
    rintro t ht ⟨X, n⟩ ⟨hn, hX⟩
    refine ⟨mul_pos ht hn, ?_⟩
    change (t * n)⁻¹ • t • X ∈ K
    rwa [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- **Extensivity**: `n s (X / n)` scales with the system. -/
theorem isExtensive_totalEntropy (K : Set E) (s : E → ℝ) :
    IsExtensive (totalStates K) (totalEntropy s) := by
  rintro t ht ⟨X, n⟩ -
  change t * n * s ((t * n)⁻¹ • t • X) = t * (n * s (n⁻¹ • X))
  rw [smul_smul, mul_inv_rev, mul_assoc n⁻¹, inv_mul_cancel₀ ht.ne', mul_one, mul_assoc]

/-- **Second law for equilibrium states**: a concave entropy per unit makes the entropy of a joined
system at least the sum over its parts. -/
theorem isSuperadditive_totalEntropy (hs : ConcaveOn ℝ K s) :
    IsSuperadditive (totalStates K) (totalEntropy s) := by
  rintro ⟨X, m⟩ ⟨hm, hX⟩ ⟨Y, n⟩ ⟨hn, hY⟩
  have hmn : 0 < m + n := add_pos hm hn
  have h := hs.2 hX hY (div_pos hm hmn).le (div_pos hn hmn).le
    (by rw [← add_div, div_self hmn.ne'])
  change m * s (m⁻¹ • X) + n * s (n⁻¹ • Y) ≤ (m + n) * s ((m + n)⁻¹ • (X + Y))
  rw [inv_smul_add_eq hm hn]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hmn.le)
  simp only [smul_eq_mul]
  field_simp

/-- **The postulates of equilibrium thermodynamics follow from adiabatic accessibility**: there is
an entropy `s` per unit that decides which states are accessible, and the entropy `n s (X / n)` of a
system of any size is extensive and does not decrease when two systems are joined. -/
theorem exists_extensive_superadditive_entropy (hK : IsOpen K) (hc : Convex ℝ K)
    {R : (K →₀ ℝ≥0) → (K →₀ ℝ≥0) → Prop} (h : IsAdiabatic (fun _ : K => ()) R)
    (hcomp : HasComparison (fun _ : K => ()) R) (hmix : AllowsMixing R) :
    ∃ s : E → ℝ, IsEntropy (fun _ : K => ()) R (fun x => s x) ∧
      IsStateCone (totalStates K) ∧ IsExtensive (totalStates K) (totalEntropy s) ∧
      IsSuperadditive (totalStates K) (totalEntropy s) := by
  obtain ⟨s, hs, hR⟩ := exists_concaveOn_entropy hc h hcomp hmix
  exact ⟨s, hR, isStateCone_totalStates hK hc, isExtensive_totalEntropy K s,
    isSuperadditive_totalEntropy hs⟩

end PhysicsMath.Thermodynamics.Equilibrium
