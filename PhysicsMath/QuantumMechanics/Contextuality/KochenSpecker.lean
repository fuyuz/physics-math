module

public import PhysicsMath.QuantumMechanics.Foundations.BasisMeasurement

/-!
# The theorem of Kochen and Specker with 18 vectors

Nine orthogonal bases of `ℝ⁴`, built from 18 vectors, each of which belongs to two of the bases.
No assignment of the values `0` or `1` to the vectors gives exactly one `1` in every basis: the
nine sums would add up to nine, but every vector is counted twice. Hence the outcomes of the nine
projective measurements of a four-level system cannot be fixed beforehand by a value that belongs
to the projection alone, whatever measurement it is part of.

A proof for two qubits with nine observables instead of projections onto vectors is in
`QuantumMechanics/Nonlocality/PeresMermin.lean`.

## Physical assumptions
The measurements are projective measurements in the sense of `Foundations`. The **hypothesis that
is refuted** is that there are values that do not depend on the context: a number for each
projection such that in each measurement exactly one outcome has the value one. It is not a
postulate of the library.

## Main definitions
- `ksVector`, `ksBasis`: the 18 vectors and the nine bases
- `ksOrthonormalBasis`, `ksMeasurement`

## Main results
- `ksVector_orthogonal`, `card_ksBasis_eq`: orthogonal bases, every vector in two of them
- `not_exists_coloring`: **no assignment with one `1` in each basis**
- `not_exists_noncontextual_value`: **no noncontextual values for the projections**

## Not covered
Sets of vectors in three dimensions.

## References
- S. Kochen, E. P. Specker, *The Problem of Hidden Variables in Quantum Mechanics*, Indiana Univ.
  Math. J. 17, 59 (1967), doi 10.1512/iumj.1968.17.17004
- A. Cabello, J. M. Estebaranz, G. García-Alcaine, *Bell-Kochen-Specker theorem: A proof with 18
  vectors*, Phys. Lett. A 212, 183 (1996), doi 10.1016/0375-9601(96)00134-X
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Contextuality

open Foundations

/-- The 18 vectors of Cabello, Estebaranz and García-Alcaine, with integer components. -/
def ksVector : Fin 18 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0],
    ![1, 0, -1, 0], ![1, -1, 1, -1], ![1, -1, -1, 1], ![0, 0, 1, 1], ![1, 1, 1, 1],
    ![0, 1, 0, -1], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 1, -1, 1],
    ![1, 1, 1, -1], ![-1, 1, 1, 1]]

/-- The nine bases: `ksBasis b i` is the number of the `i`-th vector of the basis `b`. -/
def ksBasis : Fin 9 → Fin 4 → Fin 18 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![7, 8, 2, 9], ![7, 10, 6, 11], ![1, 4, 12, 13],
    ![8, 10, 13, 14], ![15, 16, 3, 9], ![15, 17, 5, 11], ![16, 17, 12, 14]]

/-- The vectors of each basis are orthogonal. -/
theorem ksVector_orthogonal :
    ∀ b i j, i ≠ j → ∑ l, ksVector (ksBasis b i) l * ksVector (ksBasis b j) l = 0 := by
  decide

/-- Every vector belongs to exactly two of the bases. -/
theorem card_ksBasis_eq :
    ∀ k, (Finset.univ.filter fun bi : Fin 9 × Fin 4 => ksBasis bi.1 bi.2 = k).card = 2 := by
  decide

/-- **The theorem of Kochen and Specker**: there are no numbers `0`, `1`, ... for the 18 vectors
that add up to one in each of the nine bases. The reason is parity. -/
theorem not_exists_coloring : ¬∃ f : Fin 18 → ℕ, ∀ b, ∑ i, f (ksBasis b i) = 1 := by
  rintro ⟨f, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp [ksBasis, Fin.sum_univ_four] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

/-- The vector number `k` of `ℂ⁴`, normalized. -/
noncomputable def ksUnit (k : Fin 18) : EuclideanSpace ℂ (Fin 4) :=
  ((Real.sqrt (∑ l, (ksVector k l : ℝ) ^ 2) : ℂ))⁻¹
    • WithLp.toLp 2 fun l => (ksVector k l : ℂ)

private theorem sum_sq_pos (k : Fin 18) : (0 : ℝ) < ∑ l, (ksVector k l : ℝ) ^ 2 := by
  have h : ∀ k, 0 < ∑ l, ksVector k l ^ 2 := by decide
  exact_mod_cast h k

private theorem inner_ksUnit (j k : Fin 18) :
    ⟪ksUnit j, ksUnit k⟫_ℂ
      = ((Real.sqrt (∑ l, (ksVector j l : ℝ) ^ 2) : ℂ))⁻¹
        * ((Real.sqrt (∑ l, (ksVector k l : ℝ) ^ 2) : ℂ))⁻¹
        * ((∑ l, ksVector j l * ksVector k l : ℤ) : ℂ) := by
  rw [ksUnit, ksUnit, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, PiLp.inner_apply]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply, map_intCast, mul_comm]

/-- The normalized vectors of each basis are orthonormal. -/
theorem orthonormal_ksUnit (b : Fin 9) : Orthonormal ℂ fun i => ksUnit (ksBasis b i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_ksUnit]
  split_ifs with h
  · subst h
    set k := ksBasis b i
    have hs := Real.sq_sqrt (sum_sq_pos k).le
    have hne : (Real.sqrt (∑ l, (ksVector k l : ℝ) ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (sum_sq_pos k))
    have e : ((∑ l, ksVector k l * ksVector k l : ℤ) : ℂ)
        = (Real.sqrt (∑ l, (ksVector k l : ℝ) ^ 2) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hs]
      push_cast
      simp only [sq]
    rw [e]
    field_simp
  · rw [ksVector_orthogonal b i j h, Int.cast_zero, mul_zero]

/-- The basis number `b` as an orthonormal basis of `ℂ⁴`. -/
noncomputable def ksOrthonormalBasis (b : Fin 9) :
    OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)) :=
  OrthonormalBasis.mk (orthonormal_ksUnit b)
    ((orthonormal_ksUnit b).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- The projective measurement in the basis number `b`. -/
noncomputable def ksMeasurement (b : Fin 9) :
    ProjectiveMeasurement (EuclideanSpace ℂ (Fin 4)) (Fin 4) :=
  ProjectiveMeasurement.ofBasis (ksOrthonormalBasis b)

/-- The projection of an outcome depends only on the vector, not on the basis. -/
theorem ksMeasurement_proj (b : Fin 9) (i : Fin 4) :
    (ksMeasurement b).proj i = rankOne ℂ (ksUnit (ksBasis b i)) (ksUnit (ksBasis b i)) := by
  have h : ksOrthonormalBasis b i = ksUnit (ksBasis b i) := by
    rw [ksOrthonormalBasis, OrthonormalBasis.coe_mk]
  rw [← h]
  rfl

/-- **No noncontextual values**: there is no function on the projections with natural numbers as
values that adds up to one over the outcomes of each of the nine measurements. In particular there
are no values `0` or `1`, fixed before the measurement and independent of the other projections
that are measured together with the given one. -/
theorem not_exists_noncontextual_value :
    ¬∃ v : (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) → ℕ,
      ∀ b, ∑ i, v ((ksMeasurement b).proj i) = 1 := by
  rintro ⟨v, hv⟩
  refine not_exists_coloring ⟨fun k => v (rankOne ℂ (ksUnit k) (ksUnit k)), fun b => ?_⟩
  simpa only [ksMeasurement_proj] using hv b

end PhysicsMath.QuantumMechanics.Contextuality
