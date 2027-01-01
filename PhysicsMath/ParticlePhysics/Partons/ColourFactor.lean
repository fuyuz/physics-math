module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.ParticlePhysics.Partons.Splitting

/-!
# The colour factor `4/3`

A quark of colour `i` that radiates a gluon `a` goes over into the colour `j` with the factor
`T^a_{ji}`, `T^a = λ^a/2` with the eight matrices of Gell-Mann. The sum over the gluons and the
colour of the final quark, averaged over the initial one, gives `∑_a T^a T^a = C_F = 4/3`, the
factor of the rate of the branching in `Splitting.lean`.

## Physical assumptions
Three colours; the coupling of the gluons to the quarks by the generators of `SU(3)`.

## Main definitions
- `gellMann`, `colourGenerator`

## Main results
- `colourGenerator_isHermitian`, `trace_colourGenerator_mul`: Hermitian matrices, orthogonal with
  `tr (T^a T^b) = δ_ab/2`
- `sum_colourGenerator_mul_self`: **`∑ T^a T^a = 4/3`**
- `colourSum_eq_colourFactor`

## References
- M. Gell-Mann, *Symmetries of baryons and mesons*, Phys. Rev. 125, 1067 (1962)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open Matrix Complex

/-- The eight matrices of Gell-Mann. -/
noncomputable def gellMann : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, -I, 0; I, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, -I; 0, 0, 0; I, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 0; 0, 0, -I; 0, I, 0],
    ((√3 : ℝ) : ℂ)⁻¹ • !![1, 0, 0; 0, 1, 0; 0, 0, -2]]

/-- The generators `T^a = λ^a/2` of `SU(3)`. -/
noncomputable def colourGenerator (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ)⁻¹ • gellMann a

private theorem inv_sqrt_three_sq : (((√3 : ℝ) : ℂ)⁻¹) ^ 2 = 3⁻¹ := by
  rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem colourGenerator_isHermitian (a : Fin 8) : (colourGenerator a).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [colourGenerator, gellMann, conj_ofReal]

/-- **`∑ T^a T^a = 4/3`.** -/
theorem sum_colourGenerator_mul_self :
    ∑ a, colourGenerator a * colourGenerator a = (4 / 3 : ℂ) • 1 := by
  have h := inv_sqrt_three_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colourGenerator, gellMann, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_eight,
      Fin.sum_univ_three] <;> ring_nf <;> simp [h] <;> norm_num

/-- `tr (T^a T^b) = δ_ab/2`. -/
theorem trace_colourGenerator_mul (a b : Fin 8) :
    (colourGenerator a * colourGenerator b).trace = if a = b then 2⁻¹ else 0 := by
  have h := inv_sqrt_three_sq
  fin_cases a <;> fin_cases b <;>
    simp [colourGenerator, gellMann, trace_fin_three] <;>
    ring_nf <;> simp [h] <;> norm_num

/-- **The colour sum of the branching**: `(1/3) ∑_{a, i, j} |T^a_{ji}|² = C_F`. -/
theorem colourSum_eq_colourFactor :
    3⁻¹ * ∑ a, ∑ i, ∑ j, normSq (colourGenerator a j i) = colourFactor := by
  have e : ∀ a, ∑ i, ∑ j, ((normSq (colourGenerator a j i) : ℝ) : ℂ)
      = (colourGenerator a * colourGenerator a).trace := by
    intro a
    simp only [trace, diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_conj, starRingEnd_apply, (colourGenerator_isHermitian a).apply i j]
  apply ofReal_injective
  simp only [ofReal_mul, ofReal_sum, e, ← trace_sum, sum_colourGenerator_mul_self, trace_smul,
    trace_one, colourFactor]
  norm_num

end PhysicsMath.ParticlePhysics.Partons
