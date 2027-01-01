module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang.PositivePhase

/-!
# The Qi–Wu–Zhang model

The two-band model `d(k) = (sin k₁, sin k₂, m - cos k₁ - cos k₂)` on the square lattice. Its gap
closes exactly for `m ∈ {-2, 0, 2}`, and the Chern number of the lower band, with the convention
`C = (1 / 2πi) ∫∫ tr (P [∂₁P, ∂₂P])`, is

| `m` | `m < -2` | `-2 < m < 0` | `0 < m < 2` | `2 < m` |
|-----|----------|--------------|-------------|---------|
| `C` | `0`      | `-1`         | `1`         | `0`     |

For `|m| > 2` one Bloch state can be chosen smoothly on the whole torus. For `0 < m < 2` two are
needed: one on the square `|k_i| ≤ π/2`, one on its complement. By Stokes' theorem `C` is then the
winding number of `sin k₁ + i sin k₂` around the boundary of the square.

## Physical assumptions
Non-interacting electrons with two orbitals per site of a square lattice. The Hamiltonian is an
input.

## Main results
- `exists_gap_closing_iff`: the gap closes exactly for `m ∈ {-2, 0, 2}`
- `chernNumber_of_two_lt`, `chernNumber_of_lt_neg_two`: `C = 0` for `|m| > 2`
- `chernNumber_of_pos_of_lt_two`: `C = 1` for `0 < m < 2`
- `chernNumber_of_neg_two_lt_of_neg`: `C = -1` for `-2 < m < 0`
- `hallConductivity_of_pos_of_lt_two`: the Hall conductance `σ_yx` is `-e²/h` for `0 < m < 2`

## Files
`QiWuZhang/Basic.lean` (the gap and `|m| > 2`), `QiWuZhang/PositivePhase.lean` (`0 < m < 2`); this
file treats `-2 < m < 0`.

## References
- X.-L. Qi, Y.-S. Wu, S.-C. Zhang, *Topological quantization of the spin Hall effect in
  two-dimensional paramagnetic semiconductors*, Phys. Rev. B **74**, 085308 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang

open Matrix Set Complex
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate Topology

/-! ### The phase `-2 < m < 0` -/

theorem lowerBand_add_pi (m : ℝ) (k : ℝ × ℝ) :
    lowerBand (d m) (k + (π, π)) = 1 - lowerBand (d (-m)) k := by
  have h : d m (k + (π, π)) = -d (-m) k := by
    funext i
    fin_cases i
    · simp [d, Real.sin_add_pi]
    · simp [d, Real.sin_add_pi]
    · simp [d, Real.cos_add_pi]
      ring
  have hn : dNorm (d m) (k + (π, π)) = dNorm (d (-m)) k := by
    simp only [dNorm, h, Pi.neg_apply, neg_sq]
  have hu : unitVector (d m) (k + (π, π)) = -unitVector (d (-m)) k := by
    funext i
    simp only [unitVector, h, hn, Pi.neg_apply, neg_div]
  have hp : ∀ v : Fin 3 → ℝ, sigmaDot (-v) = -sigmaDot v := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaDot_eq_of] <;> ring
  rw [lowerBand, lowerBand, hu, hp]
  module

/-- `C(m) = -C(-m)`. -/
theorem chernNumber_neg {m : ℝ} (hd : IsGappedTwoBand (d (-m))) (hd' : IsGappedTwoBand (d m)) :
    chernNumber (lowerBand (d m)) = -chernNumber (lowerBand (d (-m))) := by
  have hP := hd'.isBand.toIsPeriodicIdempotent
  have hQ := hd.isBand.toIsPeriodicIdempotent
  have hF : ∀ k, projectionCurvature (lowerBand (d m)) (k + (π, π))
      = -projectionCurvature (lowerBand (d (-m))) k := by
    intro k
    have hD : ∀ e, matrixDeriv e (lowerBand (d m)) (k + (π, π))
        = -matrixDeriv e (lowerBand (d (-m))) k := by
      intro e
      ext i j
      have h1 := fderiv_comp_add_right (π, π) (𝕜 := ℝ) (f := fun x => lowerBand (d m) x i j)
        (x := k)
      have h2 : (fun x => lowerBand (d m) (x + (π, π)) i j)
          = fun x => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - lowerBand (d (-m)) x i j :=
        funext fun x => by rw [lowerBand_add_pi, Matrix.sub_apply]
      rw [matrixDeriv_apply, Matrix.neg_apply, matrixDeriv_apply, ← h1, h2, fderiv_const_sub]
      rfl
    have htr : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (A * B - B * A).trace = 0 := fun A B => by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [projectionCurvature, projectionCurvature, hD, hD, lowerBand_add_pi]
    simp only [neg_mul_neg]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr, zero_sub]
  have key : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (d m)) (x, y))
      = -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (d (-m))) (x, y) := by
    rw [← hP.integral_curvature_period π π]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun x => ∫ y in π..π + 2 * π, projectionCurvature (lowerBand (d m)) (x, y)) π
    rw [zero_add, add_comm (2 * π)] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun y => projectionCurvature (lowerBand (d m)) (x + π, y)) π
    rw [zero_add, add_comm (2 * π)] at h2
    rw [← h2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact hF (x, y)
  rw [chernNumber, chernNumber, chernIntegral, chernIntegral, key, mul_neg]

/-- **`C = -1` for `-2 < m < 0`.** -/
theorem chernNumber_of_neg_two_lt_of_neg {m : ℝ} (h2 : -2 < m) (h0 : m < 0) :
    chernNumber (lowerBand (d m)) = -1 := by
  rw [chernNumber_neg (isGapped (by linarith) (by linarith) (by linarith))
    (isGapped (by linarith) h0.ne (by linarith)),
    chernNumber_of_pos_of_lt_two (neg_pos.2 h0) (by linarith)]

/-- **The Hall conductance** `σ_yx` **of the Qi–Wu–Zhang model** is `-e²/h` for `0 < m < 2`. -/
theorem hallConductivity_of_pos_of_lt_two {m : ℝ} (h0 : 0 < m) (h2 : m < 2) (e ħ : ℝ) :
    let hd := isGapped (m := m) (by linarith) h0.ne' h2.ne
    let hH := hd.isGappedHamiltonian
    hallConductivity e ħ (twoBandHamiltonian (d m)) hH.eigenvectors hH.energies hH.filled
      = -(e ^ 2 / (2 * π * ħ) : ℝ) := by
  intro hd hH
  rw [hH.hallConductivity_eq, hd.filledBand_eq_lowerBand, chernNumber_of_pos_of_lt_two h0 h2,
    mul_one]

end PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang
