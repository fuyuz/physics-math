module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# An exciton coupled to the light mode of a cavity (polaritons)

Two oscillators, the exciton with energy `E_x` and the cavity mode with energy `E_c`, coupled with
strength `g`: the amplitudes obey `iħ dψ/dt = M ψ` with `M = !![E_x, g; g, E_c]`. With losses the
diagonal entries are `E_x - iγ_x/2` and `E_c - iγ_c/2`, so that `γ/ħ` is the decay rate of the
intensity of the uncoupled oscillator (`γ` is its full linewidth).

## Physical assumptions
- One mode of light and one exciton, coupled in the rotating wave approximation; `E_x`, `E_c`, `g`,
  `γ_x` and `γ_c` are inputs.

## Main results
- `det_polaritonMatrix_sub`: the energies `(E_x + E_c)/2 ± √(g² + (E_x - E_c)²/4)`
- `two_mul_abs_le_polaritonSplitting`: they are never closer than `2|g|`
- `exciton_share_upper`, `exciton_share_lower`: the shares of matter and light
- `det_lossyMatrix_sub_of_le`, `det_lossyMatrix_sub_of_ge`: with losses there is a splitting at
  resonance only for `2|g| > |γ_x - γ_c|/2`

## References
- C. Weisbuch, M. Nishioka, A. Ishikawa, Y. Arakawa, *Observation of the coupled exciton-photon mode
  splitting in a semiconductor quantum microcavity*, Phys. Rev. Lett. **69**, 3314 (1992), doi
  10.1103/PhysRevLett.69.3314
-/

@[expose] public section

open Complex

namespace PhysicsMath.CondensedMatter.Excitons

variable (Ex Ec g : ℝ)

/-- The matrix of the exciton (index `0`) and the cavity mode (index `1`). -/
def polaritonMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![Ex, g; g, Ec]

/-- Half the splitting, `√(g² + (E_x - E_c)²/4)`. -/
noncomputable def polaritonHalfSplitting : ℝ := √(g ^ 2 + (Ex - Ec) ^ 2 / 4)

/-- The upper polariton energy. -/
noncomputable def upperPolariton : ℝ := (Ex + Ec) / 2 + polaritonHalfSplitting Ex Ec g

/-- The lower polariton energy. -/
noncomputable def lowerPolariton : ℝ := (Ex + Ec) / 2 - polaritonHalfSplitting Ex Ec g

private theorem sq_halfSplitting :
    polaritonHalfSplitting Ex Ec g ^ 2 = g ^ 2 + (Ex - Ec) ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

/-- **The polariton energies** are the roots of the characteristic polynomial. -/
theorem det_polaritonMatrix_sub (E : ℝ) :
    (polaritonMatrix Ex Ec g - E • 1).det
      = (E - lowerPolariton Ex Ec g) * (E - upperPolariton Ex Ec g) := by
  simp [Matrix.det_fin_two, polaritonMatrix, lowerPolariton, upperPolariton]
  linear_combination sq_halfSplitting Ex Ec g

/-- **The two energies are never closer than `2|g|`.** -/
theorem two_mul_abs_le_polaritonSplitting :
    2 * |g| ≤ upperPolariton Ex Ec g - lowerPolariton Ex Ec g := by
  have h : |g| ≤ polaritonHalfSplitting Ex Ec g := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold upperPolariton lowerPolariton
  linarith

variable {Ex Ec g}

private theorem share {s d : ℝ} (hg : g ≠ 0) (hs : s ^ 2 = g ^ 2 + d ^ 2 / 4) {x c : ℝ}
    (h : (d / 2 - s) * x + g * c = 0) : x ^ 2 * (2 * s) = (s + d / 2) * (x ^ 2 + c ^ 2) := by
  have hc : g ^ 2 * c ^ 2 = (s - d / 2) ^ 2 * x ^ 2 := by
    linear_combination (g * c - (d / 2 - s) * x) * h
  refine mul_left_cancel₀ (pow_ne_zero 2 hg) ?_
  linear_combination (-(s + d / 2)) * hc - (s - d / 2) * x ^ 2 * hs

/-- **The share of the exciton in the upper polariton** is `(1 + (E_x - E_c)/2Ω)/2`, with `Ω` the
half splitting. The share of light is the rest. -/
theorem exciton_share_upper (hg : g ≠ 0) {v : Fin 2 → ℝ}
    (hv : (polaritonMatrix Ex Ec g).mulVec v = upperPolariton Ex Ec g • v) (h0 : v ≠ 0) :
    v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2)
      = (1 + (Ex - Ec) / (2 * polaritonHalfSplitting Ex Ec g)) / 2 := by
  have e := congrFun hv 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, polaritonMatrix] at e
  have hs : 0 < polaritonHalfSplitting Ex Ec g :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  have h := share hg (sq_halfSplitting Ex Ec g) (x := v 0) (c := v 1) (by
    unfold upperPolariton at e
    linear_combination e)
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun hz => h0 (funext fun i => ?_)
    have a : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have b : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    fin_cases i
    exacts [a, b]
  rw [div_eq_iff hn.ne']
  field_simp
  linear_combination 2 * h

/-- **The share of the exciton in the lower polariton** is `(1 - (E_x - E_c)/2Ω)/2`. -/
theorem exciton_share_lower (hg : g ≠ 0) {v : Fin 2 → ℝ}
    (hv : (polaritonMatrix Ex Ec g).mulVec v = lowerPolariton Ex Ec g • v) (h0 : v ≠ 0) :
    v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2)
      = (1 - (Ex - Ec) / (2 * polaritonHalfSplitting Ex Ec g)) / 2 := by
  have e := congrFun hv 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, polaritonMatrix] at e
  have hs : 0 < polaritonHalfSplitting Ex Ec g :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  have h := share (s := -polaritonHalfSplitting Ex Ec g) (d := Ex - Ec) hg
    (by rw [neg_sq]; exact sq_halfSplitting Ex Ec g) (x := v 0) (c := v 1) (by
      unfold lowerPolariton at e
      linear_combination e)
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun hz => h0 (funext fun i => ?_)
    have a : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have b : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    fin_cases i
    exacts [a, b]
  rw [div_eq_iff hn.ne']
  field_simp
  linear_combination (-2) * h

/-! ### With losses, at resonance -/

/-- The matrix with losses at resonance, `E_x = E_c = E`. -/
noncomputable def lossyMatrix (E g γx γc : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![E - I * (γx / 2), g; g, E - I * (γc / 2)]

/-- **Strong coupling**, `|γ_x - γ_c| ≤ 4|g|`: the complex energies have the real parts
`E ± √(g² - (γ_x - γ_c)²/16)`, different for a strict inequality, and the same width. -/
theorem det_lossyMatrix_sub_of_le {E g γx γc : ℝ} (h : |γx - γc| ≤ 4 * |g|) (z : ℂ) :
    (lossyMatrix E g γx γc - z • 1).det
      = (z - ((E + √(g ^ 2 - (γx - γc) ^ 2 / 16) : ℝ) - I * ((γx + γc) / 4)))
        * (z - ((E - √(g ^ 2 - (γx - γc) ^ 2 / 16) : ℝ) - I * ((γx + γc) / 4))) := by
  have h0 : 0 ≤ g ^ 2 - (γx - γc) ^ 2 / 16 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    linarith
  have hs : ((√(g ^ 2 - (γx - γc) ^ 2 / 16) : ℝ) : ℂ) ^ 2
      = (g : ℂ) ^ 2 - ((γx : ℂ) - γc) ^ 2 / 16 := by
    rw [← ofReal_pow, Real.sq_sqrt h0]
    push_cast
    ring
  simp [Matrix.det_fin_two, lossyMatrix]
  linear_combination hs - (((γx : ℂ) - γc) ^ 2 / 16) * I_sq

/-- **Weak coupling**, `4|g| ≤ |γ_x - γ_c|`: both complex energies have the real part `E`; only
their widths differ. -/
theorem det_lossyMatrix_sub_of_ge {E g γx γc : ℝ} (h : 4 * |g| ≤ |γx - γc|) (z : ℂ) :
    (lossyMatrix E g γx γc - z • 1).det
      = (z - (E - I * ((γx + γc) / 4 + √((γx - γc) ^ 2 / 16 - g ^ 2))))
        * (z - (E - I * ((γx + γc) / 4 - √((γx - γc) ^ 2 / 16 - g ^ 2)))) := by
  have h0 : 0 ≤ (γx - γc) ^ 2 / 16 - g ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    linarith
  have hs : ((√((γx - γc) ^ 2 / 16 - g ^ 2) : ℝ) : ℂ) ^ 2
      = ((γx : ℂ) - γc) ^ 2 / 16 - (g : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt h0]
    push_cast
    ring
  simp [Matrix.det_fin_two, lossyMatrix]
  linear_combination (I ^ 2) * hs - (g : ℂ) ^ 2 * I_sq

end PhysicsMath.CondensedMatter.Excitons
