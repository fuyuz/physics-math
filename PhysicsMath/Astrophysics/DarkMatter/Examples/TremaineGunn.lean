module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Astrophysics.DarkMatter.PhaseSpace

/-!
# The mass bound of Tremaine and Gunn for a dwarf galaxy

## Inputs
Round values for a dwarf galaxy: the central density `0.1` solar masses per cubic parsec, that is
`0.1 · 1.989 · 10³⁰ kg / (3.086 · 10¹⁶ m)³`, the velocity dispersion `σ = 10 km/s`, two spin
states, `ħ = 1.0546 · 10⁻³⁴ J s`, `c² = 8.98755 · 10¹⁶ m²/s²` and `1 eV = 1.602 · 10⁻¹⁹ J`.

## Main results
- `tremaine_gunn_dwarf`: a fermion has `m c² > 270 eV`
-/

@[expose] public section

open Real

namespace PhysicsMath.Astrophysics.DarkMatter

/-- **Fermions that make up the core of such a dwarf galaxy are heavier than `270 eV`.** -/
theorem tremaine_gunn_dwarf {m : ℝ} (hm : 0 < m)
    (h : IsPauliBounded 2 1.0546e-34 m
      (PhysicsMath.StatisticalMechanics.KineticTheory.maxwellian
        (0.1 * 1.989e30 / 3.086e16 ^ 3 / m) 0 (1e4 ^ 2))) :
    270 < m * 8.98755e16 / 1.602e-19 := by
  rw [isPauliBounded_maxwellian_iff two_pos (by norm_num) hm (by norm_num) (by positivity)] at h
  have hs : √(2 * π * (1e4 : ℝ) ^ 2) = √(2 * π) * 1e4 := by
    rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have h2 : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
  have h3 : 2.5 < √(2 * π) := by
    rw [lt_sqrt (by norm_num)]
    linarith [pi_gt_d2, show (2.5 : ℝ) ^ 2 = 6.25 by norm_num]
  -- `(2π)³ / (2π)^{3/2} = (2π)^{3/2}`
  have h4 : (2 * π * 1.0546e-34) ^ 3 * (0.1 * 1.989e30 / 3.086e16 ^ 3)
        / (2 * √(2 * π * (1e4 : ℝ) ^ 2) ^ 3)
      = √(2 * π) ^ 3 * (1.0546e-34 ^ 3 * (0.1 * 1.989e30 / 3.086e16 ^ 3) / (2 * 1e4 ^ 3)) := by
    have h5 : (2 * π * 1.0546e-34 : ℝ) ^ 3 = √(2 * π) ^ 6 * 1.0546e-34 ^ 3 := by
      rw [show √(2 * π) ^ 6 = (√(2 * π) ^ 2) ^ 3 by ring, h2, mul_pow]
    have h6 : √(2 * π) ≠ 0 := (lt_trans (by norm_num) h3).ne'
    rw [hs, h5]
    field_simp
  have h7 : 15.7 < √(2 * π) ^ 3 := by
    rw [pow_succ, h2]
    have h8 := mul_lt_mul'' (show 6.28 < 2 * π by linarith [pi_gt_d2]) h3 (by norm_num)
      (by norm_num)
    linarith [show (6.28 : ℝ) * 2.5 = 15.7 by norm_num]
  rw [h4] at h
  have h9 : (270 * 1.602e-19 / 8.98755e16 : ℝ) ^ 4 < m ^ 4 := by
    refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_right h7.le (by positivity)).trans h)
    norm_num
  have h10 := lt_of_pow_lt_pow_left₀ 4 hm.le h9
  rw [lt_div_iff₀ (by norm_num), ← div_lt_iff₀ (by norm_num)]
  exact h10

end PhysicsMath.Astrophysics.DarkMatter
