module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PhysicsMath.CondensedMatter.Semiconductors.ParabolicBands

/-!
# The intrinsic density of silicon

With the measured numbers of silicon at `T = 300 K`, the gap `E_g = 1.12 eV` and the effective
densities of states `N_c = 2.8 · 10¹⁹ cm⁻³` and `N_v = 2.65 · 10¹⁹ cm⁻³` (inputs), the intrinsic
density lies between `10⁹` and `2 · 10¹⁰ cm⁻³`: less than one carrier for `10¹²` atoms, of which
there are `5 · 10²²` per `cm³`. Energies are in `eV`, so that `T = k_B · 300 K` with
`k_B = 8.617333 · 10⁻⁵ eV/K`.

## Physical assumptions
- Those of `ParabolicBands.lean`; the measured numbers above.

## Main results
- `silicon_intrinsicDensity_mem`, `silicon_electronDensity_lt`
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real

variable {me mh ħ Ec Ev : ℝ} {hme : 0 < me} {hmh : 0 < mh} {hħ : 0 < ħ} {gap : Ev < Ec}

/-- The temperature `300 K` in `eV`. -/
noncomputable def roomTemperature : ℝ := 8.617333e-5 * 300

theorem roomTemperature_pos : 0 < roomTemperature := by
  norm_num [roomTemperature]

/-- **Silicon at room temperature** has an intrinsic density between `10⁹` and
`2 · 10¹⁰ cm⁻³`. -/
theorem silicon_intrinsicDensity_mem
    (hc : effectiveDensity me ħ roomTemperature = 2.8e19)
    (hv : effectiveDensity mh ħ roomTemperature = 2.65e19) (hg : Ec - Ev = 1.12) :
    1e9 < intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) roomTemperature
      ∧ intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) roomTemperature
        < 2e10 := by
  set n := intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) roomTemperature
    with hn
  have n0 : 0 < n := intrinsicDensity_pos _ roomTemperature_pos
  set x := (Ec - Ev) / roomTemperature / 2 with hx
  have sq : n ^ 2 * exp x ^ 2 = 2.8e19 * 2.65e19 := by
    have e : exp x ^ 2 = exp ((Ec - Ev) / roomTemperature) := by
      rw [sq, ← exp_add, hx, add_halves]
    rw [hn, intrinsicDensity_sq_parabolic roomTemperature_pos, hc, hv, e, mul_assoc,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have xlo : (21.5 : ℝ) < x := by
    rw [hx, hg, roomTemperature]
    norm_num
  have xhi : x < 22 := by
    rw [hx, hg, roomTemperature]
    norm_num
  have e21 : exp 21 = exp 1 ^ 21 := by
    rw [← exp_natCast_mul]
    norm_num
  have e22 : exp 22 = exp 1 ^ 22 := by
    rw [← exp_natCast_mul]
    norm_num
  have lower : (1.97e9 : ℝ) < exp x := by
    refine lt_of_lt_of_le ?_ (exp_le_exp.2 xlo.le)
    have half : (1.5 : ℝ) ≤ exp 0.5 := by
      have := add_one_le_exp (0.5 : ℝ)
      linarith
    have one : (2.7182818 : ℝ) ^ 21 ≤ exp 21 := by
      rw [e21]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    rw [show (21.5 : ℝ) = 21 + 0.5 by norm_num, exp_add]
    calc (1.97e9 : ℝ) < 2.7182818 ^ 21 * 1.5 := by norm_num
      _ ≤ exp 21 * exp 0.5 := mul_le_mul one half (by norm_num) (exp_pos _).le
  have upper : exp x < 3.6e9 := by
    refine (exp_lt_exp.2 xhi).trans_le ?_
    rw [e22]
    refine (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] :
      exp 1 ≤ 2.7182819) 22).trans (by norm_num)
  have product : (n * exp x) ^ 2 = 2.8e19 * 2.65e19 := by rw [mul_pow, sq]
  have lo : 2.7e19 < n * exp x :=
    (sq_lt_sq₀ (by norm_num) (mul_pos n0 (exp_pos x)).le).1 (by rw [product]; norm_num)
  have hi : n * exp x < 2.73e19 :=
    (sq_lt_sq₀ (mul_pos n0 (exp_pos x)).le (by norm_num)).1 (by rw [product]; norm_num)
  constructor
  · have : n * exp x ≤ n * 3.6e9 := mul_le_mul_of_nonneg_left upper.le n0.le
    linarith
  · have : n * 1.97e9 ≤ n * exp x := mul_le_mul_of_nonneg_left lower.le n0.le
    linarith

/-- **Pure silicon has less than one conduction electron for `10¹²` atoms** at room
temperature. -/
theorem silicon_electronDensity_lt
    (hc : effectiveDensity me ħ roomTemperature = 2.8e19)
    (hv : effectiveDensity mh ħ roomTemperature = 2.65e19) (hg : Ec - Ev = 1.12) {μ : ℝ}
    (h : electronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ roomTemperature
      = holeDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ roomTemperature) :
    electronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ roomTemperature * 1e12
      < 5e22 := by
  set B := parabolicBands me mh ħ Ec Ev hme hmh hħ gap
  have le : electronDensity B μ roomTemperature ≤ intrinsicDensity B roomTemperature := by
    have := electronDensity_mul_holeDensity_le B μ roomTemperature_pos
    rw [← h, ← sq] at this
    exact (sq_le_sq₀ (electronDensity_pos B μ roomTemperature_pos).le
      (intrinsicDensity_pos B roomTemperature_pos).le).1 this
  have := (silicon_intrinsicDensity_mem (hme := hme) (hmh := hmh) (hħ := hħ) (gap := gap)
    hc hv hg).2
  linarith

end PhysicsMath.CondensedMatter.Semiconductors
