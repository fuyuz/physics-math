module

public import PhysicsMath.CondensedMatter.WeylSemimetals.LandauLevels
public import PhysicsMath.Mathematics.FermiDifferences
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chiral magnetic effect of a Weyl node

The levels of `LandauLevels.lean` are filled with the Fermi function of temperature `T` and
chemical potential `μ`. The particle velocity along the field of a level with the energy `ε(k)` is
`ε'(k)/ħ`. The levels `n ≥ 1` have energies even in `k`, so they carry no current. The level `0`
moves in one direction only, and `∫ (f(x - μ) - f(x)) dx = μ`. Hence the current density of a
node, counted relative to `μ = 0`, is

`J = χ q² B μ / (4π²ħ²)`,

along the field, at every temperature. When all nodes have the same chemical potential the total
current vanishes, since the chiralities add up to zero.

## Physical assumptions
Non-interacting electrons near a node with the isotropic linear Hamiltonian of
`LandauLevels.lean`; the levels are filled according to the Fermi function (an input, as is a
separate chemical potential for each node). The sample is long, so that the sum over the wave
numbers along the field is the integral `∫ dk/2π`; across the field each level has `qB/(2πħ)`
states per area. The current is the difference from the one at `μ = 0`: the filled Dirac sea makes
each integral on its own divergent, and its contribution is not determined by the linear cone.

## Main definitions
- `levelCurrent p ε μ T`
- `magneticCurrent p χ v μ T`

## Main results
- `levelCurrent_zeroLevel`, `levelCurrent_landauLevel`
- `magneticCurrent_eq`: **`J = χ q² B μ/(4π²ħ²)`**
- `sum_magneticCurrent_eq_zero`

## References
- A. Vilenkin, *Equilibrium parity-violating current in a magnetic field*, Phys. Rev. D **22**,
  3080 (1980)
- K. Fukushima, D. E. Kharzeev, H. J. Warringa, *Chiral magnetic effect*, Phys. Rev. D **78**,
  074033 (2008)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.Mathematics MeasureTheory
open scoped Real

variable (p : ChargedParticle)

/-- `∫ dk v(k) (f((ε(k) - μ)/T) - f(ε(k)/T))`, with the velocity `v = ε'/ħ`: the sum over the
wave numbers of the change of the velocity of one level. -/
noncomputable def levelCurrent (ε : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  ∫ k, deriv ε k / p.hbar * (fermi ((ε k - μ) / T) - fermi (ε k / T))

/-- The current density along the field of a node, relative to `μ = 0`: the charge, times the
number `qB/(2πħ)` of states per area, times `∫ dk/2π` of all levels. -/
noncomputable def magneticCurrent (χ v μ T : ℝ) : ℝ :=
  p.charge * (p.charge * p.field / (2 * π * p.hbar)) / (2 * π)
    * (levelCurrent p (fun k => χ * v * p.hbar * k) μ T
      + ∑' n : ℕ, (levelCurrent p (fun k => landauEnergy p v (n + 1) k) μ T
        + levelCurrent p (fun k => -landauEnergy p v (n + 1) k) μ T))

variable {p} {χ v μ T : ℝ}

private theorem zeroLevel_integrand (k : ℝ) :
    deriv (fun k => χ * v * p.hbar * k) k / p.hbar
        * (fermi ((χ * v * p.hbar * k - μ) / T) - fermi (χ * v * p.hbar * k / T))
      = χ * v * (fun x => fermi ((x - μ) / T) - fermi ((x - 0) / T)) (χ * v * p.hbar * k) := by
  rw [((hasDerivAt_id' k).const_mul (χ * v * p.hbar)).deriv, mul_one,
    mul_div_cancel_right₀ _ p.hbar_pos.ne']
  simp only [sub_zero]

theorem integrable_zeroLevel (hχv : χ * v ≠ 0) (hT : 0 < T) :
    Integrable fun k => deriv (fun k => χ * v * p.hbar * k) k / p.hbar
      * (fermi ((χ * v * p.hbar * k - μ) / T) - fermi (χ * v * p.hbar * k / T)) := by
  simp only [zeroLevel_integrand]
  exact ((integrable_fermi_sub μ 0 hT hT).comp_mul_left'
    (mul_ne_zero hχv p.hbar_pos.ne')).const_mul _

/-- The level `0` carries `χμ/ħ`, at every temperature. -/
theorem levelCurrent_zeroLevel (hχ : χ = 1 ∨ χ = -1) (hv : 0 < v) (hT : 0 < T) :
    levelCurrent p (fun k => χ * v * p.hbar * k) μ T = χ * μ / p.hbar := by
  have hħ := p.hbar_pos
  have habs : |χ * v * p.hbar| = v * p.hbar := by
    rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hħ]
    rcases hχ with rfl | rfl <;> simp
  rw [levelCurrent]
  simp only [zeroLevel_integrand]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x => fermi ((x - μ) / T) - fermi ((x - 0) / T)),
    integral_fermi_sub μ 0 hT hT, sub_zero, smul_eq_mul, abs_inv, habs]
  have := hv.ne'
  have := hħ.ne'
  field_simp

private theorem hasDerivAt_landauEnergy (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    HasDerivAt (fun k => landauEnergy p v n k)
      (v ^ 2 * p.hbar ^ 2 * k / landauEnergy p v n k) k := by
  have hr : 0 < (p.hbar * k) ^ 2 + 2 * n * p.hbar * p.charge * p.field := by
    have h : (0 : ℝ) < 2 * n * p.hbar * (p.charge * p.field) :=
      mul_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.2 hn)) p.hbar_pos) p.charge_field_pos
    nlinarith [sq_nonneg (p.hbar * k)]
  have h := (((((hasDerivAt_id' k).const_mul p.hbar).pow 2).add_const
    (2 * n * p.hbar * p.charge * p.field)).sqrt hr.ne').const_mul v
  refine h.congr_deriv ?_
  have := (Real.sqrt_pos.2 hr).ne'
  have := hv.ne'
  rw [landauEnergy]
  field_simp
  simp only [Pi.pow_apply]
  push_cast
  ring_nf

private theorem le_landauEnergy (hv : 0 < v) (n : ℕ) (k : ℝ) :
    v * p.hbar * |k| ≤ landauEnergy p v n k := by
  have h : 0 ≤ (n : ℝ) * (p.hbar * (p.charge * p.field)) :=
    mul_nonneg n.cast_nonneg (mul_pos p.hbar_pos p.charge_field_pos).le
  rw [landauEnergy, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hv.le
  rw [mul_pow, sq_abs, mul_pow]
  linarith

private theorem abs_fermi_sub_le (μ T : ℝ) {s E : ℝ} (hs : s = 1 ∨ s = -1) :
    |fermi ((s * E - μ) / T) - fermi (s * E / T)|
      ≤ (Real.exp (|μ / T|) + 1) * Real.exp (-(E / T)) := by
  have key : ∀ m : ℝ, |m| = |μ / T| →
      |fermi (E / T + m) - fermi (E / T)| ≤ (Real.exp (|μ / T|) + 1) * Real.exp (-(E / T)) := by
    intro m hm
    have h1 : fermi (E / T + m) ≤ Real.exp (|μ / T|) * Real.exp (-(E / T)) := by
      refine (fermi_le_exp_neg _).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, ← hm]
      linarith [neg_le_abs m]
    rw [add_one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_of_pos (fermi_pos _)]
    · rw [abs_of_pos (fermi_pos _)]
      exact fermi_le_exp_neg _
  rcases hs with rfl | rfl
  · rw [one_mul, sub_div, sub_eq_add_neg (E / T)]
    exact key _ (abs_neg _)
  · have e : (-1 * E - μ) / T = -(E / T + μ / T) := by ring
    have e' : -1 * E / T = -(E / T) := by ring
    rw [e, e', fermi_neg, fermi_neg, sub_sub_sub_cancel_left, abs_sub_comm]
    exact key _ rfl

/-- The integrand of a level `n ≥ 1` is integrable. -/
theorem integrable_landauLevel (hv : 0 < v) (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    Integrable fun k => deriv (fun k => s * landauEnergy p v n k) k / p.hbar
      * (fermi ((s * landauEnergy p v n k - μ) / T)
        - fermi (s * landauEnergy p v n k / T)) := by
  have hħ := p.hbar_pos
  set c := v * p.hbar / T with hc
  have hc0 : 0 < c := div_pos (mul_pos hv hħ) hT
  have hi : Integrable fun k : ℝ => v * ((Real.exp (|μ / T|) + 1) * Real.exp (-(c * |k|))) := by
    have h := (integrable_exp_neg_abs_half.comp_mul_left' (mul_pos two_pos hc0).ne')
    refine ((h.congr (ae_of_all _ fun k => ?_)).const_mul _).const_mul _
    change Real.exp (-(|2 * c * k| / 2)) = Real.exp (-(c * |k|))
    rw [abs_mul, abs_of_pos (mul_pos two_pos hc0), mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]
  have hcont : Continuous fun k => landauEnergy p v n k :=
    continuous_iff_continuousAt.2 fun k => (hasDerivAt_landauEnergy hv hn k).continuousAt
  refine hi.mono' ?_ (ae_of_all _ fun k => ?_)
  · refine ((measurable_deriv _).div_const _).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ?_)
    exact (continuous_fermi.comp (((hcont.const_mul s).sub continuous_const).div_const T)).sub
      (continuous_fermi.comp ((hcont.const_mul s).div_const T))
  · have hE := landauEnergy_pos (p := p) hv hn k
    have hle := le_landauEnergy (p := p) hv n k
    have hvel : |deriv (fun k => s * landauEnergy p v n k) k / p.hbar| ≤ v := by
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [((hasDerivAt_landauEnergy hv hn k).const_mul s).deriv, abs_div, abs_mul, hs1, one_mul,
        abs_of_pos hħ, div_le_iff₀ hħ, abs_div, abs_of_pos hE, div_le_iff₀ hE, abs_mul,
        abs_of_pos (mul_pos (pow_pos hv 2) (pow_pos hħ 2))]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hle (mul_pos hv hħ).le)
      ring
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul hvel ((abs_fermi_sub_le μ T hs).trans ?_) (abs_nonneg _) hv.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [hc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hle hT.le

/-- A level with an energy even in `k` carries no current. -/
theorem levelCurrent_eq_zero_of_even {ε : ℝ → ℝ} (h : ∀ k, ε (-k) = ε k) (μ T : ℝ) :
    levelCurrent p ε μ T = 0 := by
  have hd : ∀ k, deriv ε (-k) = -deriv ε k := by
    intro k
    have e := deriv_comp_neg ε k
    rw [funext h] at e
    rw [e, neg_neg]
  have e := integral_neg_eq_self
    (fun k => deriv ε k / p.hbar * (fermi ((ε k - μ) / T) - fermi (ε k / T))) volume
  simp only [h, hd, neg_div, neg_mul, integral_neg] at e
  exact CharZero.neg_eq_self_iff.1 e

/-- The levels `n ≥ 1` carry no current. -/
theorem levelCurrent_landauLevel (s v : ℝ) (n : ℕ) (μ T : ℝ) :
    levelCurrent p (fun k => s * landauEnergy p v n k) μ T = 0 :=
  levelCurrent_eq_zero_of_even
    (fun k => by rw [landauEnergy, landauEnergy, mul_neg, neg_sq]) μ T

/-- **The chiral magnetic effect**: a node of chirality `χ` with the chemical potential `μ`
carries the current density `χ q² B μ/(4π²ħ²)` along the field. -/
theorem magneticCurrent_eq (hχ : χ = 1 ∨ χ = -1) (hv : 0 < v) (hT : 0 < T) :
    magneticCurrent p χ v μ T
      = χ * p.charge ^ 2 * p.field * μ / (4 * π ^ 2 * p.hbar ^ 2) := by
  have h : ∀ n : ℕ, levelCurrent p (fun k => landauEnergy p v (n + 1) k) μ T
      + levelCurrent p (fun k => -landauEnergy p v (n + 1) k) μ T = 0 := by
    intro n
    have h1 := levelCurrent_landauLevel (p := p) 1 v (n + 1) μ T
    have h2 := levelCurrent_landauLevel (p := p) (-1) v (n + 1) μ T
    simp only [one_mul] at h1
    simp only [neg_one_mul] at h2
    rw [h1, h2, add_zero]
  rw [magneticCurrent, tsum_congr h, tsum_zero, add_zero, levelCurrent_zeroLevel hχ hv hT]
  have := p.hbar_pos.ne'
  field_simp
  ring

/-- With one chemical potential for all nodes, and chiralities that add up to zero, **there is no
current in equilibrium**. -/
theorem sum_magneticCurrent_eq_zero {ι : Type*} (Z : Finset ι) {χ v : ι → ℝ}
    (hχ : ∀ z ∈ Z, χ z = 1 ∨ χ z = -1) (hsum : ∑ z ∈ Z, χ z = 0) (hv : ∀ z ∈ Z, 0 < v z)
    (hT : 0 < T) : ∑ z ∈ Z, magneticCurrent p (χ z) (v z) μ T = 0 := by
  have h : ∀ z ∈ Z, magneticCurrent p (χ z) (v z) μ T
      = χ z * (p.charge ^ 2 * p.field * μ / (4 * π ^ 2 * p.hbar ^ 2)) := fun z hz => by
    rw [magneticCurrent_eq (hχ z hz) (hv z hz) hT]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hsum, zero_mul]

end PhysicsMath.CondensedMatter.WeylSemimetals
