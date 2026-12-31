module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.CondensedMatter.InteractingElectrons.ExchangeSelfEnergy
public import PhysicsMath.Mathematics.RadialBallIntegrals

/-!
# The energy of the electron gas with exchange

One spin state filled up to `k_F` has the number density `k_F³/(6π²)`, the kinetic energy density
`ħ²k_F⁵/(20π²m)` and the exchange energy density `-g k_F⁴/(8π³)` (half of the sum of
`exchangeSelfEnergy`, each pair counted once). For two spin states the exchange energy per volume
is `-g k_F⁴/(4π³)`, per electron `-(3/4π) g k_F`, and as a functional of the density `n`
**Dirac's** `-(3/4)(3/π)^{1/3} g n^{4/3}`.

In atomic units (`ħ = m = g = 1`) and with `4π r_s³/3 = 1/n`, the energy per electron is
`a/r_s² - b/r_s`. It is lowest at `r_s = 2a/b ≈ 4.82`: exchange alone binds the gas. With all
spins parallel it is `2^{2/3} a/r_s² - 2^{1/3} b/r_s`, which is lower exactly for
`r_s > (a/b)(2^{1/3} + 1) ≈ 5.45`: **Bloch's ferromagnetism**. This is a property of the
approximation. The true gas does this, if at all, only at a much lower density.

## Physical assumptions
Those of `ExchangeSelfEnergy.lean` (**the approximation of Hartree and Fock** for plane waves in a
neutralizing background). Only the unpolarized and the fully polarized filling are compared.

## Main definitions
- `spinDensity k_F`, `kineticDensity ħ m k_F`, `exchangeDensity g k_F`: one spin state
- `unpolarizedEnergy r_s`, `polarizedEnergy r_s`

## Main results
- `exchangeDensity_eq`, `exchange_per_electron`, `dirac_exchange`
- `unpolarizedEnergy_eq`, `polarizedEnergy_eq`, `unpolarizedEnergy_min`,
  `wignerSeitz_min_bounds`
- `polarizedEnergy_lt_iff`, `bloch_radius_bounds`

## Not covered
Correlation energy, partial polarization, the Wigner crystal.

## References
- P. A. M. Dirac, *Note on Exchange Phenomena in the Thomas Atom*, Proc. Camb. Philos. Soc. 26,
  376 (1930)
- F. Bloch, *Bemerkung zur Elektronentheorie des Ferromagnetismus und der elektrischen
  Leitfähigkeit*, Z. Phys. 57, 545 (1929)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.InteractingElectrons

open MeasureTheory Set intervalIntegral Metric
open PhysicsMath.CondensedMatter.ElectronResponse PhysicsMath.Mathematics
open scoped Real

/-- Momentum space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The number of electrons per volume in one spin state filled up to `k_F`. -/
noncomputable def spinDensity (kF : ℝ) : ℝ := (∫ _ in ball (0 : E₃) kF, (1 : ℝ)) / (2 * π) ^ 3

/-- The kinetic energy per volume of one spin state. -/
noncomputable def kineticDensity (ħ m kF : ℝ) : ℝ :=
  (∫ k in ball (0 : E₃) kF, ħ ^ 2 * ‖k‖ ^ 2 / (2 * m)) / (2 * π) ^ 3

/-- The exchange energy per volume of one spin state: each pair of electrons counted once. -/
noncomputable def exchangeDensity (g kF : ℝ) : ℝ :=
  (∫ k in ball (0 : E₃) kF, exchangeSelfEnergy g kF k) / 2 / (2 * π) ^ 3

private theorem setIntegral_ball_norm (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in ball (0 : E₃) R, f ‖p‖ = 4 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  rw [← setIntegral_closedBall_norm f hR]
  refine setIntegral_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 R).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne)

theorem spinDensity_eq {kF : ℝ} (hkF : 0 ≤ kF) : spinDensity kF = kF ^ 3 / (6 * π ^ 2) := by
  rw [spinDensity, setIntegral_ball_norm (fun _ => 1) hkF]
  simp only [mul_one, integral_pow]
  have := Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem kineticDensity_eq (ħ m : ℝ) {kF : ℝ} (hkF : 0 ≤ kF) :
    kineticDensity ħ m kF = ħ ^ 2 * kF ^ 5 / (20 * π ^ 2 * m) := by
  have e : ∀ r : ℝ, r ^ 2 * (ħ ^ 2 * r ^ 2 / (2 * m)) = ħ ^ 2 / (2 * m) * r ^ 4 :=
    fun r => by ring
  rw [kineticDensity, setIntegral_ball_norm (fun r => ħ ^ 2 * r ^ 2 / (2 * m)) hkF]
  simp only [e, intervalIntegral.integral_const_mul, integral_pow]
  have : π * π⁻¹ ^ 3 = π⁻¹ ^ 2 := by
    have := Real.pi_ne_zero
    field_simp
  push_cast
  linear_combination (ħ ^ 2 * m⁻¹ * kF ^ 5 / 20) * this

/-- `∫₀¹ x² F(x) dx = 1/4` for Lindhard's function. -/
private theorem integral_sq_mul_lindhardF :
    ∫ x in (0 : ℝ)..1, x ^ 2 * lindhardF x = 1 / 4 := by
  set f : ℝ → ℝ := fun x => x ^ 2 / 2
    + x * (1 - x ^ 2) / 4 * (Real.log (1 + x) - Real.log (1 - x)) with hf
  set A : ℝ → ℝ := fun x => x ^ 3 / 6 - (1 - x ^ 2) ^ 2 / 16
    * (Real.log (1 + x) - Real.log (1 - x)) + (x - x ^ 3 / 3) / 8 with hA
  have int : IntervalIntegrable f volume 0 1 := by
    have h1 : IntervalIntegrable (fun x => Real.log (1 + x)) volume 0 1 := by
      simpa using (intervalIntegrable_log' (a := 1 + 0) (b := 1 + 1)).comp_add_left 1
    have h2 : IntervalIntegrable (fun x => Real.log (1 - x)) volume 0 1 := by
      simpa using (intervalIntegrable_log' (a := 1 - 0) (b := 1 - 1)).comp_sub_left 1
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1).add
      ((h1.sub h2).continuousOn_mul (by fun_prop))
  have cont : ContinuousOn A (Icc 0 1) := by
    have e : ∀ x ∈ Icc (0 : ℝ) 1, A x = x ^ 3 / 6 - ((1 - x) ^ 2 * (1 + x) ^ 2
          * Real.log (1 + x) - (1 - x) * (1 + x) ^ 2 * ((1 - x) * Real.log (1 - x))) / 16
        + (x - x ^ 3 / 3) / 8 := fun x _ => by
      rw [hA]
      ring
    refine ContinuousOn.congr ?_ e
    have l1 : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun x hx => (by linarith [hx.1] : 0 < 1 + x).ne'
    have l2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have := l2.continuousOn (s := Icc 0 1)
    fun_prop
  have deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (f x) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := (by linarith [hx.1] : 0 < 1 + x).ne'
    have h2 : 1 - x ≠ 0 := (by linarith [hx.2] : 0 < 1 - x).ne'
    have l := (((hasDerivAt_id x).const_add 1).log h1).sub (((hasDerivAt_id x).const_sub 1).log h2)
    have p := ((((hasDerivAt_pow 2 x).const_sub 1).pow 2).div_const 16).mul l
    have q := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).div_const 8
    refine ((((hasDerivAt_pow 3 x).div_const 6).sub p).add q).congr_deriv ?_
    simp only [hf, id, Pi.sub_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have key := integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont deriv int
  have e : ∫ x in (0 : ℝ)..1, x ^ 2 * lindhardF x = ∫ x in (0 : ℝ)..1, f x := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have x0 : x ≠ 0 := hx.1.ne'
    rcases hx.2.eq_or_lt with rfl | h
    · rw [lindhardF_one]
      norm_num [hf]
    have h1 : 1 + x ≠ 0 := (by linarith [hx.1] : 0 < 1 + x).ne'
    have h2 : 1 - x ≠ 0 := (by linarith : 0 < 1 - x).ne'
    rw [lindhardF, Real.log_abs, Real.log_div h1 h2, hf]
    field_simp
  rw [e, key]
  norm_num [hA]

/-- **The exchange energy per volume of one spin state** is `-g k_F⁴/(8π³)`. -/
theorem exchangeDensity_eq (g : ℝ) {kF : ℝ} (hkF : 0 ≤ kF) :
    exchangeDensity g kF = -(g * kF ^ 4 / (8 * π ^ 3)) := by
  rcases hkF.eq_or_lt with rfl | hkF
  · simp [exchangeDensity]
  have ae : ∀ᵐ k : E₃, k ∈ ball (0 : E₃) kF → exchangeSelfEnergy g kF k
      = -(2 * g * kF / π) * lindhardF (‖k‖ / kF) := by
    filter_upwards [Measure.ae_ne volume (0 : E₃)] with k hk _ using
      exchangeSelfEnergy_eq g hkF hk
  have scaled : ∫ r in (0 : ℝ)..kF, r ^ 2 * lindhardF (r / kF) = kF ^ 3 / 4 := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := kF)
      (fun x => x ^ 2 * lindhardF x) hkF.ne'
    rw [zero_div, div_self hkF.ne', integral_sq_mul_lindhardF, smul_eq_mul] at h
    have e : ∫ r in (0 : ℝ)..kF, r ^ 2 * lindhardF (r / kF)
        = kF ^ 2 * ∫ r in (0 : ℝ)..kF, (r / kF) ^ 2 * lindhardF (r / kF) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have := hkF.ne'
      field_simp
    rw [e, h]
    ring
  rw [exchangeDensity, setIntegral_congr_ae measurableSet_ball ae,
    MeasureTheory.integral_const_mul,
    setIntegral_ball_norm (fun r => lindhardF (r / kF)) hkF.le, scaled]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The exchange energy per electron** is `-(3/4π) g k_F`. -/
theorem exchange_per_electron (g : ℝ) {kF : ℝ} (hkF : 0 < kF) :
    2 * exchangeDensity g kF / (2 * spinDensity kF) = -(3 / (4 * π) * g * kF) := by
  rw [exchangeDensity_eq g hkF.le, spinDensity_eq hkF.le]
  have := Real.pi_ne_zero
  have := hkF.ne'
  field_simp
  ring

/-- **Dirac's exchange energy**: `-(3/4)(3/π)^{1/3} g n^{4/3}` per volume, for two spin states
with the density `n`. -/
theorem dirac_exchange (g : ℝ) {kF : ℝ} (hkF : 0 ≤ kF) :
    2 * exchangeDensity g kF
      = -(3 / 4 * (3 / π) ^ (1 / 3 : ℝ) * g * (2 * spinDensity kF) ^ (4 / 3 : ℝ)) := by
  rcases hkF.eq_or_lt with rfl | hkF
  · rw [exchangeDensity_eq g le_rfl, spinDensity_eq le_rfl]
    norm_num
  set n := 2 * spinDensity kF with hn
  have nv : n = kF ^ 3 / (3 * π ^ 2) := by
    rw [hn, spinDensity_eq hkF.le]
    ring
  have n0 : 0 < n := by
    rw [nv]
    positivity
  have root : (3 / π) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) = kF / π := by
    rw [← Real.mul_rpow (by positivity) n0.le]
    have e : 3 / π * n = (kF / π) ^ 3 := by
      rw [nv]
      have := Real.pi_ne_zero
      field_simp
    rw [e, one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast (by positivity : 0 ≤ kF / π) three_ne_zero
  have split : n ^ (4 / 3 : ℝ) = n * n ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add n0, Real.rpow_one]
  have e : 3 / 4 * (3 / π) ^ (1 / 3 : ℝ) * g * n ^ (4 / 3 : ℝ)
      = 3 / 4 * g * n * ((3 / π) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ)) := by
    rw [split]
    ring
  rw [e, root, nv, exchangeDensity_eq g hkF.le]
  have := Real.pi_ne_zero
  field_simp
  ring

/-! ### The energy as a function of the density -/

/-- The radius `r_s`, `4π r_s³/3 = 1/n`, gives `k_F = (9π/4)^{1/3}/r_s` for two spin states. -/
noncomputable def fermiMomentum (r : ℝ) : ℝ := (9 * π / 4) ^ (1 / 3 : ℝ) / r

private theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [one_div]
  exact_mod_cast Real.rpow_inv_natCast_pow hx three_ne_zero

theorem fermiMomentum_pos {r : ℝ} (hr : 0 < r) : 0 < fermiMomentum r := by
  unfold fermiMomentum
  positivity

/-- `n = 3/(4π r_s³)`. -/
theorem two_mul_spinDensity_fermiMomentum {r : ℝ} (hr : 0 < r) :
    2 * spinDensity (fermiMomentum r) = 3 / (4 * π * r ^ 3) := by
  rw [spinDensity_eq (fermiMomentum_pos hr).le, fermiMomentum, div_pow,
    cube_root_cube (by positivity)]
  have := Real.pi_ne_zero
  have := hr.ne'
  field_simp
  ring

/-- The energy per electron of the gas with both spin states equally filled, atomic units. -/
noncomputable def unpolarizedEnergy (r : ℝ) : ℝ :=
  (2 * kineticDensity 1 1 (fermiMomentum r) + 2 * exchangeDensity 1 (fermiMomentum r))
    / (2 * spinDensity (fermiMomentum r))

/-- The energy per electron of the gas of the same density with all spins parallel: one spin
state, filled up to `2^{1/3} k_F`. -/
noncomputable def polarizedEnergy (r : ℝ) : ℝ :=
  (kineticDensity 1 1 (2 ^ (1 / 3 : ℝ) * fermiMomentum r)
      + exchangeDensity 1 (2 ^ (1 / 3 : ℝ) * fermiMomentum r))
    / spinDensity (2 ^ (1 / 3 : ℝ) * fermiMomentum r)

/-- The two gases have the same density. -/
theorem spinDensity_polarized {r : ℝ} (hr : 0 < r) :
    spinDensity (2 ^ (1 / 3 : ℝ) * fermiMomentum r) = 2 * spinDensity (fermiMomentum r) := by
  have k := fermiMomentum_pos hr
  rw [spinDensity_eq (by positivity), spinDensity_eq k.le, mul_pow, cube_root_cube zero_le_two]
  ring

/-- The coefficient `a = (3/10)(9π/4)^{2/3}` of the kinetic energy. -/
noncomputable def kineticCoefficient : ℝ := 3 / 10 * ((9 * π / 4) ^ (1 / 3 : ℝ)) ^ 2

/-- The coefficient `b = (3/4π)(9π/4)^{1/3}` of the exchange energy. -/
noncomputable def exchangeCoefficient : ℝ := 3 / (4 * π) * (9 * π / 4) ^ (1 / 3 : ℝ)

theorem kineticCoefficient_pos : 0 < kineticCoefficient := by
  unfold kineticCoefficient
  positivity

theorem exchangeCoefficient_pos : 0 < exchangeCoefficient := by
  unfold exchangeCoefficient
  positivity

private theorem energy_per_electron {kF : ℝ} (hkF : 0 < kF) :
    (kineticDensity 1 1 kF + exchangeDensity 1 kF) / spinDensity kF
      = 3 / 10 * kF ^ 2 - 3 / (4 * π) * kF := by
  rw [kineticDensity_eq 1 1 hkF.le, exchangeDensity_eq 1 hkF.le, spinDensity_eq hkF.le]
  have := Real.pi_ne_zero
  have := hkF.ne'
  field_simp
  ring

/-- **The energy per electron** `a/r_s² - b/r_s`. -/
theorem unpolarizedEnergy_eq {r : ℝ} (hr : 0 < r) :
    unpolarizedEnergy r = kineticCoefficient / r ^ 2 - exchangeCoefficient / r := by
  rw [unpolarizedEnergy, ← mul_add, mul_div_mul_left _ _ two_ne_zero,
    energy_per_electron (fermiMomentum_pos hr), fermiMomentum, kineticCoefficient,
    exchangeCoefficient]
  ring

/-- With all spins parallel: `2^{2/3} a/r_s² - 2^{1/3} b/r_s`. -/
theorem polarizedEnergy_eq {r : ℝ} (hr : 0 < r) :
    polarizedEnergy r = (2 ^ (1 / 3 : ℝ)) ^ 2 * kineticCoefficient / r ^ 2
      - 2 ^ (1 / 3 : ℝ) * exchangeCoefficient / r := by
  have k := fermiMomentum_pos hr
  rw [polarizedEnergy, energy_per_electron (by positivity), fermiMomentum, kineticCoefficient,
    exchangeCoefficient]
  ring

/-- **Exchange alone binds the gas**: the energy per electron has its minimum `-b²/4a < 0` at
`r_s = 2a/b`, and only there. -/
theorem unpolarizedEnergy_min {r : ℝ} (hr : 0 < r) :
    let r0 := 2 * kineticCoefficient / exchangeCoefficient
    unpolarizedEnergy r0 = -(exchangeCoefficient ^ 2 / (4 * kineticCoefficient))
      ∧ unpolarizedEnergy r0 ≤ unpolarizedEnergy r
      ∧ (unpolarizedEnergy r = unpolarizedEnergy r0 → r = r0) := by
  intro r0
  have a0 := kineticCoefficient_pos
  have b0 := exchangeCoefficient_pos
  have r00 : 0 < r0 := by positivity
  have val : unpolarizedEnergy r0 = -(exchangeCoefficient ^ 2 / (4 * kineticCoefficient)) := by
    rw [unpolarizedEnergy_eq r00]
    simp only [r0]
    have := a0.ne'
    have := b0.ne'
    field_simp
    ring
  have sq : unpolarizedEnergy r - unpolarizedEnergy r0
      = kineticCoefficient * (1 / r - exchangeCoefficient / (2 * kineticCoefficient)) ^ 2 := by
    rw [val, unpolarizedEnergy_eq hr]
    have := a0.ne'
    have := hr.ne'
    field_simp
    ring
  refine ⟨val, sub_nonneg.1 (sq ▸ mul_nonneg a0.le (sq_nonneg _)), fun h => ?_⟩
  rw [h, sub_self] at sq
  have h1 := (mul_eq_zero.1 sq.symm).resolve_left a0.ne'
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero, div_eq_div_iff hr.ne' (by positivity)] at h1
  simp only [r0]
  rw [eq_div_iff b0.ne']
  linear_combination -h1

private theorem coefficient_ratio :
    kineticCoefficient / exchangeCoefficient = 2 * π / 5 * (9 * π / 4) ^ (1 / 3 : ℝ) := by
  unfold kineticCoefficient exchangeCoefficient
  have := Real.pi_ne_zero
  have : (0 : ℝ) < (9 * π / 4) ^ (1 / 3 : ℝ) := by positivity
  field_simp
  ring

private theorem cube_root_bounds :
    1.919 < (9 * π / 4) ^ (1 / 3 : ℝ) ∧ (9 * π / 4) ^ (1 / 3 : ℝ) < 1.92 := by
  have c := cube_root_cube (show 0 ≤ 9 * π / 4 by positivity)
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [c]
    norm_num at h1 ⊢
    linarith
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [c]
    norm_num at h2 ⊢
    linarith

/-- The minimum lies at `r_s ≈ 4.82`. -/
theorem wignerSeitz_min_bounds :
    4.82 < 2 * kineticCoefficient / exchangeCoefficient
      ∧ 2 * kineticCoefficient / exchangeCoefficient < 4.83 := by
  rw [mul_div_assoc, coefficient_ratio]
  obtain ⟨c1, c2⟩ := cube_root_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  set c := (9 * π / 4) ^ (1 / 3 : ℝ)
  norm_num at h1 h2 c1 c2 ⊢
  constructor <;> nlinarith

/-- **Bloch**: the gas with all spins parallel has the lower energy exactly for
`r_s > (a/b)(2^{1/3} + 1)`. -/
theorem polarizedEnergy_lt_iff {r : ℝ} (hr : 0 < r) :
    polarizedEnergy r < unpolarizedEnergy r
      ↔ kineticCoefficient / exchangeCoefficient * (2 ^ (1 / 3 : ℝ) + 1) < r := by
  have b0 := exchangeCoefficient_pos
  have t1 : (1 : ℝ) < 2 ^ (1 / 3 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  set t := (2 : ℝ) ^ (1 / 3 : ℝ) with ht
  have e : polarizedEnergy r - unpolarizedEnergy r
      = (t - 1) / r ^ 2 * (kineticCoefficient * (t + 1) - exchangeCoefficient * r) := by
    rw [polarizedEnergy_eq hr, unpolarizedEnergy_eq hr, ← ht]
    have := hr.ne'
    field_simp
    ring
  have pos : 0 < (t - 1) / r ^ 2 := div_pos (sub_pos.2 t1) (pow_pos hr 2)
  rw [← sub_neg, e, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left pos, neg_pos, sub_neg,
    div_mul_eq_mul_div, div_lt_iff₀ b0, mul_comm r]

/-- The polarization sets in at `r_s ≈ 5.45`. -/
theorem bloch_radius_bounds :
    5.44 < kineticCoefficient / exchangeCoefficient * (2 ^ (1 / 3 : ℝ) + 1)
      ∧ kineticCoefficient / exchangeCoefficient * (2 ^ (1 / 3 : ℝ) + 1) < 5.46 := by
  rw [coefficient_ratio]
  obtain ⟨c1, c2⟩ := cube_root_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have c := cube_root_cube (show (0 : ℝ) ≤ 2 by norm_num)
  have t1 : 1.259 < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [c]
    norm_num
  have t2 : (2 : ℝ) ^ (1 / 3 : ℝ) < 1.26 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [c]
    norm_num
  set x := (9 * π / 4) ^ (1 / 3 : ℝ)
  set t := (2 : ℝ) ^ (1 / 3 : ℝ)
  norm_num at h1 h2 c1 c2 t1 t2 ⊢
  have l : (3.1415 : ℝ) * 1.919 < π * x := mul_lt_mul'' (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num) (by norm_num)
  have u : π * x < 3.1416 * 1.92 := mul_lt_mul'' (by norm_num; linarith) (by norm_num; linarith)
    Real.pi_pos.le (by positivity)
  norm_num at l u
  constructor <;> nlinarith

end PhysicsMath.CondensedMatter.InteractingElectrons
