module

public import PhysicsMath.Mathematics.CothBounds
public import PhysicsMath.ParticlePhysics.StrongFields.LandauSea

/-!
# The Lagrangian of Heisenberg and Euler

After the subtraction from the energy of the filled sea (`LandauSea.lean`) of the energy without
field and of the term `∝ B²`, which only changes the charge, the limit `ε → 0` is

`L₁(B) = -(1/8π²) ∫₀^∞ ds s⁻³ e^(-m²s) [(eBs) coth(eBs) - 1 - (eBs)²/3]`.

It is not negative and `L₁/B⁴ → e⁴/(360 π² m⁴) = 2α²/45m⁴` for weak fields.

## Physical assumptions
Those of `LandauSea.lean`: the Landau levels and their degeneracy, the energy of the vacuum and
the way of cutting off are inputs. A constant magnetic field of any strength; one loop, no photons
exchanged. Heaviside–Lorentz units with `ħ = c = 1`.

## Main definitions
- `chargeIntegral`, `heisenbergEuler`

## Main results
- `tendsto_renormalized`: **the Lagrangian of Heisenberg and Euler**
- `tendsto_chargeIntegral_div_log`: the term `∝ B²` grows with the logarithm of the cutoff
- `heisenbergEuler_nonneg`, `tendsto_heisenbergEuler_div_pow_four`

## References
- W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, Z. Phys.
  **98**, 714 (1936)
- J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, Phys. Rev. **82**, 664 (1951)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.StrongFields

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- `∫_ε^∞ e^(-m²s) ds/s`, the integral in the change of the charge. -/
noncomputable def chargeIntegral (ε m : ℝ) : ℝ := ∫ s in Ioi ε, exp (-(m ^ 2 * s)) / s

/-- **The Lagrangian of Heisenberg and Euler** for a magnetic field, with `b = eB`. -/
noncomputable def heisenbergEuler (m b : ℝ) : ℝ :=
  -(8 * π ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
    * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)

/-- The bracket `(x coth x - 1 - x²/3)` lies between `-x⁴/45` and `0`. -/
private theorem bracket_bounds {x : ℝ} (hx : 0 < x) :
    -(x ^ 4 / 45) ≤ x * (cosh x / sinh x) - 1 - x ^ 2 / 3
      ∧ x * (cosh x / sinh x) - 1 - x ^ 2 / 3 ≤ 0 := by
  have hs : 0 < sinh x := sinh_pos_iff.2 hx
  have e : x * (cosh x / sinh x) = x * cosh x / sinh x := by ring
  have h1 := (le_div_iff₀ hs).2 (one_add_sub_mul_sinh_le_mul_cosh hx.le)
  have h2 := (div_le_iff₀ hs).2 (mul_cosh_le_one_add_mul_sinh hx.le)
  rw [e]
  exact ⟨by linarith, by linarith⟩

private theorem integrableOn_mul_exp {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun s : ℝ => s * exp (-(m ^ 2 * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := m ^ 2)
    (by norm_num) one_pos (pow_two_pos_of_ne_zero hm)
  simpa only [rpow_one, neg_mul] using h

private theorem norm_integrand_le {m b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ‖(s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
        * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)‖
      ≤ b ^ 4 / 45 * (s * exp (-(m ^ 2 * s))) := by
  obtain ⟨h1, h2⟩ := bracket_bounds (mul_pos hb hs)
  have h0 : 0 ≤ (s ^ 3)⁻¹ * exp (-(m ^ 2 * s)) :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le 3)) (exp_pos _).le
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonpos h2]
  refine (mul_le_mul_of_nonneg_left (neg_le.1 h1) h0).trans (le_of_eq ?_)
  have := hs.ne'
  field_simp

private theorem integrableOn_integrand {m b : ℝ} (hm : m ≠ 0) (hb : 0 < b) :
    IntegrableOn (fun s => (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
      * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)) (Ioi 0) := by
  refine ((integrableOn_mul_exp hm).const_mul (b ^ 4 / 45)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_integrand_le hb hs

/-- **The Lagrangian of Heisenberg and Euler**: minus the energy of the sea in the field, plus the
energy without field, plus the term `b² ∫ e^(-m²s) ds/s / 24π²` that changes the charge, tends to
`L₁(b)` when the cutoff is removed. -/
theorem tendsto_renormalized {m b : ℝ} (hm : m ≠ 0) (hb : 0 < b) :
    Tendsto (fun ε => -filledSeaEnergy ε m b + freeSeaEnergy ε m
        + b ^ 2 / (24 * π ^ 2) * chargeIntegral ε m) (𝓝[>] 0) (𝓝 (heisenbergEuler m b)) := by
  have hlim : Tendsto (fun ε => -(8 * π ^ 2)⁻¹ * ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
      * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)) (𝓝[>] 0)
      (𝓝 (heisenbergEuler m b)) := by
    refine Tendsto.const_mul _ ?_
    have h : Tendsto (fun ε => ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
        * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)) (𝓝[≥] 0)
        (𝓝 (∫ s in Ioi (0 : ℝ), (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
          * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3))) :=
      (integrableOn_integrand hm hb).continuousWithinAt_Ici_primitive_Ioi
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h3 := integrableOn_exp_div_pow hε (sq_nonneg m) (by norm_num : 2 ≤ 3)
  have h1 : IntegrableOn (fun s => exp (-(m ^ 2 * s)) / s) (Ioi ε) := by
    have h := integrableOn_exp_neg_Ioi ε
    refine ((exp_neg_integrableOn_Ioi ε (pow_two_pos_of_ne_zero hm)).div_const ε).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
    rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (hε.trans hs).le), neg_mul]
    exact div_le_div_of_nonneg_left (exp_pos _).le hε hs.le
  have hF : IntegrableOn (fun s => (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
      * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)) (Ioi ε) :=
    (integrableOn_integrand hm hb).mono_set (Ioi_subset_Ioi hε.le)
  have hsum : IntegrableOn (fun s => (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
      * (b * s * (cosh (b * s) / sinh (b * s)))) (Ioi ε) := by
    refine ((hF.add h3).add (h1.const_mul (b ^ 2 / 3))).congr_fun (fun s (hs : ε < s) => ?_)
      measurableSet_Ioi
    have := (hε.trans hs).ne'
    simp only [Pi.add_apply]
    field_simp
    ring
  have e : ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
        * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)
      = (∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
          * (b * s * (cosh (b * s) / sinh (b * s))))
        - (∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s)))
        - b ^ 2 / 3 * chargeIntegral ε m := by
    have h4 := integral_sub hsum h3
    have h5 := integral_sub (hsum.sub h3) (h1.const_mul (b ^ 2 / 3))
    simp only [Pi.sub_apply] at h5
    rw [h4, integral_const_mul] at h5
    rw [chargeIntegral, ← h5]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : ε < s) => ?_
    have := (hε.trans hs).ne'
    field_simp
  rw [filledSeaEnergy_eq hε hb, freeSeaEnergy_eq hε, e]
  have := pi_ne_zero
  generalize (∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
    * (b * s * (cosh (b * s) / sinh (b * s)))) = I
  generalize (∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))) = J
  field_simp
  ring

/-- **The term `∝ B²` grows with the logarithm of the cutoff**: `∫_ε e^(-m²s) ds/s / ln(1/ε) → 1`.
With `e² = 4πα` its coefficient `e²/12π²` in `-(B²/2)` is the `α/3π` of the vacuum
polarization. -/
theorem tendsto_chargeIntegral_div_log {m : ℝ} (hm : m ≠ 0) :
    Tendsto (fun ε => chargeIntegral ε m / log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ => log x⁻¹) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hint : ∀ ε, 0 < ε → IntegrableOn (fun s => exp (-(m ^ 2 * s)) / s) (Ioi ε) := by
    intro ε hε
    refine ((exp_neg_integrableOn_Ioi ε (pow_two_pos_of_ne_zero hm)).div_const ε).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
    rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (hε.trans hs).le), neg_mul]
    exact div_le_div_of_nonneg_left (exp_pos _).le hε hs.le
  set C := chargeIntegral 1 m with hC
  have hb : ∀ x ∈ Ioo (0 : ℝ) 1, |chargeIntegral x m - log x⁻¹| ≤ m ^ 2 + |C| := by
    intro x hx
    have h1 : IntervalIntegrable (fun s => exp (-(m ^ 2 * s)) / s) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2
        ((hint x hx.1).mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume x 1 :=
      intervalIntegral.intervalIntegrable_inv
        (fun s hs => by
          rw [uIcc_of_le hx.2.le] at hs
          exact (hx.1.trans_le hs.1).ne') continuousOn_id
    have h3 := intervalIntegral.integral_interval_add_Ioi (hint x hx.1) (hint 1 one_pos)
    have h4 : log x⁻¹ = ∫ s in x..1, s⁻¹ := by
      rw [integral_inv_of_pos hx.1 one_pos, one_div]
    have h5 : ‖∫ s in x..1, (exp (-(m ^ 2 * s)) / s - s⁻¹)‖ ≤ m ^ 2 * |1 - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hx.2.le] at hs
      have hs0 : 0 < s := hx.1.trans hs.1
      have h6 : exp (-(m ^ 2 * s)) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg m) hs0.le))
      have h7 := add_one_le_exp (-(m ^ 2 * s))
      have e : exp (-(m ^ 2 * s)) / s - s⁻¹ = (exp (-(m ^ 2 * s)) - 1) / s := by ring
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hs0, abs_of_nonpos (by linarith),
        div_le_iff₀ hs0]
      linarith
    rw [intervalIntegral.integral_sub h1 h2, ← h4, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hx.2.le)] at h5
    have h8 : chargeIntegral x m - log x⁻¹
        = ((∫ s in x..1, exp (-(m ^ 2 * s)) / s) - log x⁻¹) + C := by
      rw [hC, chargeIntegral, chargeIntegral, ← h3]
      ring
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add (h5.trans ?_) le_rfl)
    exact mul_le_of_le_one_right (sq_nonneg m) (by linarith [hx.1])
  have h0 : Tendsto (fun x => (chargeIntegral x m - log x⁻¹) / log x⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Tendsto.div_atTop (tendsto_const_nhds (x := m ^ 2 + |C|)) hlog)
    filter_upwards [Ioo_mem_nhdsGT one_pos, hlog.eventually_gt_atTop 0] with x hx hl
    rw [norm_div, Real.norm_of_nonneg hl.le]
    exact div_le_div_of_nonneg_right (hb x hx) hl.le
  have h1 := h0.add_const 1
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with x hl
  rw [sub_div, div_self hl.ne', sub_add_cancel]

/-- The Lagrangian of Heisenberg and Euler is not negative. -/
theorem heisenbergEuler_nonneg (m : ℝ) {b : ℝ} (hb : 0 < b) : 0 ≤ heisenbergEuler m b := by
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) ?_
  refine setIntegral_nonpos measurableSet_Ioi fun s (hs : 0 < s) => ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le 3)) (exp_pos _).le)
    (bracket_bounds (mul_pos hb hs)).2

/-- **Weak fields**: `L₁/b⁴ → 1/(360 π² m⁴)` with `b = eB`; with `e² = 4πα` this is
`L₁/B⁴ → 2α²/45m⁴`. -/
theorem tendsto_heisenbergEuler_div_pow_four {m : ℝ} (hm : m ≠ 0) :
    Tendsto (fun b => heisenbergEuler m b / b ^ 4) (𝓝[>] 0) (𝓝 (1 / (360 * π ^ 2 * m ^ 4))) := by
  have hlim : Tendsto (fun b => ∫ s in Ioi (0 : ℝ), (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
      * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3) / b ^ 4) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), -(1 / 45) * (s ^ 1 * exp (-(m ^ 2 * s))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => 45⁻¹ * (s * exp (-(m ^ 2 * s))))
      (Eventually.of_forall fun b => Measurable.aestronglyMeasurable (by fun_prop)) ?_
      ((integrableOn_mul_exp hm).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hb4 := pow_pos hb 4
      rw [norm_div, Real.norm_of_nonneg hb4.le, div_le_iff₀ hb4]
      exact (norm_integrand_le hb hs).trans (le_of_eq (by ring))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hbs : Tendsto (fun b : ℝ => b * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := (continuous_mul_const s).tendsto 0
          rw [zero_mul] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
          exact mul_pos hb hs
      have h := (tendsto_mul_coth_sub_div_pow_four.comp hbs).mul_const (s * exp (-(m ^ 2 * s)))
      rw [pow_one]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
      have := hb.ne'
      have := hs.ne'
      simp only [Function.comp_apply]
      field_simp
  have h := hlim.const_mul (-(8 * π ^ 2)⁻¹)
  have e : -(8 * π ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), -(1 / 45) * (s ^ 1 * exp (-(m ^ 2 * s)))
      = 1 / (360 * π ^ 2 * m ^ 4) := by
    rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg (pow_two_pos_of_ne_zero hm)]
    have := pi_ne_zero
    rw [Nat.factorial_one, Nat.cast_one]
    field_simp
    ring
  rw [e] at h
  refine h.congr fun b => ?_
  rw [heisenbergEuler, integral_div, mul_div_assoc]

end PhysicsMath.ParticlePhysics.StrongFields
