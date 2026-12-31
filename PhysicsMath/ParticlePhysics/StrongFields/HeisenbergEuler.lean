module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.CothBounds
public import PhysicsMath.Mathematics.PowerExponentialIntegrals

/-!
# The energy of the filled Dirac sea in a magnetic field (Heisenberg and Euler)

An electron in a constant magnetic field `B` has the Landau levels `√(m² + p² + 2neB)`, simple
for `n = 0` and double for `n ≥ 1`, with `eB/2π` states per area. The energy of the filled sea,
with the roots cut off at proper times `s ≥ ε`, is

`(1/8π²) ∫_ε^∞ ds s⁻³ e^(-m²s) (eBs) coth(eBs)`,

and `-` this is the effective Lagrangian. After the subtraction of the energy without field and of
the term `∝ B²`, which only changes the charge, the limit `ε → 0` is

`L₁(B) = -(1/8π²) ∫₀^∞ ds s⁻³ e^(-m²s) [(eBs) coth(eBs) - 1 - (eBs)²/3]`.

It is not negative and `L₁/B⁴ → e⁴/(360 π² m⁴) = 2α²/45m⁴` for weak fields.

## Physical assumptions
Inputs that describe a system: the Landau levels of a free Dirac particle and their degeneracy
(not derived here), the energy of the vacuum as minus the sum of the energies of the filled
negative levels, and the way of cutting off: `√A` is replaced by
`-(1/2√π) ∫_ε^∞ s^(-3/2) e^(-As) ds`, which differs from `√A` by a constant that does not
depend on `A`, in the limit (`tendsto_cutoffRoot_sub`). Weak slowly varying fields, one loop, no
photons exchanged. Heaviside–Lorentz units with `ħ = c = 1`.

## Main definitions
- `cutoffRoot`, `landauDegeneracy`, `filledSeaEnergy`, `freeSeaEnergy`
- `chargeIntegral`, `heisenbergEuler`

## Main results
- `tendsto_cutoffRoot_sub`
- `filledSeaEnergy_eq`, `freeSeaEnergy_eq`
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

/-- The root `√A` cut off at proper times `ε`: `-(1/2√π) ∫_ε^∞ s^(-3/2) e^(-As) ds`. -/
noncomputable def cutoffRoot (ε A : ℝ) : ℝ :=
  -(2 * √π)⁻¹ * ∫ s in Ioi ε, (s * √s)⁻¹ * exp (-(A * s))

/-- The number of spin states of the Landau level `n`. -/
def landauDegeneracy (n : ℕ) : ℝ := if n = 0 then 1 else 2

/-- **The energy per volume of the filled sea** in the field `B`, with `b = eB`: `eB/2π` states
per area, momenta `p` along the field with the measure `dp/2π`, and the energies of the Landau
levels with the negative sign. -/
noncomputable def filledSeaEnergy (ε m b : ℝ) : ℝ :=
  -(b / (2 * π) * ∑' n : ℕ, landauDegeneracy n
    * ((2 * π)⁻¹ * ∫ p : ℝ, cutoffRoot ε (m ^ 2 + 2 * n * b + p ^ 2)))

/-- **The energy per volume of the filled sea without field**: two spin states for each
momentum. -/
noncomputable def freeSeaEnergy (ε m : ℝ) : ℝ :=
  -(2 * (((2 * π) ^ 3)⁻¹ * ∫ p : Fin 3 → ℝ, cutoffRoot ε (m ^ 2 + ∑ i, p i ^ 2)))

/-- `∫_ε^∞ e^(-m²s) ds/s`, the integral in the change of the charge. -/
noncomputable def chargeIntegral (ε m : ℝ) : ℝ := ∫ s in Ioi ε, exp (-(m ^ 2 * s)) / s

/-- **The Lagrangian of Heisenberg and Euler** for a magnetic field, with `b = eB`. -/
noncomputable def heisenbergEuler (m b : ℝ) : ℝ :=
  -(8 * π ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
    * (b * s * (cosh (b * s) / sinh (b * s)) - 1 - (b * s) ^ 2 / 3)

/-! ### Integrals over the proper time -/

private theorem inv_mul_sqrt_eq {s : ℝ} (hs : 0 < s) : (s * √s)⁻¹ = s ^ (-(3 / 2) : ℝ) := by
  rw [rpow_neg hs.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hs, rpow_one,
    ← sqrt_eq_rpow]

private theorem integrableOn_inv_mul_sqrt {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ => (s * √s)⁻¹) (Ioi ε) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hε).congr_fun
    (fun s hs => (inv_mul_sqrt_eq (hε.trans hs)).symm) measurableSet_Ioi

/-- A function that is continuous away from `0` and bounded by `C s^(-r)` there. -/
private theorem integrableOn_exp_div_pow {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 ≤ A) {k : ℕ}
    (hk : 2 ≤ k) : IntegrableOn (fun s : ℝ => (s ^ k)⁻¹ * exp (-(A * s))) (Ioi ε) := by
  have h : IntegrableOn (fun s : ℝ => s ^ (-(k : ℝ))) (Ioi ε) := by
    refine integrableOn_Ioi_rpow_of_lt (neg_lt_neg ?_) hε
    exact_mod_cast hk
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
  have hs0 : 0 < s := hε.trans hs
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hs0.le _)) (exp_pos _).le),
    rpow_neg hs0.le, rpow_natCast]
  exact mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg hs0.le _))
    (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA hs0.le)))

private theorem integrableOn_root {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 ≤ A) :
    IntegrableOn (fun s : ℝ => (s * √s)⁻¹ * exp (-(A * s))) (Ioi ε) := by
  refine (integrableOn_inv_mul_sqrt hε).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
  have hs0 : 0 < s := hε.trans hs
  have h0 : 0 ≤ (s * √s)⁻¹ := inv_nonneg.2 (mul_nonneg hs0.le (sqrt_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
  exact mul_le_of_le_one_right h0 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA hs0.le)))

/-- **The cut-off root is a cut-off of the root**: the difference to its value at `A = 0` tends
to `√A`. -/
theorem tendsto_cutoffRoot_sub {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ε => cutoffRoot ε A - cutoffRoot ε 0) (𝓝[>] 0) (𝓝 √A) := by
  have hgi : IntegrableOn (fun s : ℝ => (√s)⁻¹ * exp (-(A * s))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := A)
      (by norm_num) one_pos hA
    refine h.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
    simp only [rpow_one, neg_mul, rpow_neg hs.le, ← sqrt_eq_rpow]
  have hgv : ∫ s in Ioi (0 : ℝ), (√s)⁻¹ * exp (-(A * s)) = √π / √A := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := A) (by norm_num) hA
    have h0 : (1 / A) ^ (1 / 2 : ℝ) = (√A)⁻¹ := by rw [← sqrt_eq_rpow, one_div, sqrt_inv]
    rw [Gamma_one_half_eq, h0] at h
    rw [show √π / √A = (√A)⁻¹ * √π by ring, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, rpow_neg hs.le, ← sqrt_eq_rpow]
  -- integration by parts
  have hparts : ∀ ε, 0 < ε → cutoffRoot ε A - cutoffRoot ε 0
      = (√π)⁻¹ * ((1 - exp (-(A * ε))) / √ε
        + A * ∫ s in Ioi ε, (√s)⁻¹ * exp (-(A * s))) := by
    intro ε hε
    have h1 := integrableOn_root hε hA.le
    have h2 := integrableOn_inv_mul_sqrt hε
    have h3 := hgi.mono_set (Ioi_subset_Ioi hε.le)
    have hF : ∀ s ∈ Ici ε, HasDerivAt (fun s => -(2 * ((1 - exp (-(A * s))) / √s)))
        (((s * √s)⁻¹ - (s * √s)⁻¹ * exp (-(A * s))) - 2 * A * ((√s)⁻¹ * exp (-(A * s)))) s := by
      intro s hs
      have hs0 : 0 < s := hε.trans_le hs
      have h := (((((hasDerivAt_id s).const_mul A).neg.exp).const_sub 1).div
        (Real.hasDerivAt_sqrt hs0.ne') (sqrt_pos.2 hs0).ne').const_mul 2 |>.neg
      refine h.congr_deriv ?_
      have h4 := (sqrt_pos.2 hs0).ne'
      have h5 : √s ^ 2 = s := sq_sqrt hs0.le
      simp only [id_eq, Pi.neg_apply, mul_one]
      generalize √s = r at h4 h5 ⊢
      subst h5
      field_simp
      ring
    have hlim : Tendsto (fun s => -(2 * ((1 - exp (-(A * s))) / √s))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun s : ℝ => 1 - exp (-(A * s))) atTop (𝓝 (1 - 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hA)).const_sub 1
      have h5 := ((h4.div_atTop tendsto_sqrt_atTop).const_mul 2).neg
      rwa [mul_zero, neg_zero] at h5
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF
      ((h2.sub h1).sub (h3.const_mul (2 * A))) hlim
    rw [integral_sub, integral_sub h2 h1, integral_const_mul] at h
    rotate_left
    · exact h2.sub h1
    · exact h3.const_mul (2 * A)
    have h0 : cutoffRoot ε 0 = -(2 * √π)⁻¹ * ∫ s in Ioi ε, (s * √s)⁻¹ := by
      simp [cutoffRoot]
    rw [h0, cutoffRoot]
    have h6 : (√π)⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 pi_pos).ne'
    linear_combination ((2 : ℝ) * √π)⁻¹ * h
  have hlim : Tendsto (fun ε => (√π)⁻¹ * ((1 - exp (-(A * ε))) / √ε
      + A * ∫ s in Ioi ε, (√s)⁻¹ * exp (-(A * s)))) (𝓝[>] 0)
      (𝓝 ((√π)⁻¹ * (0 + A * (√π / √A)))) := by
    refine Tendsto.const_mul _ (Tendsto.add ?_ (Tendsto.const_mul _ ?_))
    · have hsq : Tendsto (fun ε : ℝ => A * √ε) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuous_sqrt.tendsto 0).const_mul A
        rw [sqrt_zero, mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hsq
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
          (sqrt_nonneg _)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [div_le_iff₀ (sqrt_pos.2 hε), mul_assoc, mul_self_sqrt hε.le]
        have h := add_one_le_exp (-(A * ε))
        linarith
    · rw [← hgv]
      have h1 : Tendsto (fun ε => ∫ s in Ioi ε, (√s)⁻¹ * exp (-(A * s))) (𝓝[≥] 0)
          (𝓝 (∫ s in Ioi (0 : ℝ), (√s)⁻¹ * exp (-(A * s)))) :=
        hgi.continuousWithinAt_Ici_primitive_Ioi
      exact h1.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have e : (√π)⁻¹ * (0 + A * (√π / √A)) = √A := by
    have h1 := (sqrt_pos.2 pi_pos).ne'
    have h2 := (sqrt_pos.2 hA).ne'
    have h3 : √A ^ 2 = A := sq_sqrt hA.le
    rw [zero_add]
    field_simp
    rw [h3]
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hparts ε hε).symm

/-! ### The sum over the momenta -/

/-- The integral of a cut-off root over momenta whose Gaussian integral is `c(s)`. -/
private theorem integral_cutoffRoot_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {ε M : ℝ} (hε : 0 < ε) {q : X → ℝ} (hq : Measurable q) {c : ℝ → ℝ}
    (hi : ∀ s, 0 < s → Integrable (fun a => exp (-(q a * s))) μ)
    (hv : ∀ s, 0 < s → ∫ a, exp (-(q a * s)) ∂μ = c s)
    (hc : IntegrableOn (fun s => (s * √s)⁻¹ * exp (-(M * s)) * c s) (Ioi ε)) :
    ∫ a, cutoffRoot ε (M + q a) ∂μ
      = -(2 * √π)⁻¹ * ∫ s in Ioi ε, (s * √s)⁻¹ * exp (-(M * s)) * c s := by
  set F : X → ℝ → ℝ := fun a s => (s * √s)⁻¹ * exp (-((M + q a) * s)) with hF
  have hsplit : ∀ a s, F a s = (s * √s)⁻¹ * exp (-(M * s)) * exp (-(q a * s)) := by
    intro a s
    rw [hF, mul_assoc, ← exp_add]
    ring_nf
  have hinner : ∀ s, 0 < s → ∫ a, F a s ∂μ = (s * √s)⁻¹ * exp (-(M * s)) * c s := by
    intro s hs
    simp only [hsplit]
    rw [integral_const_mul, hv s hs]
  have hint : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi ε))) := by
    have hm : Measurable (Function.uncurry F) := by
      rw [hF]
      fun_prop
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
      simp only [Function.uncurry, hsplit]
      exact (hi s (hε.trans hs)).const_mul _
    · refine hc.congr_fun (fun s (hs : ε < s) => ?_) measurableSet_Ioi
      have hs0 : 0 < s := hε.trans hs
      have h0 : ∀ a, ‖Function.uncurry F (a, s)‖ = F a s := fun a =>
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg hs0.le (sqrt_nonneg _)))
          (exp_pos _).le)
      simp only [h0]
      exact (hinner s hs0).symm
  have e : ∀ a, cutoffRoot ε (M + q a) = -(2 * √π)⁻¹ * ∫ s in Ioi ε, F a s := fun a => rfl
  simp only [e]
  rw [integral_const_mul, integral_integral_swap hint]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : ε < s) => hinner s (hε.trans hs)

private theorem integral_exp_neg_sq_mul (s : ℝ) :
    ∫ p : ℝ, exp (-(p ^ 2 * s)) = √π / √s := by
  have h := integral_gaussian s
  rw [sqrt_div pi_pos.le] at h
  rw [← h]
  congr 1
  funext p
  ring_nf

private theorem integrable_exp_neg_sq_mul {s : ℝ} (hs : 0 < s) :
    Integrable fun p : ℝ => exp (-(p ^ 2 * s)) := by
  refine (integrable_exp_neg_mul_sq hs).congr (Eventually.of_forall fun p => ?_)
  ring_nf

/-- The momenta along the field. -/
private theorem integral_cutoffRoot_line {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∫ p : ℝ, cutoffRoot ε (M + p ^ 2)
      = -(1 / 2) * ∫ s in Ioi ε, (s ^ 2)⁻¹ * exp (-(M * s)) := by
  have e : ∀ s ∈ Ioi ε, (s * √s)⁻¹ * exp (-(M * s)) * (√π / √s)
      = √π * ((s ^ 2)⁻¹ * exp (-(M * s))) := by
    intro s (hs : ε < s)
    have hs0 : 0 < s := hε.trans hs
    have h1 := (sqrt_pos.2 hs0).ne'
    have h2 : √s * √s = s := mul_self_sqrt hs0.le
    have h3 : (s * √s)⁻¹ * (√s)⁻¹ = (s ^ 2)⁻¹ := by
      rw [← mul_inv, mul_assoc, h2, sq]
    rw [← h3]
    ring
  have hc : IntegrableOn (fun s => (s * √s)⁻¹ * exp (-(M * s)) * (√π / √s)) (Ioi ε) :=
    IntegrableOn.congr_fun ((integrableOn_exp_div_pow hε hM le_rfl).const_mul √π)
      (fun s hs => (e s hs).symm) measurableSet_Ioi
  rw [integral_cutoffRoot_add hε (q := fun p : ℝ => p ^ 2) (by fun_prop)
    (fun s hs => integrable_exp_neg_sq_mul hs) (fun s _ => integral_exp_neg_sq_mul s) hc,
    setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  have := (sqrt_pos.2 pi_pos).ne'
  rw [← mul_assoc]
  congr 1
  field_simp

/-- **The energy of the sea without field** is `(1/8π²) ∫_ε^∞ ds s⁻³ e^(-m²s)`. -/
theorem freeSeaEnergy_eq {ε : ℝ} (hε : 0 < ε) (m : ℝ) :
    freeSeaEnergy ε m
      = (8 * π ^ 2)⁻¹ * ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s)) := by
  have hprod : ∀ (s : ℝ) (p : Fin 3 → ℝ), exp (-((∑ i, p i ^ 2) * s))
      = ∏ i, exp (-(p i ^ 2 * s)) := by
    intro s p
    rw [← exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]
  have hi : ∀ s : ℝ, 0 < s → Integrable fun p : Fin 3 → ℝ => exp (-((∑ i, p i ^ 2) * s)) := by
    intro s hs
    simp only [hprod]
    exact Integrable.fintype_prod (f := fun _ : Fin 3 => fun p : ℝ => exp (-(p ^ 2 * s)))
      fun _ => integrable_exp_neg_sq_mul hs
  have hv : ∀ s : ℝ, 0 < s → ∫ p : Fin 3 → ℝ, exp (-((∑ i, p i ^ 2) * s))
      = (√π / √s) ^ 3 := by
    intro s _
    simp only [hprod]
    rw [integral_fintype_prod_volume_eq_pow (ι := Fin 3) (fun p : ℝ => exp (-(p ^ 2 * s))),
      integral_exp_neg_sq_mul, Fintype.card_fin]
  have e : ∀ s ∈ Ioi ε, (s * √s)⁻¹ * exp (-(m ^ 2 * s)) * (√π / √s) ^ 3
      = √π ^ 3 * ((s ^ 3)⁻¹ * exp (-(m ^ 2 * s))) := by
    intro s (hs : ε < s)
    have hs0 : 0 < s := hε.trans hs
    have h1 := (sqrt_pos.2 hs0).ne'
    have h2 : √s ^ 2 = s := sq_sqrt hs0.le
    have h3 : (s * √s)⁻¹ * (√s ^ 3)⁻¹ = (s ^ 3)⁻¹ := by
      rw [← mul_inv, mul_assoc, ← pow_succ', show √s ^ (3 + 1) = (√s ^ 2) ^ 2 by ring, h2,
        ← pow_succ']
    rw [← h3]
    ring
  have hc : IntegrableOn (fun s => (s * √s)⁻¹ * exp (-(m ^ 2 * s)) * (√π / √s) ^ 3) (Ioi ε) :=
    IntegrableOn.congr_fun ((integrableOn_exp_div_pow hε (sq_nonneg m)
      (by norm_num : 2 ≤ 3)).const_mul (√π ^ 3)) (fun s hs => (e s hs).symm) measurableSet_Ioi
  rw [freeSeaEnergy, integral_cutoffRoot_add hε (q := fun p : Fin 3 → ℝ => ∑ i, p i ^ 2)
    (by fun_prop) hi hv hc, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  have h1 := (sqrt_pos.2 pi_pos).ne'
  have h2 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have h3 : √π ^ 3 = π * √π := by rw [pow_succ, h2]
  rw [h3]
  have := pi_ne_zero
  generalize (∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))) = I
  field_simp
  ring

/-- `∑ g_n e^(-2ny) = coth y`. -/
private theorem hasSum_landauDegeneracy {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => landauDegeneracy n * exp (-(2 * y)) ^ n) (cosh y / sinh y) := by
  set x := exp (-(2 * y)) with hx
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx1 : x < 1 := exp_lt_one_iff.2 (by linarith)
  have h := ((hasSum_geometric_of_lt_one hx0 hx1).mul_left 2).sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have e : (fun n : ℕ => 2 * x ^ n - if n = 0 then 1 else 0)
      = fun n => landauDegeneracy n * x ^ n := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num [landauDegeneracy]
    · simp [landauDegeneracy, hn]
  rw [e] at h
  have e2 : 2 * (1 - x)⁻¹ - 1 = cosh y / sinh y := by
    have h1 : (1 - x) ≠ 0 := (sub_pos.2 hx1).ne'
    have h2 : sinh y ≠ 0 := (sinh_pos_iff.2 hy).ne'
    have h3 : x = exp (-y) * exp (-y) := by
      rw [hx, ← exp_add]
      ring_nf
    have h4 : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [eq_div_iff h2]
    field_simp
    rw [sinh_eq, cosh_eq, h3]
    linear_combination exp (-y) * h4
  rwa [e2] at h

/-- **The energy of the filled sea** in a magnetic field `b = eB > 0`:
`(1/8π²) ∫_ε^∞ ds s⁻³ e^(-m²s) (bs) coth(bs)`. -/
theorem filledSeaEnergy_eq {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (m : ℝ) :
    filledSeaEnergy ε m b
      = (8 * π ^ 2)⁻¹ * ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
        * (b * s * (cosh (b * s) / sinh (b * s))) := by
  set f : ℕ → ℝ → ℝ := fun n s => landauDegeneracy n
    * ((s ^ 2)⁻¹ * exp (-((m ^ 2 + 2 * n * b) * s))) with hf
  have hM : ∀ n : ℕ, 0 ≤ m ^ 2 + 2 * n * b := fun n => by
    have := sq_nonneg m
    have : 0 ≤ 2 * (n : ℝ) * b := by positivity
    linarith
  have hfi : ∀ n, IntegrableOn (f n) (Ioi ε) := fun n =>
    (integrableOn_exp_div_pow hε (hM n) le_rfl).const_mul _
  have hg0 : ∀ n, 0 ≤ landauDegeneracy n ∧ landauDegeneracy n ≤ 2 := fun n => by
    unfold landauDegeneracy
    split <;> norm_num
  have hf0 : ∀ n s, 0 ≤ f n s := fun n s =>
    mul_nonneg (hg0 n).1 (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (exp_pos _).le)
  have hsum : Summable fun n => ∫ s in Ioi ε, ‖f n s‖ := by
    set C := ∫ s in Ioi ε, (s ^ 2)⁻¹ * exp (-(m ^ 2 * s)) with hC
    have hgeo : Summable fun n : ℕ => 2 * C * exp (-(2 * b * ε)) ^ n :=
      (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2
        (neg_neg_of_pos (by positivity)))).mul_left _
    refine hgeo.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) fun n => ?_
    have h1 : ∫ s in Ioi ε, ‖f n s‖
        ≤ ∫ s in Ioi ε, 2 * exp (-(2 * b * ε)) ^ n * ((s ^ 2)⁻¹ * exp (-(m ^ 2 * s))) := by
      refine setIntegral_mono_on (hfi n).norm
        ((integrableOn_exp_div_pow hε (sq_nonneg m) le_rfl).const_mul _) measurableSet_Ioi
        fun s (hs : ε < s) => ?_
      rw [Real.norm_of_nonneg (hf0 n s), hf]
      have h2 : exp (-((m ^ 2 + 2 * n * b) * s))
          ≤ exp (-(2 * b * ε)) ^ n * exp (-(m ^ 2 * s)) := by
        rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
        have : 0 ≤ (n : ℝ) * b := by positivity
        have h3 := mul_le_mul_of_nonneg_left hs.le this
        linarith
      have h4 : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      refine (mul_le_mul (hg0 n).2 (mul_le_mul_of_nonneg_left h2 h4)
        (mul_nonneg h4 (exp_pos _).le) zero_le_two).trans (le_of_eq ?_)
      ring
    rw [integral_const_mul, ← hC] at h1
    linarith
  have hswap := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi ε)) hfi hsum
  have hsumf : ∀ s ∈ Ioi ε, ∑' n, f n s
      = (s ^ 2)⁻¹ * exp (-(m ^ 2 * s)) * (cosh (b * s) / sinh (b * s)) := by
    intro s (hs : ε < s)
    have hs0 : 0 < s := hε.trans hs
    refine HasSum.tsum_eq ?_
    have h := (hasSum_landauDegeneracy (mul_pos hb hs0)).mul_left
      ((s ^ 2)⁻¹ * exp (-(m ^ 2 * s)))
    refine h.congr_fun fun n => ?_
    have h2 : exp (-((m ^ 2 + 2 * n * b) * s))
        = exp (-(m ^ 2 * s)) * exp (-(2 * (b * s))) ^ n := by
      rw [← exp_natCast_mul, ← exp_add]
      ring_nf
    simp only [hf, h2]
    ring
  have hterm : ∀ n : ℕ, landauDegeneracy n
      * ((2 * π)⁻¹ * ∫ p : ℝ, cutoffRoot ε (m ^ 2 + 2 * n * b + p ^ 2))
        = -(4 * π)⁻¹ * ∫ s in Ioi ε, f n s := by
    intro n
    rw [integral_cutoffRoot_line hε (hM n), hf]
    simp only [integral_const_mul]
    ring
  rw [filledSeaEnergy]
  simp only [hterm]
  rw [tsum_mul_left, hswap, setIntegral_congr_fun measurableSet_Ioi hsumf]
  have e : ∫ s in Ioi ε, (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
        * (b * s * (cosh (b * s) / sinh (b * s)))
      = b * ∫ s in Ioi ε, (s ^ 2)⁻¹ * exp (-(m ^ 2 * s)) * (cosh (b * s) / sinh (b * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : ε < s) => ?_
    have := (hε.trans hs).ne'
    field_simp
  rw [e]
  have := pi_ne_zero
  generalize (∫ s in Ioi ε, (s ^ 2)⁻¹ * exp (-(m ^ 2 * s))
    * (cosh (b * s) / sinh (b * s))) = I
  field_simp
  ring

/-! ### The renormalized Lagrangian -/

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
