module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.FermiIntegrals
public import PhysicsMath.Mathematics.MidpointRule

/-!
# The grand potential of Landau levels in a weak field

Electrons in a field `B` have the levels `ħω(n + ½)`, `ω = eB/m*`, for the motion across the field.
Their grand potential per area is

`Ω = -T 2g ∑ₙ h F(h(n + ½))`, `h = ħω`, `F(ε) = log(1 + e^{(μ - ε)/T})`,

with `g` states per area, energy and spin state. For `h → 0` it rises by `g h² f(0)/12`,
`f(0) = 1/(1 + e^{-μ/T})`. The spins alone, with the energies `ε ± h/2`, lower it by
`g h² f(0)/4`.

## Physical assumptions
Non-interacting electrons in the plane in the grand canonical ensemble at chemical potential `μ`
and temperature `T > 0` (`k_B = 1`). The levels and their degeneracy are those of `QuantumHall/`,
and the grand potential of a level of fermions is `-T log(1 + e^{(μ-ε)/T})`.

## Main definitions
- `orbitalPotential`, `spinPotential`, `zeroFieldPotential`

## Main results
- `tendsto_orbitalPotential`, `tendsto_spinPotential`
- `abs_orbitalPotential_le`, `abs_spinPotential_le`: bounds uniform in the field

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

/-- `log(1 + e^{(μ - ε)/T})`: `-T` times it is the grand potential of one fermion level. -/
noncomputable def levelLog (μ T ε : ℝ) : ℝ := log (1 + exp ((μ - ε) / T))

/-- The grand potential per area of electrons in the levels `h(n + ½)`, `2gh` states each. -/
noncomputable def orbitalPotential (g T μ h : ℝ) : ℝ :=
  -(T * (2 * g)) * ∑' n : ℕ, h * levelLog μ T (h * (n + 1 / 2))

/-- The grand potential per area without field, with `2g` states per area and energy. -/
noncomputable def zeroFieldPotential (g T μ : ℝ) : ℝ :=
  -(T * (2 * g)) * ∫ ε in Ioi 0, levelLog μ T ε

/-- The grand potential per area of the spins alone: the energies of the two spin states are
shifted by `±h/2`. -/
noncomputable def spinPotential (g T μ h : ℝ) : ℝ :=
  -(T * g) * ((∫ ε in Ioi 0, levelLog μ T (ε + h / 2))
    + ∫ ε in Ioi 0, levelLog μ T (ε - h / 2))

variable {g T μ : ℝ}

/-- `levelLog` is not negative. -/
theorem levelLog_nonneg (μ T ε : ℝ) : 0 ≤ levelLog μ T ε :=
  log_nonneg (le_add_of_nonneg_right (exp_pos _).le)

/-- `log(1 + x) ≤ x`. -/
theorem levelLog_le (μ T ε : ℝ) : levelLog μ T ε ≤ exp ((μ - ε) / T) := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + exp ((μ - ε) / T) by positivity)
  rwa [add_sub_cancel_left] at h

/-- `levelLog` is continuous in the energy. -/
theorem continuous_levelLog (μ T : ℝ) : Continuous (levelLog μ T) := by
  refine Continuous.log (by fun_prop) fun ε => ?_
  positivity

private theorem hasDerivAt_levelLog (μ T ε : ℝ) :
    HasDerivAt (levelLog μ T) (-(fermi ((ε - μ) / T) / T)) ε := by
  have u : HasDerivAt (fun ε => (μ - ε) / T) (-1 / T) ε :=
    ((hasDerivAt_id ε).const_sub μ).div_const T
  have d := (u.exp.const_add 1).log (by positivity)
  refine d.congr_deriv ?_
  have e : exp ((ε - μ) / T) = (exp ((μ - ε) / T))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  have p := exp_pos ((μ - ε) / T)
  rw [fermi, e]
  field_simp

private theorem hasDerivAt_levelLog_deriv (μ T ε : ℝ) :
    HasDerivAt (fun ε => -(fermi ((ε - μ) / T) / T)) (fermiWeight ((ε - μ) / T) / T ^ 2) ε := by
  have u : HasDerivAt (fun ε => (ε - μ) / T) (1 / T) ε :=
    ((hasDerivAt_id ε).sub_const μ).div_const T
  refine ((((hasDerivAt_fermi _).comp ε u).div_const T).neg).congr_deriv ?_
  ring

private theorem exp_split (μ T ε : ℝ) : exp ((μ - ε) / T) = exp (μ / T) * exp (-T⁻¹ * ε) := by
  rw [← exp_add]
  congr 1
  ring

/-- The Boltzmann factor is integrable over the energies above `a`. -/
theorem integrableOn_exp_level (hT : 0 < T) (μ a : ℝ) :
    IntegrableOn (fun ε => exp ((μ - ε) / T)) (Ioi a) := by
  simp only [exp_split μ T]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hT)) a).const_mul _

/-- `∫₀^∞ e^{(μ - ε)/T} dε = T e^{μ/T}`. -/
theorem integral_exp_level (hT : 0 < T) (μ : ℝ) :
    ∫ ε in Ioi 0, exp ((μ - ε) / T) = T * exp (μ / T) := by
  simp only [exp_split μ T]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hT)), mul_zero,
    exp_zero, neg_div_neg_eq, one_div, inv_inv, mul_comm]

private theorem integrableOn_levelLog (hT : 0 < T) (μ a : ℝ) :
    IntegrableOn (levelLog μ T) (Ioi a) := by
  refine Integrable.mono' (integrableOn_exp_level hT μ a)
    (continuous_levelLog μ T).aestronglyMeasurable (ae_of_all _ fun ε => ?_)
  rw [Real.norm_of_nonneg (levelLog_nonneg _ _ _)]
  exact levelLog_le _ _ _

private theorem fermiWeight_level_le (μ T ε : ℝ) :
    fermiWeight ((ε - μ) / T) ≤ exp ((μ - ε) / T) := by
  refine (fermiWeight_le_exp_neg_abs _).trans (exp_le_exp.2 ?_)
  have e : (μ - ε) / T = -((ε - μ) / T) := by ring
  rw [e]
  exact neg_le_neg (le_abs_self _)

private theorem continuous_levelLog_second (μ T : ℝ) :
    Continuous fun ε => fermiWeight ((ε - μ) / T) / T ^ 2 :=
  (continuous_fermiWeight.comp (by fun_prop)).div_const _

private theorem integrableOn_levelLog_second (hT : 0 < T) (μ : ℝ) :
    IntegrableOn (fun ε => fermiWeight ((ε - μ) / T) / T ^ 2) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_level hT μ 0).div_const (T ^ 2))
    (continuous_levelLog_second μ T).aestronglyMeasurable (ae_of_all _ fun ε => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (fermiWeight_pos _).le (sq_nonneg T))]
  exact div_le_div_of_nonneg_right (fermiWeight_level_le _ _ _) (sq_nonneg T)

/-! ### The expansion in the field -/

/-- **The orbital motion raises the grand potential** by `g h² f(0)/12`. -/
theorem tendsto_orbitalPotential (hT : 0 < T) (g μ : ℝ) :
    Tendsto (fun h => (orbitalPotential g T μ h - zeroFieldPotential g T μ) / h ^ 2)
      (𝓝[>] 0) (𝓝 (g * fermi (-μ / T) / 12)) := by
  have l := (tendsto_tsum_midpoints_sub_integral_div (hasDerivAt_levelLog μ T)
    (hasDerivAt_levelLog_deriv μ T) (continuous_levelLog_second μ T)
    (integrableOn_levelLog hT μ 0) (integrableOn_levelLog_second hT μ)).const_mul
    (-(T * (2 * g)))
  have v : -(T * (2 * g)) * (-(fermi ((0 - μ) / T) / T) / 24) = g * fermi (-μ / T) / 12 := by
    rw [zero_sub]
    field_simp
    ring
  rw [v] at l
  refine l.congr fun h => ?_
  rw [orbitalPotential, zeroFieldPotential, ← mul_sub, mul_div_assoc]

/-- The bound of the orbital term, uniform in the field. -/
theorem abs_orbitalPotential_le (hg : 0 ≤ g) (hT : 0 < T) (μ : ℝ) {h : ℝ} (hh : 0 < h) :
    |(orbitalPotential g T μ h - zeroFieldPotential g T μ) / h ^ 2| ≤ g / 4 * exp (μ / T) := by
  have le := abs_tsum_midpoints_sub_integral_le hh (hasDerivAt_levelLog μ T)
    (hasDerivAt_levelLog_deriv μ T) (continuous_levelLog_second μ T)
    (integrableOn_levelLog hT μ 0) (integrableOn_levelLog_second hT μ)
  have second : ∫ ε in Ioi 0, |fermiWeight ((ε - μ) / T) / T ^ 2| ≤ exp (μ / T) / T := by
    have e : exp (μ / T) / T = ∫ ε in Ioi 0, exp ((μ - ε) / T) / T ^ 2 := by
      rw [integral_div, integral_exp_level hT]
      field_simp
    rw [e]
    refine integral_mono (integrableOn_levelLog_second hT μ).abs
      ((integrableOn_exp_level hT μ 0).div_const _) fun ε => ?_
    dsimp only
    rw [abs_of_nonneg (div_nonneg (fermiWeight_pos _).le (sq_nonneg T))]
    exact div_le_div_of_nonneg_right (fermiWeight_level_le _ _ _) (sq_nonneg T)
  have c : 0 ≤ T * (2 * g) := by positivity
  rw [orbitalPotential, zeroFieldPotential, ← mul_sub, abs_div, abs_of_nonneg (sq_nonneg h),
    div_le_iff₀ (pow_pos hh 2), abs_mul, abs_neg, abs_of_nonneg c]
  refine (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left second
    (by positivity))) c).trans_eq ?_
  field_simp
  ring

/-- The shift of the two spin states, as an integral over `[0, h/2]`. -/
private theorem spinPotential_sub (hT : 0 < T) (g μ h : ℝ) :
    spinPotential g T μ h - zeroFieldPotential g T μ
      = -(T * g) * ∫ x in (0 : ℝ)..h / 2, (levelLog μ T (-x) - levelLog μ T x) := by
  have shift : ∀ a : ℝ, ∫ ε in Ioi 0, levelLog μ T (ε + a)
      = (∫ ε in Ioi 0, levelLog μ T ε) - ∫ x in (0 : ℝ)..a, levelLog μ T x := by
    intro a
    have s : ∫ ε in Ioi 0, levelLog μ T (ε + a) = ∫ ε in Ioi a, levelLog μ T ε := by
      have m := (measurePreserving_add_right volume a).setIntegral_preimage_emb
        (MeasurableEquiv.addRight a).measurableEmbedding (levelLog μ T) (Ioi a)
      have p : (fun x => x + a) ⁻¹' Ioi a = Ioi 0 := by
        rw [preimage_add_const_Ioi, sub_self]
      rwa [p] at m
    have t := intervalIntegral.integral_interval_add_Ioi' (b := a)
      ((continuous_levelLog μ T).intervalIntegrable (μ := volume) 0 a)
      (integrableOn_levelLog hT μ a)
    rw [s, ← t, add_sub_cancel_left]
  have neg : ∫ x in (0 : ℝ)..-(h / 2), levelLog μ T x
      = -∫ x in (0 : ℝ)..h / 2, levelLog μ T (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have c : Continuous fun x => levelLog μ T (-x) := (continuous_levelLog μ T).comp continuous_neg
  simp only [spinPotential, zeroFieldPotential, sub_eq_add_neg _ (h / 2)]
  rw [shift, shift, neg, intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    ((continuous_levelLog μ T).intervalIntegrable _ _)]
  ring

/-- **The spins lower the grand potential** by `g h² f(0)/4`. -/
theorem tendsto_spinPotential (hT : 0 < T) (g μ : ℝ) :
    Tendsto (fun h => (spinPotential g T μ h - zeroFieldPotential g T μ) / h ^ 2)
      (𝓝[>] 0) (𝓝 (-(g * fermi (-μ / T) / 4))) := by
  set D := fun x => levelLog μ T (-x) - levelLog μ T x with hD
  set G := fun a => ∫ x in (0 : ℝ)..a, D x with hG
  have cD : Continuous D :=
    ((continuous_levelLog μ T).comp continuous_neg).sub (continuous_levelLog μ T)
  have dG : ∀ a, HasDerivAt G (D a) a := fun a => (cD.integral_hasStrictDerivAt 0 a).hasDerivAt
  have dD : HasDerivAt D (2 * (fermi (-μ / T) / T)) 0 := by
    have p := hasDerivAt_levelLog μ T 0
    have q : HasDerivAt (levelLog μ T) (-(fermi ((0 - μ) / T) / T)) (-0) := by rwa [neg_zero]
    refine ((q.comp 0 (hasDerivAt_neg (0 : ℝ))).sub p).congr_deriv ?_
    rw [zero_sub]
    ring
  have ratio : Tendsto (fun a => D a / (2 * a)) (𝓝[>] 0) (𝓝 (fermi (-μ / T) / T)) := by
    have s := dD.tendsto_slope_zero_right.div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at s
    refine s.congr fun a => ?_
    have z : D 0 = 0 := by rw [hD]; simp only [neg_zero, sub_self]
    rw [zero_add, z, sub_zero, smul_eq_mul]
    ring
  have zero : ∀ F : ℝ → ℝ, Continuous F → F 0 = 0 → Tendsto F (𝓝[>] 0) (𝓝 0) := by
    intro F hF h0
    have := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at this
  have lim : Tendsto (fun a => G a / a ^ 2) (𝓝[>] 0) (𝓝 (fermi (-μ / T) / T)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := D) (g' := fun a => 2 * a)
      (Eventually.of_forall dG)
      (Eventually.of_forall fun a => (hasDerivAt_pow 2 a).congr_deriv (by push_cast; ring))
      (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => (mul_pos two_pos ha).ne')
      (zero G (continuous_iff_continuousAt.2 fun a => (dG a).continuousAt)
        intervalIntegral.integral_same)
      (zero _ (continuous_pow 2) (zero_pow two_ne_zero)) ratio
  have half : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) =>
      mem_Ioi.2 (half_pos hh)⟩
    have c : Continuous fun h : ℝ => h / 2 := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_div] at this
  have l := (lim.comp half).const_mul (-(T * g) / 4)
  have v : -(T * g) / 4 * (fermi (-μ / T) / T) = -(g * fermi (-μ / T) / 4) := by
    field_simp
  rw [v] at l
  refine l.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => ?_)
  beta_reduce
  rw [spinPotential_sub hT, Function.comp_apply]
  have := hh.ne'
  simp only [hG, hD]
  field_simp
  ring

/-- The bound of the spin term, uniform for `h ≤ 1`. -/
theorem abs_spinPotential_le (hg : 0 ≤ g) (hT : 0 < T) (μ : ℝ) {h : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) :
    |(spinPotential g T μ h - zeroFieldPotential g T μ) / h ^ 2|
      ≤ g / 4 * exp (1 / (2 * T)) * exp (μ / T) := by
  set M := exp ((μ + 1 / 2) / T) / T with hM
  have M0 : 0 ≤ M := by positivity
  have slope : ∀ t ∈ Icc (-(h / 2)) (h / 2), ‖-(fermi ((t - μ) / T) / T)‖ ≤ M := by
    intro t ht
    rw [norm_neg, Real.norm_of_nonneg (div_nonneg (fermi_pos _).le hT.le), hM]
    refine div_le_div_of_nonneg_right ((fermi_le_exp_neg _).trans (exp_le_exp.2 ?_)) hT.le
    have e : -((t - μ) / T) = (μ - t) / T := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [ht.1]) hT.le
  have c : 0 ≤ T * g := mul_nonneg hT.le hg
  rw [spinPotential_sub hT, abs_div, abs_of_nonneg (sq_nonneg h), div_le_iff₀ (pow_pos hh 2),
    abs_mul, abs_neg, abs_of_nonneg c]
  have e : exp ((μ + 1 / 2) / T) = exp (1 / (2 * T)) * exp (μ / T) := by
    rw [← exp_add]
    congr 1
    ring
  -- the difference of the values at `±x` is at most `2Mx`
  have sharp : ‖∫ x in (0 : ℝ)..h / 2, (levelLog μ T (-x) - levelLog μ T x)‖
      ≤ ∫ x in (0 : ℝ)..h / 2, 2 * M * x := by
    refine intervalIntegral.norm_integral_le_of_norm_le (half_pos hh).le
      (ae_of_all _ fun x hx => ?_)
      ((by fun_prop : Continuous fun x => 2 * M * x).intervalIntegrable _ _)
    have m := (convex_Icc (-(h / 2)) (h / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hasDerivAt_levelLog μ T t).hasDerivWithinAt) slope
      (x := x) (y := -x) ⟨by linarith [hx.1], hx.2⟩ ⟨neg_le_neg hx.2, by linarith [hx.1]⟩
    have e : -x - x = -(2 * x) := by ring
    rw [e, norm_neg, Real.norm_of_nonneg (show 0 ≤ 2 * x by linarith [hx.1])] at m
    exact m.trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul, integral_id, Real.norm_eq_abs] at sharp
  refine (mul_le_mul_of_nonneg_left sharp c).trans ?_
  have w : T * g * (2 * M * (((h / 2) ^ 2 - 0 ^ 2) / 2))
      = g / 4 * exp (1 / (2 * T)) * exp (μ / T) * h ^ 2 := by
    rw [hM, e]
    field_simp
    ring
  rw [w]

end PhysicsMath.CondensedMatter.OrbitalMagnetism
