module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# The spectrum of the electrons in beta decay

The nucleus is infinitely heavy, so it takes the momentum without energy, and the released energy
`Δ` (with the rest energy of the electron) is shared by the electron and the antineutrino. With a
constant matrix element the golden rule says that the rate is proportional to the number of final
states per released energy, that is, to the derivative with respect to `Δ` of the volume of the
momenta `(p, q)` with `E_e(p) + E_ν(q) ≤ Δ`. For electrons with an energy in the set `S` this is

`16π² ∫_S p E (Δ - E) √((Δ - E)² - m_ν²) dE`,

for a massless neutrino `16π² ∫_S p E (Δ - E)² dE` (Fermi).

Units with `ħ = c = 1`.

## Physical assumptions
- Fermi's golden rule with a matrix element that does not depend on the momenta: the rate is
  proportional to the density of final states. This is an **input**.
- The relativistic energies of the electron and the antineutrino, and an infinitely heavy nucleus.
  The Coulomb field of the nucleus is left out.

## Main definitions
- `betaStates me mν S Δ`: the volume of the momenta with total energy at most `Δ`
- `betaSpectrum me mν Δ E`
- `fermiRate w₀ = ∫₁^{w₀} √(w² - 1) w (w₀ - w)² dw`

## Main results
- `betaStates_eq`, `hasDerivAt_betaStates`: the spectrum
- `betaSpectrum_massless`
- `fermiRate_eq`: the closed form of the total rate
- `tendsto_fermiRate_div`: Sargent's rule, `f(w₀)/w₀⁵ → 1/30`
- `integral_betaSpectrum_massless`: the total rate is `me⁵ f(Δ/me)`

## Not covered
The Coulomb factor `F(Z, E)` of the nucleus, the recoil, forbidden transitions, the matrix element
of the nucleus.

## References
- E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Z. Phys. **88**, 161 (1934),
  doi 10.1007/BF01351864
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology PhysicsMath.Mathematics
open scoped ENNReal

namespace PhysicsMath.NuclearPhysics

variable {me mν Δ : ℝ} {S : Set ℝ}

/-- The volume of the momenta `(p, q)` of electron and antineutrino for which the energy of the
electron lies in `S` and the total energy is at most `Δ`. -/
noncomputable def betaStates (me mν : ℝ) (S : Set ℝ) (Δ : ℝ) : ℝ :=
  volume.real {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
    shellEnergy me ‖x.1‖ ∈ S ∧ shellEnergy me ‖x.1‖ + shellEnergy mν ‖x.2‖ ≤ Δ}

/-- The **spectrum of beta decay** `p E (Δ - E) √((Δ - E)² - m_ν²)` for `me ≤ E ≤ Δ - mν`. -/
noncomputable def betaSpectrum (me mν Δ E : ℝ) : ℝ :=
  (Icc me (Δ - mν)).indicator
    (fun E => √(E ^ 2 - me ^ 2) * E * ((Δ - E) * √((Δ - E) ^ 2 - mν ^ 2))) E

/-- The cube of the momentum `√(x² - m²)` of a particle of energy `x`, zero for `x < m`. -/
noncomputable def momentumCube (m x : ℝ) : ℝ :=
  (x - m) ^ (3 / 2 : ℝ) * (x + m) ^ (3 / 2 : ℝ)

private noncomputable def momentumCubeDeriv (m x : ℝ) : ℝ :=
  3 / 2 * (x - m) ^ (1 / 2 : ℝ) * (x + m) ^ (3 / 2 : ℝ)
    + (x - m) ^ (3 / 2 : ℝ) * (3 / 2 * (x + m) ^ (1 / 2 : ℝ))

private theorem rpow_three_halves_of_neg {x : ℝ} (hx : x < 0) : x ^ (3 / 2 : ℝ) = 0 := by
  have h : cos (3 / 2 * π) = 0 := by
    rw [show (3 / 2 : ℝ) * π = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  rw [rpow_def_of_neg hx, h, mul_zero]

private theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add_of_nonneg hx zero_le_one (by norm_num),
    rpow_one, ← sqrt_eq_rpow]

private theorem momentumCube_of_le {m x : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) :
    momentumCube m x = √(x ^ 2 - m ^ 2) ^ 3 := by
  have h1 : 0 ≤ x - m := sub_nonneg.2 hx
  have h2 : 0 ≤ x + m := by linarith
  rw [momentumCube, ← mul_rpow h1 h2, show (x - m) * (x + m) = x ^ 2 - m ^ 2 by ring,
    rpow_three_halves (by rw [sq_sub_sq]; exact mul_nonneg h2 h1), pow_succ √(x ^ 2 - m ^ 2) 2,
    sq_sqrt (by rw [sq_sub_sq]; exact mul_nonneg h2 h1)]

private theorem momentumCube_of_lt {m x : ℝ} (hx : x < m) : momentumCube m x = 0 := by
  rw [momentumCube, rpow_three_halves_of_neg (sub_neg.2 hx), zero_mul]

private theorem momentumCube_nonneg {m x : ℝ} (hm : 0 ≤ m) : 0 ≤ momentumCube m x := by
  rcases le_or_gt m x with h | h
  · rw [momentumCube_of_le hm h]
    positivity
  · rw [momentumCube_of_lt h]

private theorem continuous_momentumCube (m : ℝ) : Continuous (momentumCube m) := by
  unfold momentumCube
  exact ((continuous_id.sub continuous_const).rpow_const fun _ => Or.inr (by norm_num)).mul
    ((continuous_id.add continuous_const).rpow_const fun _ => Or.inr (by norm_num))

private theorem continuous_momentumCubeDeriv (m : ℝ) : Continuous (momentumCubeDeriv m) := by
  unfold momentumCubeDeriv
  have h1 : ∀ c : ℝ, 0 ≤ c → Continuous fun x : ℝ => (x - m) ^ c := fun c hc =>
    (continuous_id.sub continuous_const).rpow_const fun _ => Or.inr hc
  have h2 : ∀ c : ℝ, 0 ≤ c → Continuous fun x : ℝ => (x + m) ^ c := fun c hc =>
    (continuous_id.add continuous_const).rpow_const fun _ => Or.inr hc
  exact ((continuous_const.mul (h1 _ (by norm_num))).mul (h2 _ (by norm_num))).add
    ((h1 _ (by norm_num)).mul (continuous_const.mul (h2 _ (by norm_num))))

private theorem hasDerivAt_momentumCube (m x : ℝ) :
    HasDerivAt (momentumCube m) (momentumCubeDeriv m x) x := by
  have e : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have h1 := ((hasDerivAt_id x).sub_const m).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  have h2 := ((hasDerivAt_id x).add_const m).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  refine (h1.mul h2).congr_deriv ?_
  simp only [momentumCubeDeriv, id, e, one_mul]

private theorem momentumCubeDeriv_eq {m x : ℝ} (hm : 0 ≤ m) :
    momentumCubeDeriv m x = if m ≤ x then 3 * (x * √(x ^ 2 - m ^ 2)) else 0 := by
  split_ifs with h
  · have h1 : 0 ≤ x - m := sub_nonneg.2 h
    have h2 : 0 ≤ x + m := by linarith
    have e : √(x ^ 2 - m ^ 2) = √(x - m) * √(x + m) := by
      rw [← sqrt_mul h1]
      congr 1
      ring
    rw [momentumCubeDeriv, rpow_three_halves h1, rpow_three_halves h2, ← sqrt_eq_rpow,
      ← sqrt_eq_rpow, e]
    ring
  · have h1 : x - m < 0 := sub_neg.2 (not_le.1 h)
    have h2 : (x - m) ^ (1 / 2 : ℝ) = 0 := by
      rw [← sqrt_eq_rpow, sqrt_eq_zero_of_nonpos h1.le]
    rw [momentumCubeDeriv, rpow_three_halves_of_neg h1, h2]
    ring

/-- The momenta of the antineutrino with an energy of at most `x`. -/
private theorem volume_shellEnergy_le (hm : 0 ≤ mν) (x : ℝ) :
    volume {q : EuclideanSpace ℝ (Fin 3) | shellEnergy mν ‖q‖ ≤ x}
      = ENNReal.ofReal (4 * π / 3 * momentumCube mν x) := by
  have hle : ∀ q : EuclideanSpace ℝ (Fin 3), mν ≤ shellEnergy mν ‖q‖ := fun q =>
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  rcases lt_or_ge x mν with h | h
  · have e : {q : EuclideanSpace ℝ (Fin 3) | shellEnergy mν ‖q‖ ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => not_le.2 h ((hle q).trans hq)
    rw [e, measure_empty, momentumCube_of_lt h, mul_zero, ENNReal.ofReal_zero]
  · have hx : 0 ≤ x := hm.trans h
    have hd : 0 ≤ x ^ 2 - mν ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hm h 2)
    have e : {q : EuclideanSpace ℝ (Fin 3) | shellEnergy mν ‖q‖ ≤ x}
        = Metric.closedBall 0 (√(x ^ 2 - mν ^ 2)) := by
      ext q
      rw [mem_ofPred_eq, mem_closedBall_zero_iff, shellEnergy, sqrt_le_left hx,
        le_sqrt (norm_nonneg _) hd, le_sub_iff_add_le]
    rw [e, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), momentumCube_of_le hm h]
    congr 1
    ring

private theorem volume_betaStates (hme : 0 ≤ me) (hmν : 0 ≤ mν) (hS : MeasurableSet S) (Δ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        shellEnergy me ‖x.1‖ ∈ S ∧ shellEnergy me ‖x.1‖ + shellEnergy mν ‖x.2‖ ≤ Δ}
      = ENNReal.ofReal (4 * π) * ∫⁻ e in Ioi me, S.indicator (fun e =>
        ENNReal.ofReal (√(e ^ 2 - me ^ 2) * e)
          * ENNReal.ofReal (4 * π / 3 * momentumCube mν (Δ - e))) e := by
  set Φ : ℝ → ℝ≥0∞ := fun r => S.indicator
    (fun e => ENNReal.ofReal (4 * π / 3 * momentumCube mν (Δ - e))) (shellEnergy me r) with hΦ
  have hc : Measurable fun e : ℝ => ENNReal.ofReal (4 * π / 3 * momentumCube mν (Δ - e)) :=
    (continuous_const.mul ((continuous_momentumCube mν).comp
      (continuous_const.sub continuous_id))).measurable.ennreal_ofReal
  have hΦm : Measurable Φ := (hc.indicator hS).comp (continuous_shellEnergy me).measurable
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      shellEnergy me ‖x.1‖ ∈ S ∧ shellEnergy me ‖x.1‖ + shellEnergy mν ‖x.2‖ ≤ Δ} :=
    (((continuous_shellEnergy me).comp continuous_fst.norm).measurable hS).inter
      (isClosed_le (((continuous_shellEnergy me).comp continuous_fst.norm).add
        ((continuous_shellEnergy mν).comp continuous_snd.norm)) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have h1 : ∀ p : EuclideanSpace ℝ (Fin 3), volume (Prod.mk p ⁻¹'
      {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        shellEnergy me ‖x.1‖ ∈ S ∧ shellEnergy me ‖x.1‖ + shellEnergy mν ‖x.2‖ ≤ Δ})
      = Φ ‖p‖ := by
    intro p
    by_cases hp : shellEnergy me ‖p‖ ∈ S
    · simp only [hΦ, indicator_of_mem hp, ← volume_shellEnergy_le hmν]
      congr 1
      ext q
      simp only [mem_preimage, mem_ofPred_eq, hp, true_and, le_sub_iff_add_le']
    · simp only [hΦ, indicator_of_notMem hp]
      refine measure_mono_null (fun q hq => ?_) measure_empty
      exact hp hq.1
  rw [lintegral_congr h1, lintegral_norm_three hΦm]
  congr 1
  rw [← lintegral_radius_energy hme]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hE := shellEnergy_pos me hr
  have hrad : √(shellEnergy me r ^ 2 - me ^ 2) = r := shellRadius_shellEnergy me hr.le
  by_cases hp : shellEnergy me r ∈ S
  · simp only [hΦ, indicator_of_mem hp, hrad]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hr.le hE.le)]
    congr 2
    field_simp
  · simp only [hΦ, indicator_of_notMem hp, mul_zero]

/-- **The number of final states** is an integral over the energy of the electron. -/
theorem betaStates_eq (hme : 0 ≤ me) (hmν : 0 ≤ mν) (hS : MeasurableSet S) (Δ : ℝ) :
    betaStates me mν S Δ = 16 * π ^ 2 / 3
      * ∫ e in S ∩ Ioi me, √(e ^ 2 - me ^ 2) * e * momentumCube mν (Δ - e) := by
  set f : ℝ → ℝ := fun e => √(e ^ 2 - me ^ 2) * e * momentumCube mν (Δ - e) with hf
  have hfc : Continuous f :=
    ((continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).mul continuous_id).mul
      ((continuous_momentumCube mν).comp (continuous_const.sub continuous_id))
  have h0 : ∀ e ∈ S ∩ Ioi me, 0 ≤ f e := fun e he =>
    mul_nonneg (mul_nonneg (sqrt_nonneg _) (hme.trans (le_of_lt he.2)))
      (momentumCube_nonneg hmν)
  have hm := hS.inter (measurableSet_Ioi (a := me))
  rw [betaStates, measureReal_def, volume_betaStates hme hmν hS,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hm).2 (ae_of_all _ h0))
      hfc.aestronglyMeasurable]
  have h1 : ∫⁻ e in Ioi me, S.indicator (fun e => ENNReal.ofReal (√(e ^ 2 - me ^ 2) * e)
          * ENNReal.ofReal (4 * π / 3 * momentumCube mν (Δ - e))) e
      = ENNReal.ofReal (4 * π / 3) * ∫⁻ e in S ∩ Ioi me, ENNReal.ofReal (f e) := by
    rw [lintegral_indicator hS, Measure.restrict_restrict hS,
      ← lintegral_const_mul _ hfc.measurable.ennreal_ofReal]
    refine setLIntegral_congr_fun hm fun e he => ?_
    have he0 : 0 ≤ √(e ^ 2 - me ^ 2) * e :=
      mul_nonneg (sqrt_nonneg _) (hme.trans (le_of_lt he.2))
    rw [← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hf]
    ring
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The spectrum of beta decay** (Fermi): the number of final states per released energy, with
the energy of the electron in `S`, is `16π² ∫_S p E (Δ - E) √((Δ - E)² - m_ν²) dE`. -/
theorem hasDerivAt_betaStates (hme : 0 ≤ me) (hmν : 0 ≤ mν) (hS : MeasurableSet S) (Δ : ℝ) :
    HasDerivAt (betaStates me mν S) (16 * π ^ 2 * ∫ e in S, betaSpectrum me mν Δ e) Δ := by
  set w : ℝ → ℝ := fun e => √(e ^ 2 - me ^ 2) * e with hw
  have hwc : Continuous w :=
    (continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).mul continuous_id
  set T := S ∩ Ioc me (Δ + 1) with hT
  have hTm : MeasurableSet T := hS.inter measurableSet_Ioc
  have hTfin : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hTfin
  -- near `Δ` the integral is over a bounded set
  have hloc : betaStates me mν S =ᶠ[𝓝 Δ] fun x =>
      16 * π ^ 2 / 3 * ∫ e in T, w e * momentumCube mν (x - e) := by
    filter_upwards [Iio_mem_nhds (lt_add_one Δ)] with x (hx : x < Δ + 1)
    rw [betaStates_eq hme hmν hS]
    refine congrArg (16 * π ^ 2 / 3 * ·) ?_
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hS.inter measurableSet_Ioi)
      (inter_subset_inter_right _ Ioc_subset_Ioi_self) fun e he => ?_
    have h : Δ + 1 < e := not_le.1 fun h => he.2 ⟨he.1.1, he.1.2, h⟩
    rw [momentumCube_of_lt (by linarith), mul_zero]
  have hF : ∀ x, Continuous fun e => w e * momentumCube mν (x - e) := fun x =>
    hwc.mul ((continuous_momentumCube mν).comp (continuous_const.sub continuous_id))
  have hF' : Continuous fun p : ℝ × ℝ => w p.2 * momentumCubeDeriv mν (p.1 - p.2) :=
    (hwc.comp continuous_snd).mul
      ((continuous_momentumCubeDeriv mν).comp (continuous_fst.sub continuous_snd))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := Δ - 1) (b := Δ + 1)).prod
    (isCompact_Icc (a := me) (b := Δ + 1))).exists_bound_of_continuousOn hF'.continuousOn
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict T) (F := fun x e => w e * momentumCube mν (x - e))
    (F' := fun x e => w e * momentumCubeDeriv mν (x - e)) (x₀ := Δ) (bound := fun _ => M)
    (s := Ioo (Δ - 1) (Δ + 1)) (Ioo_mem_nhds (sub_one_lt Δ) (lt_add_one Δ))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    (Integrable.mono_measure ((hF Δ).integrableOn_Icc (a := me) (b := Δ + 1))
      (Measure.restrict_mono (inter_subset_right.trans Ioc_subset_Icc_self) le_rfl))
    (hF'.comp (Continuous.prodMk_right Δ)).aestronglyMeasurable
    ((ae_restrict_iff' hTm).2 (ae_of_all _ fun e he x hx =>
      hM (x, e) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self he.2⟩))
    (integrable_const _)
    (ae_of_all _ fun e x _ =>
      (((hasDerivAt_momentumCube mν (x - e)).comp_sub_const x e).const_mul (w e)))).2
  refine ((hd.const_mul (16 * π ^ 2 / 3)).congr_of_eventuallyEq hloc).congr_deriv ?_
  have h1 : ∀ e ∈ T, w e * momentumCubeDeriv mν (Δ - e)
      = 3 * betaSpectrum me mν Δ e := by
    intro e he
    rw [momentumCubeDeriv_eq hmν, betaSpectrum]
    by_cases h : mν ≤ Δ - e
    · rw [ite_eq_left h, indicator_of_mem (show e ∈ Icc me (Δ - mν) from
        ⟨he.2.1.le, by linarith⟩)]
      simp only [hw]
      ring
    · rw [ite_eq_right h, indicator_of_notMem
        (show e ∉ Icc me (Δ - mν) from fun h' => h (by linarith [h'.2])), mul_zero, mul_zero]
  have h2 : ∫ e in S, betaSpectrum me mν Δ e = ∫ e in T, betaSpectrum me mν Δ e := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet inter_subset_left ?_
    filter_upwards [Measure.ae_ne volume me] with e hne he
    refine indicator_of_notMem (show e ∉ Icc me (Δ - mν) from fun h =>
      he.2 ⟨he.1, lt_of_le_of_ne h.1 (Ne.symm hne), by linarith [h.2]⟩) _
  rw [setIntegral_congr_fun hTm h1, integral_const_mul, h2]
  ring

/-- For a massless neutrino the spectrum is `p E (Δ - E)²`. -/
theorem betaSpectrum_massless {E : ℝ} (h : E ∈ Icc me Δ) :
    betaSpectrum me 0 Δ E = √(E ^ 2 - me ^ 2) * E * (Δ - E) ^ 2 := by
  rw [betaSpectrum, sub_zero, indicator_of_mem h, zero_pow two_ne_zero, sub_zero,
    sqrt_sq (sub_nonneg.2 h.2)]
  ring

/-! ## The total rate -/

/-- Fermi's integral `f(w₀) = ∫₁^{w₀} √(w² - 1) w (w₀ - w)² dw` without the Coulomb factor. -/
noncomputable def fermiRate (w₀ : ℝ) : ℝ :=
  ∫ w in (1 : ℝ)..w₀, √(w ^ 2 - 1) * w * (w₀ - w) ^ 2

/-- A primitive of the integrand of `fermiRate`. -/
private noncomputable def fermiPrimitive (a w : ℝ) : ℝ :=
  a ^ 2 * (√(w ^ 2 - 1) ^ 3 / 3)
    - 2 * a * (w * (2 * w ^ 2 - 1) * √(w ^ 2 - 1) / 8 - log (w + √(w ^ 2 - 1)) / 8)
    + √(w ^ 2 - 1) ^ 3 * (3 * w ^ 2 + 2) / 15

private theorem hasDerivAt_fermiPrimitive (a : ℝ) {w : ℝ} (hw : 1 < w) :
    HasDerivAt (fermiPrimitive a) (√(w ^ 2 - 1) * w * (a - w) ^ 2) w := by
  have h0 : 0 < w ^ 2 - 1 := by nlinarith
  set s := √(w ^ 2 - 1) with hs
  have hs0 : 0 < s := sqrt_pos.2 h0
  have hs2 : s ^ 2 = w ^ 2 - 1 := sq_sqrt h0.le
  have hds : HasDerivAt (fun w => √(w ^ 2 - 1)) (w / s) w := by
    refine (((hasDerivAt_pow 2 w).sub_const 1).sqrt h0.ne').congr_deriv ?_
    rw [← hs]
    push_cast
    field_simp
  have hlog : HasDerivAt (fun w => log (w + √(w ^ 2 - 1))) s⁻¹ w := by
    have hpos : 0 < w + s := by linarith
    refine (((hasDerivAt_id w).add hds).log (by simpa [← hs] using hpos.ne')).congr_deriv ?_
    simp only [Pi.add_apply, id, ← hs]
    field_simp
    ring
  have h1 := ((hds.pow 3).div_const 3).const_mul (a ^ 2)
  have h2 := ((((hasDerivAt_id w).mul (((hasDerivAt_pow 2 w).const_mul 2).sub_const 1)).mul
    hds).div_const 8).sub (hlog.div_const 8)
  have h3 := ((hds.pow 3).mul (((hasDerivAt_pow 2 w).const_mul 3).add_const 2)).div_const 15
  refine ((h1.sub (h2.const_mul (2 * a))).add h3).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id, ← hs]
  push_cast
  field_simp
  rw [hs2]
  ring

/-- **The total rate** of beta decay in closed form. -/
theorem fermiRate_eq {w₀ : ℝ} (h : 1 ≤ w₀) :
    fermiRate w₀ = √(w₀ ^ 2 - 1) * (2 * w₀ ^ 4 - 9 * w₀ ^ 2 - 8) / 60
      + w₀ / 4 * log (w₀ + √(w₀ ^ 2 - 1)) := by
  have hc : ContinuousOn (fermiPrimitive w₀) (Icc 1 w₀) := by
    have hs : Continuous fun w : ℝ => √(w ^ 2 - 1) :=
      continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)
    have hl : ContinuousOn (fun w : ℝ => log (w + √(w ^ 2 - 1))) (Icc 1 w₀) :=
      (continuous_id.add hs).continuousOn.log fun w hw => by
        have := sqrt_nonneg (w ^ 2 - 1)
        exact (show (0 : ℝ) < w + √(w ^ 2 - 1) by linarith [hw.1]).ne'
    unfold fermiPrimitive
    exact ((continuous_const.mul ((hs.pow 3).div_const 3)).continuousOn.sub
      (continuousOn_const.mul (Continuous.continuousOn (by fun_prop) |>.sub
        (hl.div_const 8)))).add (Continuous.continuousOn (by fun_prop))
  have hi : IntervalIntegrable (fun w => √(w ^ 2 - 1) * w * (w₀ - w) ^ 2) volume 1 w₀ :=
    (by fun_prop : Continuous fun w => √(w ^ 2 - 1) * w * (w₀ - w) ^ 2).intervalIntegrable _ _
  rw [fermiRate, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc
    (fun w hw => hasDerivAt_fermiPrimitive w₀ hw.1) hi]
  have hs2 : √(w₀ ^ 2 - 1) ^ 2 = w₀ ^ 2 - 1 := sq_sqrt (by nlinarith)
  have h1 : fermiPrimitive w₀ 1 = 0 := by
    simp [fermiPrimitive]
  rw [h1, sub_zero, fermiPrimitive, pow_succ √(w₀ ^ 2 - 1) 2, hs2]
  ring

/-- **Sargent's rule**: for a large released energy the rate grows as its fifth power. -/
theorem tendsto_fermiRate_div :
    Tendsto (fun w₀ => fermiRate w₀ / w₀ ^ 5) atTop (𝓝 (1 / 30)) := by
  have hinv : Tendsto (fun w : ℝ => (w ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  set g : ℝ → ℝ := fun w => √(1 - (w ^ 2)⁻¹) * (2 - 9 * (w ^ 2)⁻¹ - 8 * ((w ^ 2)⁻¹) ^ 2) / 60
  have hg : Tendsto g atTop (𝓝 (1 / 30)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).sqrt.mul
      (((tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.const_mul 9)).sub
        ((hinv.pow 2).const_mul 8))).div_const 60
    have e : √(1 - 0) * (2 - 9 * 0 - 8 * (0 : ℝ) ^ 2) / 60 = 1 / 30 := by
      rw [sub_zero, sqrt_one]
      norm_num
    rwa [e] at h
  have hl : Tendsto (fun w : ℝ => w / 4 * log (w + √(w ^ 2 - 1)) / w ^ 5) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun w => (w ^ 2)⁻¹) ?_ ?_ hinv
    all_goals filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    all_goals
      have hs : √(w ^ 2 - 1) ≤ w := (sqrt_le_left (by linarith)).2 (by linarith)
      have h1 : 1 ≤ w + √(w ^ 2 - 1) := le_add_of_le_of_nonneg hw (sqrt_nonneg _)
      have h2 := log_nonneg h1
    · positivity
    · have h3 : log (w + √(w ^ 2 - 1)) ≤ 2 * w := by
        refine (log_le_sub_one_of_pos (by linarith)).trans ?_
        linarith
      have h4 : w ^ 2 ≤ w ^ 4 := pow_le_pow_right₀ hw (by norm_num)
      have hw0 : 0 < w := by linarith
      rw [div_le_iff₀ (pow_pos hw0 5)]
      have e : (w ^ 2)⁻¹ * w ^ 5 = w * w ^ 2 := by field_simp
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ w / 4 by linarith)
      have h6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hw : 1 ≤ w ^ 1) hw0.le
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (show 2 ≤ 3 by norm_num)) hw0.le,
        pow_pos hw0 3]
  have h := hg.add hl
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  have hw0 : 0 < w := by linarith
  have e : √(w ^ 2 - 1) = w * √(1 - (w ^ 2)⁻¹) := by
    rw [show w ^ 2 - 1 = w ^ 2 * (1 - (w ^ 2)⁻¹) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hw0.le]
  rw [fermiRate_eq hw, add_div]
  congr 1
  simp only [g, e]
  field_simp

/-- **The total rate for a massless neutrino** is `m_e⁵ f(Δ/m_e)`. -/
theorem integral_betaSpectrum_massless (hme : 0 < me) (h : me ≤ Δ) :
    ∫ E, betaSpectrum me 0 Δ E = me ^ 5 * fermiRate (Δ / me) := by
  have h1 : ∫ E, betaSpectrum me 0 Δ E
      = ∫ E in me..Δ, √(E ^ 2 - me ^ 2) * E * (Δ - E) ^ 2 := by
    rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1
    funext E
    by_cases hE : E ∈ Icc me Δ
    · rw [indicator_of_mem hE, betaSpectrum_massless hE]
    · rw [indicator_of_notMem hE, betaSpectrum, sub_zero, indicator_of_notMem hE]
  have h2 := intervalIntegral.mul_integral_comp_mul_left
    (f := fun E => √(E ^ 2 - me ^ 2) * E * (Δ - E) ^ 2) (a := 1) (b := Δ / me) me
  rw [mul_one, mul_div_cancel₀ _ hme.ne'] at h2
  rw [h1, ← h2, fermiRate, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  have e : √((me * w) ^ 2 - me ^ 2) = me * √(w ^ 2 - 1) := by
    rw [show (me * w) ^ 2 - me ^ 2 = me ^ 2 * (w ^ 2 - 1) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq hme.le]
  have e2 : Δ - me * w = me * (Δ / me - w) := by field_simp
  simp only [e, e2]
  ring

end PhysicsMath.NuclearPhysics
