module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.DalitzTriangle
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics
public import PhysicsMath.ParticlePhysics.PairProcesses.ThreePhotons

/-!
# The lifetime of orthopositronium

The golden rule for the three photons of `ThreePhotons.lean` gives
`Γ = (2 (π² - 9)/9π) α⁶ m`, in lowest order a lifetime between 138 and 139 ns, a thousand times
that of the singlet.

## Physical assumptions
The golden rule (`IsGoldenRate`, the postulate) for three particles. The squared amplitude of the
bound state, summed over the polarizations of the photons, averaged over the three states of the
triplet and divided by `3!` for the identical photons, is taken to be `(256 π² α⁶/9) F`: an input
of lowest order, **its form and its factor**, not derived here. Heaviside–Lorentz units with
`ħ = c = 1`.

## Main definitions
- `orePowellSquare`

## Main results
- `isDecayRate_orePowell_iff`: **`Γ = (2 (π² - 9)/9π) α⁶ m`**
- `orthopositronium_lifetime`: between 138 and 139 ns

## References
- A. Ore, J. L. Powell, *Three-Photon Annihilation of an Electron-Positron Pair*, Phys. Rev.
  **75**, 1696 (1949)
- E. Tiesinga, P. J. Mohr, D. B. Newell, B. N. Taylor, *CODATA recommended values of the
  fundamental physical constants: 2018*, Rev. Mod. Phys. **93**, 025010 (2021): the numbers
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology ENNReal

/-- The squared amplitude for the photon momenta `p`, `q`, `-p - q`, with the factor `1/3!`:
`(256 π² α⁶/9) F(x₁, x₂, x₃)` with `xᵢ = 2ωᵢ/(ω₁ + ω₂ + ω₃)`. -/
noncomputable def orePowellSquare (α : ℝ) (p q : Momentum) : ℝ :=
  256 * π ^ 2 * α ^ 6 / 9
    * orePowellDensity (2 * ‖p‖ / (‖p‖ + ‖q‖ + ‖p + q‖))
      (2 * ‖q‖ / (‖p‖ + ‖q‖ + ‖p + q‖)) (2 * ‖p + q‖ / (‖p‖ + ‖q‖ + ‖p + q‖))

private theorem orePowellDensity_nonneg (x₁ x₂ x₃ : ℝ) : 0 ≤ orePowellDensity x₁ x₂ x₃ := by
  unfold orePowellDensity
  positivity

/-- On the triangle of the energies the density is at most `3`. -/
private theorem orePowellDensity_le {x₁ x₂ x₃ : ℝ} (h1 : x₁ ∈ Icc (0 : ℝ) 1)
    (h2 : x₂ ∈ Icc (0 : ℝ) 1) (h3 : x₃ ∈ Icc (0 : ℝ) 1) (h : x₁ + x₂ + x₃ = 2) :
    orePowellDensity x₁ x₂ x₃ ≤ 3 := by
  have key : ∀ a b c : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      a + b + c = 2 → ((1 - a) / (b * c)) ^ 2 ≤ 1 := by
    intro a b c ha hb hc habc
    have h4 : 1 - a ≤ b * c := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 hc.2)]
    have h5 : (1 - a) / (b * c) ≤ 1 := div_le_one_of_le₀ h4 (mul_nonneg hb.1 hc.1)
    exact pow_le_one₀ (div_nonneg (sub_nonneg.2 ha.2) (mul_nonneg hb.1 hc.1)) h5
  have e1 := key x₁ x₂ x₃ h1 h2 h3 h
  have e2 := key x₂ x₁ x₃ h2 h1 h3 (by linarith)
  have e3 := key x₃ x₁ x₂ h3 h1 h2 (by linarith)
  unfold orePowellDensity
  linarith

/-- The density as a function of the three energies. -/
private noncomputable def energyWeight (C : ℝ) (e : ℝ × ℝ × ℝ) : ℝ :=
  C * orePowellDensity (2 * e.1 / (e.1 + e.2.1 + e.2.2)) (2 * e.2.1 / (e.1 + e.2.1 + e.2.2))
    (2 * e.2.2 / (e.1 + e.2.1 + e.2.2))

private theorem measurable_energyWeight (C : ℝ) : Measurable (energyWeight C) := by
  unfold energyWeight orePowellDensity
  fun_prop

/-- Energies of a triangle give fractions between `0` and `1`. -/
private theorem energyWeight_le {C a b c : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    energyWeight C (a, b, c) ≤ C * 3 := by
  rcases (add_nonneg (add_nonneg ha hb) hc).eq_or_lt with h0 | h0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have e : energyWeight C (a, b, c) = 0 := by
      simp [energyWeight, orePowellDensity, ha0, hb0, hc0]
    rw [e]
    positivity
  have hmem : ∀ x : ℝ, 0 ≤ x → 2 * x ≤ a + b + c → 2 * x / (a + b + c) ∈ Icc (0 : ℝ) 1 :=
    fun x hx h => ⟨div_nonneg (mul_nonneg zero_le_two hx) h0.le, (div_le_one h0).2 h⟩
  refine mul_le_mul_of_nonneg_left (orePowellDensity_le (hmem a ha (by linarith))
    (hmem b hb (by linarith)) (hmem c hc (by linarith)) ?_) hC
  show 2 * a / (a + b + c) + 2 * b / (a + b + c) + 2 * c / (a + b + c) = 2
  rw [← add_div, ← add_div, div_eq_iff h0.ne']
  ring

/-- The integral over the energy of one photon, at fixed total energy `T` and energy `a` of a
second one. -/
private theorem lintegral_inner {C T a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (haT : a < T / 2) :
    ∫⁻ b in Icc (T / 2 - a) (T / 2), ENNReal.ofReal (energyWeight C (b, a, T - a - b))
      = ENNReal.ofReal (C * (T / 2) * orePowellSpectrum (2 * a / T)) := by
  have hT : 0 < T := by linarith
  set x := 2 * a / T with hx
  have hx0 : 0 < x := div_pos (by linarith) hT
  have hx1 : x < 1 := (div_lt_one hT).2 (by linarith)
  have hab : T / 2 - a ≤ T / 2 := by linarith
  have hbound : ∀ b ∈ Icc (T / 2 - a) (T / 2),
      ‖energyWeight C (b, a, T - a - b)‖ ≤ C * 3 := by
    intro b hb
    have h0 : 0 ≤ energyWeight C (b, a, T - a - b) :=
      mul_nonneg hC (orePowellDensity_nonneg _ _ _)
    rw [Real.norm_of_nonneg h0]
    exact energyWeight_le hC (by linarith [hb.1]) ha.le (by linarith [hb.2])
      (by linarith [hb.2]) (by linarith [hb.1]) (by linarith [hb.1])
  have hm : Measurable fun b => energyWeight C (b, a, T - a - b) :=
    (measurable_energyWeight C).comp (by fun_prop)
  have hi : IntegrableOn (fun b => energyWeight C (b, a, T - a - b)) (Icc (T / 2 - a) (T / 2)) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hbound))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun b => mul_nonneg hC (orePowellDensity_nonneg _ _ _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  congr 1
  have e : ∀ y : ℝ, energyWeight C (T / 2 * y, a, T - a - T / 2 * y)
      = C * orePowellDensity x y (2 - x - y) := by
    intro y
    have h1 : T / 2 * y + a + (T - a - T / 2 * y) = T := by ring
    have h2 : 2 * (T / 2 * y) / T = y := by
      have := hT.ne'
      field_simp
    have h3 : 2 * (T - a - T / 2 * y) / T = 2 - x - y := by
      rw [hx]
      have := hT.ne'
      field_simp
    simp only [energyWeight, h1, h2, h3, ← hx]
    unfold orePowellDensity
    ring
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 1 - x) (b := 1) (c := T / 2)
    (f := fun b => energyWeight C (b, a, T - a - b))
  have e1 : T / 2 * (1 - x) = T / 2 - a := by
    rw [hx]
    have := hT.ne'
    field_simp
  rw [e1, mul_one] at h
  rw [← h]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_orePowellDensity hx0 hx1]
  ring

/-- The states of total energy at most `E`: `π² C (π² - 9) E³/12`. -/
private theorem lintegral_states {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∫⁻ e in energyTriangle 0 0 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
        ENNReal.ofReal (energyWeight C e)
      = ENNReal.ofReal (C * (π ^ 2 - 9) * E ^ 3 / 12) := by
  obtain ⟨hSi, hSv⟩ := integral_orePowellSpectrum
  have hS0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ orePowellSpectrum x := by
    intro x hx
    rw [← integral_orePowellDensity hx.1 hx.2]
    exact intervalIntegral.integral_nonneg (by linarith [hx.1])
      fun y _ => orePowellDensity_nonneg _ _ _
  have hI : (0 : ℝ) ≤ π ^ 2 - 9 := by
    have h := pi_gt_three
    nlinarith
  have hmid : ∀ T ∈ Ioc (0 : ℝ) E,
      ∫⁻ a in Icc 0 (T / 2), ∫⁻ b in Icc (T / 2 - a) (T / 2),
          ENNReal.ofReal (energyWeight C (b, a, T - a - b))
        = ENNReal.ofReal (C * (π ^ 2 - 9) * T ^ 2 / 4) := by
    intro T hT
    have hT0 : 0 < T := hT.1
    have hab : (0 : ℝ) ≤ T / 2 := by linarith
    have h1 : IntervalIntegrable orePowellSpectrum volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hSi
    have h2 : IntervalIntegrable (fun a => orePowellSpectrum (2 / T * a)) volume 0 (T / 2) := by
      have h := h1.comp_mul_left (c := 2 / T)
      rwa [zero_div, one_div_div] at h
    have h3 : IntegrableOn (fun a => C * (T / 2) * orePowellSpectrum (2 * a / T))
        (Ioo 0 (T / 2)) := by
      have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 h2).const_mul (C * (T / 2))
      refine IntegrableOn.congr_fun h (fun a _ => ?_) measurableSet_Ioo
      simp only [mul_div_right_comm]
    have h4 : ∀ᵐ a ∂volume.restrict (Ioo 0 (T / 2)),
        0 ≤ C * (T / 2) * orePowellSpectrum (2 * a / T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      exact mul_nonneg (mul_nonneg hC hab) (hS0 _ ⟨div_pos (by linarith [ha.1]) hT0,
        (div_lt_one hT0).2 (by linarith [ha.2])⟩)
    rw [setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume)).symm,
      setLIntegral_congr_fun measurableSet_Ioo fun a ha => lintegral_inner hC ha.1 ha.2,
      ← ofReal_integral_eq_lintegral_ofReal h3 h4]
    congr 1
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab]
    have h5 : ∫ a in (0 : ℝ)..(T / 2), orePowellSpectrum (2 * a / T)
        = T / 2 * (π ^ 2 - 9) := by
      have e : ∀ a : ℝ, 2 * a / T = 2 / T * a := fun a => by ring
      have e1 : 2 / T * (T / 2) = 1 := by
        have := hT0.ne'
        field_simp
      simp only [e]
      rw [intervalIntegral.integral_comp_mul_left _ (div_ne_zero two_ne_zero hT0.ne'), mul_zero,
        e1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hSv,
        inv_div, smul_eq_mul]
    rw [h5]
    ring
  have hi : IntegrableOn (fun T : ℝ => C * (π ^ 2 - 9) * T ^ 2 / 4) (Ioc 0 E) :=
    (by fun_prop : Continuous fun T : ℝ => C * (π ^ 2 - 9) * T ^ 2 / 4).integrableOn_Ioc
  have h0 : ∀ᵐ T : ℝ ∂volume.restrict (Ioc 0 E), 0 ≤ C * (π ^ 2 - 9) * T ^ 2 / 4 :=
    ae_of_all _ fun T => div_nonneg (mul_nonneg (mul_nonneg hC hI) (sq_nonneg T)) zero_le_four
  rw [setLIntegral_energyTriangle_zero (measurable_energyWeight C).ennreal_ofReal,
    setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume)).symm,
    setLIntegral_congr_fun measurableSet_Ioc hmid, ← ofReal_integral_eq_lintegral_ofReal hi h0,
    ← intervalIntegral.integral_of_le hE]
  congr 1
  have e : ∀ T : ℝ, C * (π ^ 2 - 9) * T ^ 2 / 4 = C * (π ^ 2 - 9) / 4 * T ^ 2 := fun T => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

/-- The integral of the density of the golden rule over the states of total energy at most
`E ≥ 0`. -/
private theorem states_integral {α E : ℝ} (hE : 0 ≤ E) :
    let total : Momentum × Momentum → ℝ := fun x =>
      particleEnergy 0 x.1 + particleEnergy 0 x.2 + particleEnergy 0 (-x.1 - x.2)
    let density : Momentum × Momentum → ℝ := fun x =>
      orePowellSquare α x.1 x.2 / (8 * particleEnergy 0 x.1 * particleEnergy 0 x.2
        * particleEnergy 0 (-x.1 - x.2))
    IntegrableOn density {x | total x ≤ E} ∧ ∫ x in {x | total x ≤ E}, density x
      = π ^ 2 * (256 * π ^ 2 * α ^ 6 / 9 * (π ^ 2 - 9) * E ^ 3 / 12) := by
  intro total density
  set C := 256 * π ^ 2 * α ^ 6 / 9 with hCd
  have hC : 0 ≤ C := by
    have : 0 ≤ α ^ 6 := Even.pow_nonneg (by decide) α
    positivity
  have hn : ∀ x : Momentum × Momentum, ‖-x.1 - x.2‖ = ‖x.1 + x.2‖ := fun x => by
    rw [← norm_neg (x.1 + x.2), neg_add, sub_eq_add_neg]
  have htot : ∀ x, total x = ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ := fun x => by
    simp only [total, particleEnergy_massless, hn x]
  have hden : ∀ x, density x = energyWeight C (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
      / (8 * ‖x.1‖ * ‖x.2‖ * ‖x.1 + x.2‖) := fun x => by
    simp only [density, particleEnergy_massless, hn x]
    rfl
  have hW0 : ∀ e, 0 ≤ energyWeight C e := fun e => mul_nonneg hC (orePowellDensity_nonneg _ _ _)
  have h0 : ∀ x, 0 ≤ density x := fun x => by
    rw [hden]
    exact div_nonneg (hW0 _) (by positivity)
  have htm : Measurable total := by
    rw [show total = fun x => ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ from funext htot]
    fun_prop
  have hdm : Measurable density := by
    rw [show density = fun x => energyWeight C (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
      / (8 * ‖x.1‖ * ‖x.2‖ * ‖x.1 + x.2‖) from funext hden]
    exact ((measurable_energyWeight C).comp (by fun_prop)).div (by fun_prop)
  set F : ℝ × ℝ × ℝ → ℝ≥0∞ := {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E}.indicator
    (fun e => ENNReal.ofReal (energyWeight C e)) with hF
  have hTm : MeasurableSet {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} :=
    measurableSet_le (by fun_prop) measurable_const
  have hFm : Measurable F := (measurable_energyWeight C).ennreal_ofReal.indicator hTm
  have h1 : ∫⁻ x in {x | total x ≤ E}, ENNReal.ofReal (density x)
      = ENNReal.ofReal (π ^ 2) * ENNReal.ofReal (C * (π ^ 2 - 9) * E ^ 3 / 12) := by
    have h2 : ∫⁻ x in {x | total x ≤ E}, ENNReal.ofReal (density x)
        = ∫⁻ x : Momentum × Momentum,
          F (shellEnergy 0 ‖x.1‖, shellEnergy 0 ‖x.2‖, shellEnergy 0 ‖x.1 + x.2‖)
          * ENNReal.ofReal (8 * shellEnergy 0 ‖x.1‖ * shellEnergy 0 ‖x.2‖
            * shellEnergy 0 ‖x.1 + x.2‖)⁻¹ := by
      rw [← lintegral_indicator (measurableSet_le htm measurable_const)]
      refine lintegral_congr fun x => ?_
      have hs : ∀ v : Momentum, shellEnergy 0 ‖v‖ = ‖v‖ := fun v =>
        shellEnergy_zero_left (norm_nonneg v)
      simp only [hs]
      by_cases hx : total x ≤ E
      · have hx' : ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E := (htot x).symm.le.trans hx
        rw [indicator_of_mem (show x ∈ {x | total x ≤ E} from hx), hF,
          indicator_of_mem (show (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
            ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from hx'), hden, div_eq_mul_inv,
          ENNReal.ofReal_mul (hW0 _)]
      · have hx' : ¬ ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E := fun h => hx ((htot x).le.trans h)
        rw [indicator_of_notMem (show x ∉ {x | total x ≤ E} from hx), hF,
          indicator_of_notMem (show (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
            ∉ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from hx'), zero_mul]
    rw [h2, lintegral_three_shells le_rfl le_rfl le_rfl hFm, hF, setLIntegral_indicator hTm,
      inter_comm, lintegral_states hC hE]
  have hI : (0 : ℝ) ≤ π ^ 2 - 9 := by
    have h := pi_gt_three
    nlinarith
  have hint : IntegrableOn density {x | total x ≤ E} := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hv : 0 ≤ C * (π ^ 2 - 9) * E ^ 3 / 12 :=
    div_nonneg (mul_nonneg (mul_nonneg hC hI) (pow_nonneg hE 3)) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hdm.aestronglyMeasurable, h1,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hv]

/-- **The rate of the triplet into three photons** (Ore and Powell): the golden rule holds
exactly for `Γ = (2 (π² - 9)/9π) α⁶ m`. -/
theorem isDecayRate_orePowell_iff {α m Γ : ℝ} (hm : 0 < m) :
    IsDecayRate₃ (2 * m) 0 0 0 (orePowellSquare α) Γ
      ↔ Γ = 2 * (π ^ 2 - 9) / (9 * π) * α ^ 6 * m := by
  set c := π ^ 2 * (256 * π ^ 2 * α ^ 6 / 9 * (π ^ 2 - 9) / 12) with hc
  have hrule : IsDecayRate₃ (2 * m) 0 0 0 (orePowellSquare α)
      (2 * (π ^ 2 - 9) / (9 * π) * α ^ 6 * m) := by
    refine ⟨fun E => ?_, ?_⟩
    · refine (states_integral (α := α) (le_max_right E 0)).1.mono_set fun x (hx : _ ≤ E) => ?_
      exact hx.trans (le_max_left _ _)
    have h1 := ((hasDerivAt_pow 3 (2 * m)).const_mul c).const_mul
      ((2 * (2 * m))⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹)
    refine HasDerivAt.congr_deriv (h1.congr_of_eventuallyEq ?_) ?_
    · filter_upwards [eventually_gt_nhds (mul_pos two_pos hm)] with E hE
      rw [(states_integral (α := α) hE.le).2, hc]
      ring
    · have := pi_ne_zero
      have := hm.ne'
      rw [show 3 * 3 - 4 = 5 from rfl, hc, Nat.cast_ofNat, show 3 - 1 = 2 from rfl]
      field_simp
      ring
  exact hrule.iff_eq

/-- **The lifetime of orthopositronium** `ħ/Γ` is between `138` and `139 ns`, for
`m c² = 510998.95 eV`, `α = 1/137.035999` and `ħ = 6.582119569·10⁻¹⁶ eV s`. -/
theorem orthopositronium_lifetime :
    6.582119569e-16 / (2 * (π ^ 2 - 9) / (9 * π) * (1 / 137.035999) ^ 6 * 510998.95)
      ∈ Ioo (138e-9 : ℝ) 139e-9 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hp := pi_pos
  have hsq1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
  have hsq2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 hp.le two_ne_zero
  have hI : 0 < π ^ 2 - 9 := by
    have h : (9 : ℝ) < 3.141592 ^ 2 := by norm_num
    linarith
  set K : ℝ := 2 * (1 / 137.035999) ^ 6 * 510998.95 / 9 with hK
  have hK0 : 0 < K := by
    rw [hK]
    norm_num
  have e : 6.582119569e-16 / (2 * (π ^ 2 - 9) / (9 * π) * (1 / 137.035999) ^ 6 * 510998.95)
      = 6.582119569e-16 * π / (K * (π ^ 2 - 9)) := by
    rw [hK]
    field_simp
  rw [e, mem_Ioo, lt_div_iff₀ (mul_pos hK0 hI), div_lt_iff₀ (mul_pos hK0 hI)]
  constructor
  · have h3 : (138e-9 : ℝ) * (K * (3.141593 ^ 2 - 9)) < 6.582119569e-16 * 3.141592 := by
      rw [hK]
      norm_num
    calc (138e-9 : ℝ) * (K * (π ^ 2 - 9)) ≤ 138e-9 * (K * (3.141593 ^ 2 - 9)) := by
          gcongr
      _ < 6.582119569e-16 * 3.141592 := h3
      _ ≤ 6.582119569e-16 * π := by gcongr
  · have h3 : (6.582119569e-16 : ℝ) * 3.141593 < 139e-9 * (K * (3.141592 ^ 2 - 9)) := by
      rw [hK]
      norm_num
    calc (6.582119569e-16 : ℝ) * π ≤ 6.582119569e-16 * 3.141593 := by gcongr
      _ < 139e-9 * (K * (3.141592 ^ 2 - 9)) := h3
      _ ≤ 139e-9 * (K * (π ^ 2 - 9)) := by gcongr

end PhysicsMath.ParticlePhysics.PairProcesses
