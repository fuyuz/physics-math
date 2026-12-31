module

public import PhysicsMath.CondensedMatter.LatticeVibrations.RecoilFreeEmission
public import PhysicsMath.CondensedMatter.NeutronScattering.ThermalOscillator
public import PhysicsMath.Mathematics.PiSeriesNormed

/-!
# The Debye–Waller factor

A neutron that gives the momentum `ħk` to one nucleus of a harmonic crystal at the temperature `T`
multiplies the wave function by `e^{ik·x}`, which on the mode `j`, of the frequency `ω_j` and with
the share `e_j` of the nucleus, is the Weyl operator of the amplitude
`f_j = i k e_j √(ħ/(2Mω_j))`. For finitely many independent modes the thermal average is
`⟨e^{ik·x}⟩ = e^{-W}` with

`2W = ∑_j |f_j|² coth(ħω_j/2T)`.

The weight of the elastic line is `|⟨e^{ik·x}⟩|² = e^{-2W}`. It decreases when `T` grows, and for
`T → 0` it is the fraction without recoil of `RecoilFreeEmission.lean`. For Debye's density of
modes, with `θ = ħω_D`,

`2W = (3E_R/(2θ)) (1 + 4 (T/θ)² ∫₀^{θ/T} x/(eˣ - 1) dx)`,

which grows like `6E_R T/θ²` at high temperatures. Units with `k_B = 1`.

**What `e^{-2W}` is.** It is the part of the scattering without energy transfer that remains in the
correlation of positions at very different times, where `⟨e^{-ik·x(t)} e^{ik·x(0)}⟩` factorizes
(the coherent elastic line of a crystal). The probability that a single nucleus leaves every mode
in its level is at least `e^{-2W}` (`exp_neg_debyeWallerExponent_le`), and it is larger for finitely
many modes; they agree only in the limit of many modes, each with a small share.

## Physical assumptions (inputs and approximations)
- The crystal is harmonic (an approximation), the neutron acts on the nucleus by a sudden change of
  momentum (Born's approximation), and the crystal is in its Gibbs state.
- Debye's density of modes is an approximation.
No new postulate.

## Main definitions
- `thermalCoth y`: `coth y`
- `debyeWallerExponent M ħ k e ω T`: the exponent `2W`
- `crystalThermalMean o T k`: the thermal average of `e^{ik·x}` in the product of the modes
- `debyeExponent E ħ ω_D T`: `2W` for Debye's density of modes

## Main results
- `crystalThermalMean_eq`: **the thermal average is `e^{-W}`**
- `norm_sq_crystalThermalMean`, `exp_neg_debyeWallerExponent_le`
- `debyeWallerExponent_monotoneOn`, `tendsto_debyeWallerExponent_zero`,
  `tendsto_norm_sq_crystalThermalMean_zero`
- `debyeExponent_eq`, `tendsto_debyeExponent_zero`, `tendsto_debyeExponent_div_atTop`

## Not covered
Anharmonicity, the continuum of modes of a crystal as a limit of finite crystals, several nuclei
(interference between them), the phonon side bands.

## References
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
-/

@[expose] public section

open MeasureTheory Filter Set
open PhysicsMath.Mathematics PhysicsMath.QuantumFieldTheory.FockSpace
  PhysicsMath.QuantumMechanics.HarmonicOscillator PhysicsMath.Optics.QuantumOptics
  PhysicsMath.CondensedMatter.LatticeVibrations
open scoped InnerProductSpace Topology

namespace PhysicsMath.CondensedMatter.NeutronScattering

/-- The hyperbolic cotangent. -/
noncomputable def thermalCoth (y : ℝ) : ℝ := Real.cosh y / Real.sinh y

/-- `coth y = 1 + 2 n(2y)` with Bose's occupation number `n`. -/
theorem thermalCoth_eq {y : ℝ} (hy : 0 < y) : thermalCoth y = 1 + 2 * bose (2 * y) := by
  have h1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
  have h3 : Real.exp (2 * y) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos two_pos hy))).ne'
  have h4 := (Real.sinh_pos_iff.2 hy).ne'
  have h5 : bose (2 * y) * (Real.exp (2 * y) - 1) = 1 := by
    rw [bose, inv_mul_cancel₀ h3]
  have h6 : Real.cosh y = (1 + 2 * bose (2 * y)) * Real.sinh y := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linear_combination (-Real.exp (-y)) * h5 + bose (2 * y) * Real.exp y * h1
      + bose (2 * y) * Real.exp (-y) * h2
  rw [thermalCoth, div_eq_iff h4, h6]

/-- `coth` decreases on the positive numbers. -/
theorem thermalCoth_antitoneOn : AntitoneOn thermalCoth (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have h : 0 < Real.exp (2 * a) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos two_pos ha'))
  rw [thermalCoth_eq ha, thermalCoth_eq hb, bose, bose]
  gcongr

/-- `coth y → 1` for `y → ∞`. -/
theorem tendsto_thermalCoth_atTop : Tendsto thermalCoth atTop (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => 1 + 2 * (Real.exp (2 * y) - 1)⁻¹) atTop (𝓝 (1 + 2 * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (Tendsto.inv_tendsto_atTop ?_))
    exact tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [thermalCoth_eq hy, bose]

variable {κ : Type*} [Fintype κ] {M hbar k T : ℝ} {e ω : κ → ℝ}

/-- **The Debye–Waller exponent** `2W = ∑_j |f_j|² coth(ħω_j/2T)`. -/
noncomputable def debyeWallerExponent (M hbar k : ℝ) (e ω : κ → ℝ) (T : ℝ) : ℝ :=
  ∑ j, ‖recoilAmplitude M hbar k e ω j‖ ^ 2 * thermalCoth (hbar * ω j / (2 * T))

/-- The **thermal average** of the product of one operator `e^{ik e_j q_j}` on each mode, in the
product of the Gibbs states of the modes: the sum over all numbers of quanta `n_j`. -/
noncomputable def crystalThermalMean (o : κ → Oscillator) (T : ℝ) (k : κ → ℝ) : ℂ :=
  ∑' n : κ → ℕ, ∏ j, ((1 - boltzmannFactor (o j) T) * boltzmannFactor (o j) T ^ n j : ℝ)
    * ⟪eigenbasis (o j) (n j), recoilPhase (k j) (eigenbasis (o j) (n j))⟫_ℂ

private theorem summable_thermal_term (o : Oscillator) (hT : 0 < T) (k : ℝ) :
    Summable fun n : ℕ => ‖(((1 - boltzmannFactor o T) * boltzmannFactor o T ^ n : ℝ) : ℂ)
      * ⟪eigenbasis o n, recoilPhase k (eigenbasis o n)⟫_ℂ‖ := by
  have hq := boltzmannFactor_pos o T
  have hq1 := boltzmannFactor_lt_one o hT
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (((summable_geometric_of_lt_one hq.le hq1).mul_left (1 - boltzmannFactor o T)).mul_right
      ‖recoilPhase k‖)
  have h1 : ‖eigenbasis o n‖ = 1 := (eigenbasis o).orthonormal.1 n
  have h0 : 0 ≤ (1 - boltzmannFactor o T) * boltzmannFactor o T ^ n :=
    mul_nonneg (sub_pos.2 hq1).le (pow_nonneg hq.le _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) h0
  rw [h1, one_mul]
  simpa [h1] using (recoilPhase k).le_opNorm (eigenbasis o n)

/-- The modes are independent: the average is the product of the averages. -/
theorem crystalThermalMean_eq_prod (o : κ → Oscillator) (hT : 0 < T) (k : κ → ℝ) :
    crystalThermalMean o T k = ∏ j, oscillatorThermalMean (o j) T (recoilPhase (k j)) :=
  (hasSum_pi_prod_of_summable_norm fun j => summable_thermal_term (o j) hT (k j)).tsum_eq

/-- The oscillator of one mode. -/
noncomputable def modeOscillator {M ω hbar : ℝ} (hM : 0 < M) (hω : 0 < ω) (hh : 0 < hbar) :
    Oscillator :=
  ⟨M, ω, hbar, hM, hω, hh⟩

omit [Fintype κ] in
private theorem amplitude_oscillator (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j)
    (k : ℝ) (e : κ → ℝ) (j : κ) :
    (k * e j * (modeOscillator hM (hω j) hh).length) ^ 2 / 2
      = ‖recoilAmplitude M hbar k e ω j‖ ^ 2 := by
  have h : (modeOscillator hM (hω j) hh).length ^ 2 = hbar / (M * ω j) :=
    (modeOscillator hM (hω j) hh).length_sq
  have h2 := norm_sq_recoilAmplitude_apply (e := e) k hM hh hω j
  rw [recoilEnergy] at h2
  have := hM.ne'
  have := (hω j).ne'
  have := hh.ne'
  rw [mul_pow, h]
  field_simp at h2 ⊢
  linear_combination -h2

/-- **The thermal average of `e^{ik·x}`** in a harmonic crystal with finitely many modes is
`e^{-W}`, `2W = ∑_j |f_j|² coth(ħω_j/2T)`. -/
theorem crystalThermalMean_eq (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) (hT : 0 < T)
    (k : ℝ) (e : κ → ℝ) :
    crystalThermalMean (fun j => modeOscillator hM (hω j) hh) T (fun j => k * e j)
      = Real.exp (-(debyeWallerExponent M hbar k e ω T / 2)) := by
  rw [crystalThermalMean_eq_prod _ hT, debyeWallerExponent, Finset.sum_div,
    ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [oscillatorThermalMean_recoilPhase _ hT, amplitude_oscillator hM hh hω, thermalCoth, neg_div]
  rfl

/-- **The weight of the elastic line** is `e^{-2W}`. -/
theorem norm_sq_crystalThermalMean (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) (hT : 0 < T)
    (k : ℝ) (e : κ → ℝ) :
    ‖crystalThermalMean (fun j => modeOscillator hM (hω j) hh) T (fun j => k * e j)‖ ^ 2
      = Real.exp (-debyeWallerExponent M hbar k e ω T) := by
  rw [crystalThermalMean_eq hM hh hω hT, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 1
  ring

/-- The probability that the recoil leaves every mode in its level is at least `e^{-2W}`. -/
theorem exp_neg_debyeWallerExponent_le (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j)
    (hT : 0 < T) (k : ℝ) (e : κ → ℝ) :
    Real.exp (-debyeWallerExponent M hbar k e ω T)
      ≤ ∏ j, ∑' n : ℕ, (1 - boltzmannFactor (modeOscillator hM (hω j) hh) T)
          * boltzmannFactor (modeOscillator hM (hω j) hh) T ^ n
          * ‖⟪eigenbasis (modeOscillator hM (hω j) hh) n, recoilPhase (k * e j)
              (eigenbasis (modeOscillator hM (hω j) hh) n)⟫_ℂ‖ ^ 2 := by
  rw [← norm_sq_crystalThermalMean hM hh hω hT, crystalThermalMean_eq_prod _ hT, norm_prod,
    ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun j _ => sq_nonneg _)
    fun j _ => norm_sq_oscillatorThermalMean_le _ hT _

/-- The exponent grows with the temperature: the elastic line becomes weaker. -/
theorem debyeWallerExponent_monotoneOn (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) (M k : ℝ)
    (e : κ → ℝ) : MonotoneOn (debyeWallerExponent M hbar k e ω) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := mul_pos hh (hω j)
  refine thermalCoth_antitoneOn (div_pos h (mul_pos two_pos hb'))
    (div_pos h (mul_pos two_pos ha')) ?_
  exact div_le_div_of_nonneg_left h.le (mul_pos two_pos ha')
    (mul_le_mul_of_nonneg_left hab zero_le_two)

/-- For `T → 0` the exponent is that of the ground state, `∑_j |f_j|²`. -/
theorem tendsto_debyeWallerExponent_zero (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) (M k : ℝ)
    (e : κ → ℝ) :
    Tendsto (debyeWallerExponent M hbar k e ω) (𝓝[>] 0)
      (𝓝 (‖recoilAmplitude M hbar k e ω‖ ^ 2)) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine tendsto_finsetSum _ fun j _ => ?_
  have h : Tendsto (fun T : ℝ => hbar * ω j / (2 * T)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (half_pos (mul_pos hh (hω j)))).congr fun T => ?_
    ring
  simpa using (tendsto_thermalCoth_atTop.comp h).const_mul
    (‖recoilAmplitude M hbar k e ω j‖ ^ 2)

/-- **For `T → 0`** the weight of the elastic line is the fraction without recoil of a crystal in
its ground state (`RecoilFreeEmission.lean`). -/
theorem tendsto_norm_sq_crystalThermalMean_zero (hM : 0 < M) (hh : 0 < hbar)
    (hω : ∀ j, 0 < ω j) (k : ℝ) (e : κ → ℝ) :
    Tendsto (fun T => ‖crystalThermalMean (fun j => modeOscillator hM (hω j) hh) T
        (fun j => k * e j)‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖⟪vacuum (EuclideanSpace ℂ κ),
        weyl (recoilAmplitude M hbar k e ω) (vacuum (EuclideanSpace ℂ κ))⟫_ℂ‖ ^ 2)) := by
  rw [norm_sq_inner_vacuum_weyl]
  refine ((tendsto_debyeWallerExponent_zero hh hω M k e).neg.rexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [norm_sq_crystalThermalMean hM hh hω hT]

/-! ### Debye's density of modes -/

/-- **Debye's exponent** `2W` at the temperature `T`: the sum over the modes with the density
`3ω²/ω_D³` on `[0, ω_D]`, `e_j² E_R/(ħω_j)` taking the place of `|f_j|²`. -/
noncomputable def debyeExponent (E hbar ωD T : ℝ) : ℝ :=
  ∫ ω in (0 : ℝ)..ωD,
    3 * ω ^ 2 / ωD ^ 3 * (E / (hbar * ω)) * thermalCoth (hbar * ω / (2 * T))

private theorem mul_bose_le_one {x : ℝ} (hx : 0 ≤ x) : x * bose x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
  rw [bose, ← div_eq_mul_inv, div_le_one h]
  linarith [Real.add_one_le_exp x]

private theorem exp_neg_le_mul_bose {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x * bose x := by
  have h : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [bose, ← div_eq_mul_inv, le_div_iff₀ h]
  linear_combination h1 + Real.add_one_le_exp (-x)

private theorem intervalIntegrable_mul_bose {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun x => x * bose x) volume 0 u := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
  · have h : Measurable fun x : ℝ => x * bose x := by
      unfold bose
      fun_prop
    exact h.aestronglyMeasurable
  · rw [uIoc_of_le hu]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ bose x :=
      inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp hx.1.le))
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le h0)]
    exact mul_bose_le_one hx.1.le

/-- **The Debye–Waller exponent of Debye's model**, with `θ = ħω_D`:
`2W = (3E_R/(2θ)) (1 + 4 (T/θ)² ∫₀^{θ/T} x/(eˣ - 1) dx)`. -/
theorem debyeExponent_eq (E : ℝ) {hbar ωD T : ℝ} (hh : 0 < hbar) (hD : 0 < ωD) (hT : 0 < T) :
    debyeExponent E hbar ωD T
      = 3 * E / (2 * (hbar * ωD))
        * (1 + 4 * (T / (hbar * ωD)) ^ 2 * ∫ x in (0 : ℝ)..(hbar * ωD / T), x * bose x) := by
  set c := hbar / T with hc
  have hc0 : 0 < c := div_pos hh hT
  have h : ∀ ω ∈ uIoc (0 : ℝ) ωD,
      3 * ω ^ 2 / ωD ^ 3 * (E / (hbar * ω)) * thermalCoth (hbar * ω / (2 * T))
        = 3 * E / (hbar * ωD ^ 3) * ω + 6 * E / (hbar * ωD ^ 3) / c * (c * ω * bose (c * ω)) := by
    intro ω hω
    rw [uIoc_of_le hD.le] at hω
    have hy : 0 < hbar * ω / (2 * T) := div_pos (mul_pos hh hω.1) (mul_pos two_pos hT)
    have e : 2 * (hbar * ω / (2 * T)) = c * ω := by
      rw [hc]
      field_simp
    have := hω.1.ne'
    have := hc0.ne'
    rw [thermalCoth_eq hy, e]
    field_simp
    ring
  have hi : IntervalIntegrable (fun ω => c * ω * bose (c * ω)) volume 0 ωD := by
    have := (intervalIntegrable_mul_bose (mul_nonneg hc0.le hD.le)).comp_mul_left (c := c)
    simpa [mul_div_cancel_left₀ _ hc0.ne'] using this
  rw [debyeExponent, intervalIntegral.integral_congr_ae (ae_of_all _ h),
    intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul _)
      (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_comp_mul_left (fun x => x * bose x) hc0.ne', mul_zero, smul_eq_mul]
  have e : c * ωD = hbar * ωD / T := by
    rw [hc]
    ring
  rw [e, hc]
  have := hh.ne'
  have := hD.ne'
  have := hT.ne'
  field_simp
  ring

private theorem integral_mul_bose_bounds {u : ℝ} (hu : 0 < u) :
    u * Real.exp (-u) ≤ ∫ x in (0 : ℝ)..u, x * bose x ∧ ∫ x in (0 : ℝ)..u, x * bose x ≤ u := by
  have hi := intervalIntegrable_mul_bose hu.le
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hu.le
      (intervalIntegrable_const (c := Real.exp (-u))) hi fun x hx =>
        (Real.exp_le_exp.2 (neg_le_neg hx.2.le)).trans (exp_neg_le_mul_bose hx.1)
    simpa using h
  · have h := intervalIntegral.integral_mono_on hu.le hi
      (intervalIntegrable_const (c := (1 : ℝ))) fun x hx => mul_bose_le_one hx.1
    simpa using h

/-- For `T → 0` Debye's exponent is that of the ground state, `3E_R/(2ħω_D)` (`integral_debye`). -/
theorem tendsto_debyeExponent_zero (E : ℝ) {hbar ωD : ℝ} (hh : 0 < hbar) (hD : 0 < ωD) :
    Tendsto (debyeExponent E hbar ωD) (𝓝[>] 0) (𝓝 (3 * E / (2 * hbar * ωD))) := by
  set θ := hbar * ωD with hθ
  have hθ0 : 0 < θ := mul_pos hh hD
  have h : Tendsto (fun T => (T / θ) ^ 2 * ∫ x in (0 : ℝ)..(θ / T), x * bose x) (𝓝[>] 0)
      (𝓝 0) := by
    have hl : Tendsto (fun T : ℝ => T / θ) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_id (α := ℝ) (x := 𝓝 0)).div_const θ).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      have hu := div_pos hθ0 hT
      exact mul_nonneg (sq_nonneg _)
        ((mul_nonneg hu.le (Real.exp_pos _).le).trans (integral_mul_bose_bounds hu).1)
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      refine (mul_le_mul_of_nonneg_left (integral_mul_bose_bounds (div_pos hθ0 hT)).2
        (sq_nonneg _)).trans_eq ?_
      have := hθ0.ne'
      have := hT.ne'
      field_simp
  have h2 := ((h.const_mul 4).const_add 1).const_mul (3 * E / (2 * θ))
  rw [mul_zero, add_zero, mul_one] at h2
  have e : 3 * E / (2 * hbar * ωD) = 3 * E / (2 * θ) := by
    rw [hθ, mul_assoc]
  rw [e]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [debyeExponent_eq E hh hD hT, ← hθ, mul_assoc 4]

/-- **At high temperatures** Debye's exponent grows linearly: `2W/T → 6E_R/θ²`, `θ = ħω_D`. -/
theorem tendsto_debyeExponent_div_atTop (E : ℝ) {hbar ωD : ℝ} (hh : 0 < hbar) (hD : 0 < ωD) :
    Tendsto (fun T => debyeExponent E hbar ωD T / T) atTop
      (𝓝 (6 * E / (hbar * ωD) ^ 2)) := by
  set θ := hbar * ωD with hθ
  have hθ0 : 0 < θ := mul_pos hh hD
  have hu : Tendsto (fun T : ℝ => θ / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun T => T / θ * ∫ x in (0 : ℝ)..(θ / T), x * bose x) atTop (𝓝 1) := by
    have hl : Tendsto (fun T : ℝ => Real.exp (-(θ / T))) atTop (𝓝 1) := by
      simpa using hu.neg.rexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (integral_mul_bose_bounds (div_pos hθ0 hT)).1 (div_nonneg hT.le hθ0.le))
      have := hθ0.ne'
      have := hT.ne'
      field_simp
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine (mul_le_mul_of_nonneg_left (integral_mul_bose_bounds (div_pos hθ0 hT)).2
        (div_nonneg hT.le hθ0.le)).trans_eq ?_
      have := hθ0.ne'
      have := hT.ne'
      field_simp
  have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (3 * E / (2 * θ))).add
    (h.const_mul (6 * E / θ ^ 2))
  rw [mul_zero, zero_add, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [debyeExponent_eq E hh hD hT, ← hθ]
  have := hθ0.ne'
  have := hT.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.NeutronScattering
