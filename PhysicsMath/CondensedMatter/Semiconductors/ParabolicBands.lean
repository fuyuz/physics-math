module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.CondensedMatter.Electrons.FreeElectronGas
public import PhysicsMath.CondensedMatter.Semiconductors.Carriers

/-!
# Parabolic bands: the intrinsic density

Near its edges a band behaves like free particles with an effective mass: the densities of states
are those of `freeDensity`, `(1/2π²) (2m/ħ²)^{3/2} √(ε - E_c)` for the electrons with the mass
`m_e` and `(1/2π²) (2m_h/ħ²)^{3/2} √(E_v - ε)` for the holes. Then

`n_B = N_c e^{-(E_c - μ)/T}`, `p_B = N_v e^{-(μ - E_v)/T}`, `N_c = 2 (m_e T/(2πħ²))^{3/2}`,

and `n_i² = N_c N_v e^{-E_g/T}`: the intrinsic density is exponentially small and activated with
**half the gap**. In a pure semiconductor the chemical potential lies in the middle of the gap for
equal masses, and in general moves away from the lighter band by `(3/4) T log(m_h/m_e)`.

## Physical assumptions
- Those of `Carriers.lean`; parabolic bands (the effective-mass approximation), an input.

## Main results
- `boltzmannElectronDensity_parabolic`, `boltzmannHoleDensity_parabolic`
- `intrinsicDensity_sq_parabolic`: `n_i² = N_c N_v e^{-E_g/T}`
- `tendsto_mul_log_intrinsicDensity`: `T log n_i → -E_g/2`
- `electronDensity_eq_holeDensity_middle`: for `m_e = m_h`, `μ_i` is the middle of the gap
- `tendsto_intrinsicPotential`: `(μ_i - (E_c + E_v)/2)/T → (3/4) log(m_h/m_e)`

## References
- A. H. Wilson, *The theory of electronic semi-conductors*, Proc. R. Soc. Lond. A **133**, 458
  (1931)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Topology

/-- A density of states stays one when the energies are shifted. -/
theorem isDensityOfStates_comp_sub {g : ℝ → ℝ} (hg : IsDensityOfStates g) (E : ℝ) :
    IsDensityOfStates fun ε => g (ε - E) := by
  obtain ⟨C, p, h⟩ := hg.growth
  obtain ⟨b, hb⟩ := hg.cutoff
  refine ⟨⟨hg.measurable.comp (measurable_sub_const E),
    ⟨C * (1 + |E|) ^ p, p, fun x => ?_⟩, b + E, fun x hx => hb _ (by linarith)⟩,
    fun ε => hg.nonneg _⟩
  have hC := growth_const_nonneg h
  have le : 1 + |x - E| ≤ (1 + |E|) * (1 + |x|) := by
    have := abs_sub x E
    nlinarith [abs_nonneg x, abs_nonneg E, mul_nonneg (abs_nonneg x) (abs_nonneg E)]
  rw [mul_assoc, ← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le p) hC)

theorem freeDensity_one_of_neg {m ħ ε : ℝ} (h : ε < 0) : freeDensity 1 m ħ ε = 0 := by
  rw [freeDensity, sqrt_eq_zero_of_nonpos h.le, mul_zero]

theorem not_ae_zero_freeDensity {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (E : ℝ) :
    ¬(fun ε => freeDensity 1 m ħ (ε - E)) =ᵐ[volume] 0 := by
  intro h
  have pos : 0 < volume (Ioo E (E + 1)) := by simp
  refine pos.ne' (measure_mono_null (fun ε hε => ?_) (ae_iff.1 h))
  have : 0 < √(ε - E) := sqrt_pos.2 (sub_pos.2 hε.1)
  have : 0 < √(2 * m) := sqrt_pos.2 (by positivity)
  have : 0 < freeDensity 1 m ħ (ε - E) := by
    unfold freeDensity
    positivity
  exact this.ne'

/-- Two parabolic bands with the effective masses `m_e` of the electrons and `m_h` of the
holes. -/
noncomputable def parabolicBands (me mh ħ Ec Ev : ℝ) (hme : 0 < me) (hmh : 0 < mh) (hħ : 0 < ħ)
    (gap : Ev < Ec) : TwoBands where
  gc ε := freeDensity 1 me ħ (ε - Ec)
  gv ε := freeDensity 1 mh ħ (Ev - ε)
  Ec := Ec
  Ev := Ev
  conduction := isDensityOfStates_comp_sub (isDensityOfStates_free zero_le_one hħ.le me) Ec
  valence := by
    simpa only [sub_neg_eq_add, add_comm Ev] using
      isDensityOfStates_comp_sub (isDensityOfStates_free zero_le_one hħ.le mh) (-Ev)
  gc_eq_zero ε h := freeDensity_one_of_neg (sub_neg.2 h)
  gv_eq_zero ε h := freeDensity_one_of_neg (sub_neg.2 h)
  gap := gap
  gc_ne := not_ae_zero_freeDensity hme hħ Ec
  gv_ne := by
    simpa only [sub_neg_eq_add, add_comm Ev] using not_ae_zero_freeDensity hmh hħ (-Ev)

/-- The **effective density of states** `N = 2 (m T/(2πħ²))^{3/2}` of a parabolic band. -/
noncomputable def effectiveDensity (m ħ T : ℝ) : ℝ := 2 * √(m * T / (2 * π * ħ ^ 2)) ^ 3

theorem effectiveDensity_pos {m ħ T : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) :
    0 < effectiveDensity m ħ T := by
  have : 0 < √(m * T / (2 * π * ħ ^ 2)) := sqrt_pos.2 (by positivity)
  unfold effectiveDensity
  positivity

/-- Boltzmann's integral for the density of states `√(ε - E)`. -/
private theorem boltzmannIntegral_freeDensity {m ħ T : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (hT : 0 < T) (E μ : ℝ) :
    boltzmannIntegral (fun ε => freeDensity 1 m ħ (ε - E)) μ T
      = effectiveDensity m ħ T * exp (-((E - μ) / T)) := by
  set c := (√(2 * m) / ħ) ^ 3 / (2 * π ^ 2) with hc
  have shift : boltzmannIntegral (fun ε => freeDensity 1 m ħ (ε - E)) μ T
      = ∫ x, freeDensity 1 m ħ x * exp (-((x + E - μ) / T)) := by
    rw [boltzmannIntegral, ← integral_add_right_eq_self _ E]
    simp only [add_sub_cancel_right]
  have half : ∫ x, freeDensity 1 m ħ x * exp (-((x + E - μ) / T))
      = c * exp (-((E - μ) / T)) * ∫ x in Ioi (0 : ℝ), x ^ ((3 / 2 : ℝ) - 1)
        * exp (-(T⁻¹ * x)) := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      fun x (hx : x ∉ Ioi 0) => by
        rw [freeDensity, sqrt_eq_zero_of_nonpos (not_lt.1 hx), mul_zero, zero_mul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have e : exp (-((x + E - μ) / T)) = exp (-((E - μ) / T)) * exp (-(T⁻¹ * x)) := by
      rw [← exp_add]
      ring_nf
    rw [freeDensity, one_mul, ← hc, e, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  have gamma : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have pow : (T : ℝ) ^ (3 / 2 : ℝ) = √T ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hT.le]
    norm_num
  rw [shift, half, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (inv_pos.2 hT), one_div,
    inv_inv, gamma, pow]
  have key : c * √T ^ 3 * (√π / 2) = effectiveDensity m ħ T := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have hπ : √π ^ 2 = π := sq_sqrt pi_pos.le
    have r : √(m * T / (2 * π * ħ ^ 2)) = √m * √T / (√2 * √π * ħ) := by
      rw [sqrt_div (by positivity), sqrt_mul hm.le, sqrt_mul (by positivity),
        sqrt_mul zero_le_two, sqrt_sq hħ.le]
    have h0 : 0 < √2 := sqrt_pos.2 two_pos
    have h1 : 0 < √π := sqrt_pos.2 pi_pos
    rw [hc, effectiveDensity, r, sqrt_mul zero_le_two]
    field_simp
    rw [show √2 ^ 6 = (√2 ^ 2) ^ 3 by ring, show √π ^ 4 = (√π ^ 2) ^ 2 by ring, h2, hπ]
  rw [← key]
  ring

variable {me mh ħ Ec Ev T : ℝ} {hme : 0 < me} {hmh : 0 < mh} {hħ : 0 < ħ} {gap : Ev < Ec}

/-- `n_B = N_c e^{-(E_c - μ)/T}`. -/
theorem boltzmannElectronDensity_parabolic (μ : ℝ) (hT : 0 < T) :
    boltzmannElectronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ T
      = effectiveDensity me ħ T * exp (-((Ec - μ) / T)) :=
  boltzmannIntegral_freeDensity hme hħ hT Ec μ

/-- `p_B = N_v e^{-(μ - E_v)/T}`. -/
theorem boltzmannHoleDensity_parabolic (μ : ℝ) (hT : 0 < T) :
    boltzmannHoleDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ T
      = effectiveDensity mh ħ T * exp (-((μ - Ev) / T)) := by
  rw [show μ - Ev = -Ev - -μ by ring,
    ← boltzmannIntegral_freeDensity hmh hħ hT (-Ev) (-μ), boltzmannHoleDensity]
  simp only [parabolicBands, sub_neg_eq_add, add_comm Ev]

/-- **`n_i² = N_c N_v e^{-E_g/T}`.** -/
theorem intrinsicDensity_sq_parabolic (hT : 0 < T) :
    intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) T ^ 2
      = effectiveDensity me ħ T * effectiveDensity mh ħ T * exp (-((Ec - Ev) / T)) := by
  rw [← boltzmann_massAction _ 0 hT, boltzmannElectronDensity_parabolic 0 hT,
    boltzmannHoleDensity_parabolic 0 hT, mul_mul_mul_comm, ← exp_add]
  ring_nf

/-- **The intrinsic density is activated with half the gap**: `T log n_i → -E_g/2`. -/
theorem tendsto_mul_log_intrinsicDensity :
    Tendsto (fun T => T * log (intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) T))
      (𝓝[>] 0) (𝓝 (-(Ec - Ev) / 2)) := by
  set K := effectiveDensity me ħ 1 * effectiveDensity mh ħ 1 with hK
  have K0 : 0 < K :=
    mul_pos (effectiveDensity_pos hme hħ one_pos) (effectiveDensity_pos hmh hħ one_pos)
  have scale : ∀ m T : ℝ, 0 < T → effectiveDensity m ħ T = effectiveDensity m ħ 1 * √T ^ 3 := by
    intro m T hT
    rw [effectiveDensity, effectiveDensity, show m * T / (2 * π * ħ ^ 2)
        = m * 1 / (2 * π * ħ ^ 2) * T by ring, sqrt_mul' _ hT.le]
    ring
  have value : ∀ T, 0 < T →
      T * log (intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) T)
        = T * log K / 2 + 3 / 2 * (T * log T) + -(Ec - Ev) / 2 := by
    intro T hT
    have sq : intrinsicDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) T ^ 2
        = K * T ^ 3 * exp (-((Ec - Ev) / T)) := by
      rw [intrinsicDensity_sq_parabolic hT, scale me T hT, scale mh T hT, hK]
      have : √T ^ 6 = T ^ 3 := by
        rw [show √T ^ 6 = (√T ^ 2) ^ 3 by ring, sq_sqrt hT.le]
      rw [← this]
      ring
    have h := congrArg log sq
    rw [log_pow, log_mul (by positivity) (exp_pos _).ne', log_mul K0.ne' (by positivity),
      log_pow, log_exp] at h
    push_cast at h
    have h' : T * ((Ec - Ev) / T) = Ec - Ev := mul_div_cancel₀ _ hT.ne'
    linear_combination (T / 2) * h - h' / 2
  have lim : Tendsto (fun T : ℝ => T * log K / 2 + 3 / 2 * (T * log T) + -(Ec - Ev) / 2)
      (𝓝[>] 0) (𝓝 (0 * log K / 2 + 3 / 2 * (0 * log 0) + -(Ec - Ev) / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ 0)
    have := continuous_mul_log
    fun_prop
  simp only [zero_mul, zero_div, mul_zero, zero_add] at lim
  exact lim.congr' (eventually_mem_nhdsWithin.mono fun T hT => (value T hT).symm)

/-! ### The pure semiconductor -/

/-- **For equal masses the chemical potential of a pure semiconductor is the middle of the gap**,
at every temperature. -/
theorem electronDensity_eq_holeDensity_middle (T : ℝ) :
    electronDensity (parabolicBands me me ħ Ec Ev hme hme hħ gap) ((Ec + Ev) / 2) T
      = holeDensity (parabolicBands me me ħ Ec Ev hme hme hħ gap) ((Ec + Ev) / 2) T := by
  rw [holeDensity_eq_fermiIntegral, electronDensity, fermiIntegral, fermiIntegral,
    ← integral_add_right_eq_self _ (Ec + Ev)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [parabolicBands]
  ring_nf

/-- `e^{-d/T} → 0` as `T → 0+`. -/
private theorem tendsto_exp_neg_div {d : ℝ} (d0 : 0 < d) :
    Tendsto (fun T : ℝ => exp (-(d / T))) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
  exact (tendsto_inv_nhdsGT_zero.const_mul_atTop d0).congr fun T => (div_eq_mul_inv d T).symm

/-- `log (n_B/p_B)` of two parabolic bands: a constant and twice the distance of the chemical
potential from the middle of the gap in units of `T`. -/
private theorem log_boltzmann_div {T : ℝ} (hT : 0 < T) (ν : ℝ) :
    log (boltzmannElectronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) ν T
        / boltzmannHoleDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) ν T)
      = log (effectiveDensity me ħ 1 / effectiveDensity mh ħ 1)
        + 2 * ((ν - (Ec + Ev) / 2) / T) := by
  have scale : ∀ m : ℝ, effectiveDensity m ħ T = effectiveDensity m ħ 1 * √T ^ 3 := by
    intro m
    rw [effectiveDensity, effectiveDensity, show m * T / (2 * π * ħ ^ 2)
        = m * 1 / (2 * π * ħ ^ 2) * T by ring, sqrt_mul' _ hT.le]
    ring
  have hs : √T ^ 3 ≠ 0 := pow_ne_zero _ (sqrt_pos.2 hT).ne'
  have he := (effectiveDensity_pos hme hħ one_pos).ne'
  have hh := (effectiveDensity_pos hmh hħ one_pos).ne'
  rw [boltzmannElectronDensity_parabolic ν hT, boltzmannHoleDensity_parabolic ν hT, scale,
    scale, mul_div_mul_comm, mul_div_mul_right _ _ hs, ← exp_sub,
    log_mul (div_ne_zero he hh) (exp_pos _).ne', log_exp]
  ring

/-- The ratio of the effective densities of states is `(m_h/m_e)^{-3/2}`. -/
private theorem log_effectiveDensity_div {me mh ħ : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hħ : 0 < ħ) :
    log (effectiveDensity me ħ 1 / effectiveDensity mh ħ 1) = -(3 / 2) * log (mh / me) := by
  have e : effectiveDensity me ħ 1 / effectiveDensity mh ħ 1 = √(mh / me) ^ (-3 : ℤ) := by
    have h1 : √(me * 1 / (2 * π * ħ ^ 2)) = √me * √(1 / (2 * π * ħ ^ 2)) := by
      rw [← sqrt_mul hme.le]
      ring_nf
    have h2 : √(mh * 1 / (2 * π * ħ ^ 2)) = √mh * √(1 / (2 * π * ħ ^ 2)) := by
      rw [← sqrt_mul hmh.le]
      ring_nf
    have h3 : 0 < √(1 / (2 * π * ħ ^ 2)) := sqrt_pos.2 (by positivity)
    have h4 := sqrt_pos.2 hme
    have h5 := sqrt_pos.2 hmh
    rw [effectiveDensity, effectiveDensity, h1, h2, sqrt_div hmh.le, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp
  rw [e, log_zpow, log_sqrt (div_pos hmh hme).le]
  push_cast
  ring

/-- In a pure semiconductor at low temperature the chemical potential stays in the middle half of
the gap. -/
private theorem eventually_abs_sub_midgap_le {μ : ℝ → ℝ}
    (h : ∀ᶠ T in 𝓝[>] 0, electronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) (μ T) T
      = holeDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) (μ T) T) :
    ∀ᶠ T in 𝓝[>] 0, |μ T - (Ec + Ev) / 2| ≤ (Ec - Ev) / 4 := by
  set B := parabolicBands me mh ħ Ec Ev hme hmh hħ gap
  set d := (Ec - Ev) / 4 with hd
  have d0 : 0 < d := by linarith
  set r := log (effectiveDensity me ħ 1 / effectiveDensity mh ħ 1) with hr
  have ratio : ∀ T ν : ℝ, 0 < T →
      log (boltzmannElectronDensity B ν T / boltzmannHoleDensity B ν T)
        = r + 2 * ((ν - (Ec + Ev) / 2) / T) := fun _ ν hT => log_boltzmann_div hT ν
  have large : Tendsto (fun T : ℝ => 2 * (d / T)) (𝓝[>] 0) atTop := by
    exact ((tendsto_inv_nhdsGT_zero.const_mul_atTop d0).congr fun T =>
      (div_eq_mul_inv d T).symm).const_mul_atTop two_pos
  have big := large.eventually_gt_atTop (|r| + log 2)
  have half := (tendsto_exp_neg_div d0).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, big, half, self_mem_nhdsWithin] with T heq hbig hhalf (hT : 0 < T)
  have edge : ∀ a b : ℝ, 0 < b → (1 - exp (-(d / T))) * a ≤ b → 0 < a →
      log (a / b) ≤ log 2 := by
    intro a b hb hab ha
    refine log_le_log (div_pos ha hb) ?_
    rw [div_le_iff₀ hb]
    nlinarith
  have hlog2 : (0 : ℝ) ≤ log 2 := log_nonneg one_le_two
  rw [abs_le]
  constructor
  · by_contra hc
    have low : μ T ≤ (Ec + Ev) / 2 - d := by linarith [not_le.1 hc]
    set ν := (Ec + Ev) / 2 - d with hν
    have np : electronDensity B ν T ≥ holeDensity B ν T :=
      calc holeDensity B ν T ≤ holeDensity B (μ T) T :=
            (strictAnti_holeDensity B hT).antitone low
        _ = electronDensity B (μ T) T := heq.symm
        _ ≤ _ := (strictMono_electronDensity B hT).monotone low
    have err := boltzmannHoleDensity_sub_le B ν hT
    have le : exp (-((ν - B.Ev) / T)) = exp (-(d / T)) := by
      rw [show B.Ev = Ev from rfl, hν, hd]
      ring_nf
    rw [le] at err
    have := edge (boltzmannHoleDensity B ν T) (boltzmannElectronDensity B ν T)
      (boltzmannElectronDensity_pos B ν hT)
      (by linarith [electronDensity_le_boltzmann B ν hT]) (boltzmannHoleDensity_pos B ν hT)
    rw [← inv_div, log_inv, ratio T ν hT,
      show (ν - (Ec + Ev) / 2) / T = -(d / T) by rw [hν]; ring] at this
    linarith [le_abs_self r]
  · by_contra hc
    have high : (Ec + Ev) / 2 + d ≤ μ T := by linarith [not_le.1 hc]
    set ν := (Ec + Ev) / 2 + d with hν
    have pn : holeDensity B ν T ≥ electronDensity B ν T :=
      calc electronDensity B ν T ≤ electronDensity B (μ T) T :=
            (strictMono_electronDensity B hT).monotone high
        _ = holeDensity B (μ T) T := heq
        _ ≤ _ := (strictAnti_holeDensity B hT).antitone high
    have err := boltzmannElectronDensity_sub_le B ν hT
    have le : exp (-((B.Ec - ν) / T)) = exp (-(d / T)) := by
      rw [show B.Ec = Ec from rfl, hν, hd]
      ring_nf
    rw [le] at err
    have := edge (boltzmannElectronDensity B ν T) (boltzmannHoleDensity B ν T)
      (boltzmannHoleDensity_pos B ν hT)
      (by linarith [holeDensity_le_boltzmann B ν hT]) (boltzmannElectronDensity_pos B ν hT)
    rw [ratio T ν hT, show (ν - (Ec + Ev) / 2) / T = d / T by rw [hν]; ring] at this
    linarith [neg_abs_le r]

/-- **The chemical potential of a pure semiconductor**:
`(μ_i - (E_c + E_v)/2)/T → (3/4) log(m_h/m_e)`. -/
theorem tendsto_intrinsicPotential {μ : ℝ → ℝ}
    (h : ∀ᶠ T in 𝓝[>] 0, electronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) (μ T) T
      = holeDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) (μ T) T) :
    Tendsto (fun T => (μ T - (Ec + Ev) / 2) / T) (𝓝[>] 0) (𝓝 (3 / 4 * log (mh / me))) := by
  set B := parabolicBands me mh ħ Ec Ev hme hmh hħ gap
  set d := (Ec - Ev) / 4 with hd
  have d0 : 0 < d := by linarith
  have small := tendsto_exp_neg_div d0
  set r := log (effectiveDensity me ħ 1 / effectiveDensity mh ħ 1) with hr
  have ratio : ∀ T ν : ℝ, 0 < T →
      log (boltzmannElectronDensity B ν T / boltzmannHoleDensity B ν T)
        = r + 2 * ((ν - (Ec + Ev) / 2) / T) := fun _ ν hT => log_boltzmann_div hT ν
  have masses : r = -(3 / 2) * log (mh / me) := log_effectiveDensity_div hme hmh hħ
  have inside : ∀ᶠ T in 𝓝[>] 0, |μ T - (Ec + Ev) / 2| ≤ d := eventually_abs_sub_midgap_le h
  -- hence both densities approach Boltzmann's values
  have one : ∀ a b : ℝ → ℝ, (∀ᶠ T in 𝓝[>] 0, 0 < b T ∧ a T ≤ b T
      ∧ b T - a T ≤ exp (-(d / T)) * b T) → Tendsto (fun T => a T / b T) (𝓝[>] 0) (𝓝 1) := by
    intro a b hab
    have low : Tendsto (fun T : ℝ => 1 - exp (-(d / T))) (𝓝[>] 0) (𝓝 1) := by
      simpa using small.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (hab.mono fun T ⟨hb, _, herr⟩ => ?_) (hab.mono fun T ⟨hb, hle, _⟩ => ?_)
    · rw [le_div_iff₀ hb]
      linarith
    · exact (div_le_one hb).2 hle
  have far : ∀ᶠ T in 𝓝[>] 0, exp (-((Ec - μ T) / T)) ≤ exp (-(d / T))
      ∧ exp (-((μ T - Ev) / T)) ≤ exp (-(d / T)) := by
    filter_upwards [inside, self_mem_nhdsWithin] with T hin (hT : 0 < T)
    rw [abs_le] at hin
    constructor <;> refine exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hT.le))
    · linarith [hin.2]
    · linarith [hin.1]
  have nlim : Tendsto (fun T => electronDensity B (μ T) T / boltzmannElectronDensity B (μ T) T)
      (𝓝[>] 0) (𝓝 1) := by
    refine one _ _ ?_
    filter_upwards [far, self_mem_nhdsWithin] with T hf (hT : 0 < T)
    exact ⟨boltzmannElectronDensity_pos B _ hT, electronDensity_le_boltzmann B _ hT,
      (boltzmannElectronDensity_sub_le B _ hT).trans
        (mul_le_mul_of_nonneg_right hf.1 (boltzmannElectronDensity_pos B _ hT).le)⟩
  have plim : Tendsto (fun T => holeDensity B (μ T) T / boltzmannHoleDensity B (μ T) T)
      (𝓝[>] 0) (𝓝 1) := by
    refine one _ _ ?_
    filter_upwards [far, self_mem_nhdsWithin] with T hf (hT : 0 < T)
    exact ⟨boltzmannHoleDensity_pos B _ hT, holeDensity_le_boltzmann B _ hT,
      (boltzmannHoleDensity_sub_le B _ hT).trans
        (mul_le_mul_of_nonneg_right hf.2 (boltzmannHoleDensity_pos B _ hT).le)⟩
  have lim := (((plim.div nlim one_ne_zero).log (by norm_num)).sub_const r).div_const 2
  rw [div_one, log_one, zero_sub, masses] at lim
  rw [show 3 / 4 * log (mh / me) = -(-(3 / 2) * log (mh / me)) / 2 by ring]
  refine lim.congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with T heq (hT : 0 < T)
  have n0 := (electronDensity_pos B (μ T) hT).ne'
  have nB := (boltzmannElectronDensity_pos B (μ T) hT).ne'
  have pB := (boltzmannHoleDensity_pos B (μ T) hT).ne'
  have e : holeDensity B (μ T) T / boltzmannHoleDensity B (μ T) T
        / (electronDensity B (μ T) T / boltzmannElectronDensity B (μ T) T)
      = boltzmannElectronDensity B (μ T) T / boltzmannHoleDensity B (μ T) T := by
    rw [← heq]
    field_simp
  simp only [Pi.div_apply]
  rw [e, ratio T _ hT, masses]
  ring

end PhysicsMath.CondensedMatter.Semiconductors
