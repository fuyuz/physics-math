module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonLifetime

/-!
# The decay of the muon with the mass of the electron

With the mass `m_e` of the electron the rate of the decay of the muon is

`Γ = (G² m⁵/(192π³)) f(m_e²/m²)`, `f(x) = 1 - 8x + 8x³ - x⁴ - 12x² log x`.

## Physical assumptions
The golden rule (`Postulates.lean`), the free Dirac equation and Fermi's `V - A` coupling
(`muonAmplitude`); the neutrinos have no mass.

## Main definitions
- `electronMassFactor`: the function `f`

## Main results
- `isDecayRate_muon_electronMass_iff`: **the rate**

## Not covered
Radiative corrections, polarized muons.

## References
- L. Michel, *Interaction between four half-spin particles and the decay of the μ-meson*,
  Proc. Phys. Soc. A **63**, 514 (1950)
- R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, Phys. Rev. **109**, 193 (1958)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix MeasureTheory Filter Set Real PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The factor `f(x) = 1 - 8x + 8x³ - x⁴ - 12x² log x` by which the mass of the electron reduces
the rate, with `x = m_e²/m²`. -/
noncomputable def electronMassFactor (x : ℝ) : ℝ :=
  1 - 8 * x + 8 * x ^ 3 - x ^ 4 - 12 * x ^ 2 * log x

/-- An antiderivative of the spectrum of the electron at the total energy `T`. -/
private noncomputable def spectrumPrimitive (m T a : ℝ) : ℝ :=
  ((T ^ 2 + m ^ 2 - T * a) * shellRadius m a ^ 3
    - 3 / 2 * T * m ^ 2 * (a * shellRadius m a - m ^ 2 * log (a + shellRadius m a))) / 6

private theorem hasDerivAt_spectrumPrimitive {m a : ℝ} (hm : 0 < m) (ha : m < a) (T : ℝ) :
    HasDerivAt (spectrumPrimitive m T)
      (shellRadius m a * ((T - a) * (T * a - m ^ 2) / 2 - T * (a ^ 2 - m ^ 2) / 6)) a := by
  have h0 : 0 < a ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ ha hm.le two_ne_zero)
  set r := shellRadius m a with hr
  have hr0 : 0 < r := sqrt_pos.2 h0
  have hr2 : r ^ 2 = a ^ 2 - m ^ 2 := sq_sqrt h0.le
  have har : 0 < a + r := by linarith
  have hd : HasDerivAt (shellRadius m) (a / r) a := by
    have h := ((hasDerivAt_pow 2 a).sub_const (m ^ 2)).sqrt h0.ne'
    refine h.congr_deriv ?_
    rw [hr, shellRadius]
    norm_num
    rw [mul_div_mul_left _ _ two_ne_zero]
  have h1 := ((((hasDerivAt_id a).const_mul T).const_sub (T ^ 2 + m ^ 2)).mul (hd.pow 3))
  have h2 := ((hasDerivAt_id a).mul hd).sub
    ((((hasDerivAt_id a).add hd).log har.ne').const_mul (m ^ 2))
  have h := (h1.sub (h2.const_mul (3 / 2 * T * m ^ 2))).div_const 6
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Pi.add_apply, ← hr, Nat.cast_ofNat, mul_one, one_mul]
  have hlog : (1 + a / r) / (a + r) = 1 / r := by
    rw [div_eq_div_iff har.ne' hr0.ne']
    field_simp
    ring
  rw [hlog, show 3 - 1 = 2 from rfl]
  have hr4 : r ^ 4 = (a ^ 2 - m ^ 2) ^ 2 := by
    rw [← hr2]
    ring
  field_simp
  ring_nf
  rw [hr4, hr2]
  ring

/-- The integral of the spectrum at the total energy `T`. -/
private noncomputable def totalSpectrum (m T : ℝ) : ℝ :=
  spectrumPrimitive m T ((T ^ 2 + m ^ 2) / (2 * T)) - spectrumPrimitive m T m

private theorem shellRadius_endpoint {m T : ℝ} (hm : 0 < m) (hT : m ≤ T) :
    shellRadius m ((T ^ 2 + m ^ 2) / (2 * T)) = (T ^ 2 - m ^ 2) / (2 * T) := by
  have hT0 : 0 < T := hm.trans_le hT
  have h1 : ((T ^ 2 + m ^ 2) / (2 * T)) ^ 2 - m ^ 2 = ((T ^ 2 - m ^ 2) / (2 * T)) ^ 2 := by
    field_simp
    ring
  have h2 : m ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hm.le hT 2
  rw [shellRadius, h1, sqrt_sq (div_nonneg (sub_nonneg.2 h2) (by positivity))]

private theorem totalSpectrum_eq {m T : ℝ} (hm : 0 < m) (hT : m ≤ T) :
    totalSpectrum m T
      = ((T ^ 2 + m ^ 2) / 2 * ((T ^ 2 - m ^ 2) / (2 * T)) ^ 3
        - 3 / 2 * T * m ^ 2 * ((T ^ 2 + m ^ 2) / (2 * T) * ((T ^ 2 - m ^ 2) / (2 * T))
          - m ^ 2 * log (T / m))) / 6 := by
  have hT0 : 0 < T := hm.trans_le hT
  have h0 : shellRadius m m = 0 := by rw [shellRadius, sub_self, sqrt_zero]
  have h1 : (T ^ 2 + m ^ 2) / (2 * T) + (T ^ 2 - m ^ 2) / (2 * T) = T := by
    field_simp
    ring
  have h2 : T ^ 2 + m ^ 2 - T * ((T ^ 2 + m ^ 2) / (2 * T)) = (T ^ 2 + m ^ 2) / 2 := by
    field_simp
    ring
  rw [totalSpectrum, spectrumPrimitive, spectrumPrimitive, shellRadius_endpoint hm hT, h0, h1, h2,
    add_zero, log_div hT0.ne' hm.ne']
  ring

private theorem continuousOn_totalSpectrum {m : ℝ} (hm : 0 < m) :
    ContinuousOn (totalSpectrum m) (Ici m) := by
  have h0 : ∀ T ∈ Ici m, 2 * T ≠ 0 := fun T hT => (mul_pos two_pos (hm.trans_le hT)).ne'
  have h1 : ∀ T ∈ Ici m, T / m ≠ 0 := fun T hT => (div_pos (hm.trans_le hT) hm).ne'
  refine ContinuousOn.congr ?_ fun T hT => totalSpectrum_eq hm hT
  fun_prop (disch := assumption)

/-- The integral over the triangle of the energies of the squared amplitude, with the mass of the
electron. -/
private theorem electron_integral {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (E : ℝ) (hE : m ≤ E) :
    ∫⁻ e in energyTriangle 0 m 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
        ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2 - m ^ 2))
      = ENNReal.ofReal (∫ T in m..E, c * totalSpectrum m T)
      ∧ 0 ≤ ∫ T in m..E, c * totalSpectrum m T := by
  set F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun e =>
    ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2 - m ^ 2)) with hF
  have hFm : Measurable F := Measurable.ennreal_ofReal (by fun_prop)
  set top : ℝ → ℝ := fun T => (T ^ 2 + m ^ 2) / (2 * T) with htop
  set r : ℝ → ℝ := shellRadius m with hr
  -- the region
  have hreg : ∫⁻ e in energyTriangle 0 m 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E}, F e
      = ∫⁻ T in Icc m E, ∫⁻ a in Icc m (top T),
          ∫⁻ b in Icc ((T - a - r a) / 2) ((T - a + r a) / 2), F (b, a, T - a - b) := by
    refine setLIntegral_total_energy ((measurableSet_energyTriangle 0 m 0).inter
      (measurableSet_le (by fun_prop) measurable_const)) measurableSet_Icc
      (fun _ => measurableSet_Icc) (fun _ _ => measurableSet_Icc) (fun T a b => ?_) hFm
    have h : b + a + (T - a - b) = T := by ring
    rw [mem_inter_iff, mem_energyTriangle_one_mass_iff hm,
      show (b, a, T - a - b) ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} ↔ T ≤ E by
        rw [mem_ofPred_eq, h]]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  -- the energies of the electron and the antineutrino
  have hinner : ∀ T ∈ Icc m E, ∫⁻ a in Icc m (top T),
      ∫⁻ b in Icc ((T - a - r a) / 2) ((T - a + r a) / 2), F (b, a, T - a - b)
      = ENNReal.ofReal (c * totalSpectrum m T) ∧ 0 ≤ c * totalSpectrum m T := by
    intro T hT
    have hTm : m ≤ T := hT.1
    have hT0 : 0 < T := hm.trans_le hTm
    have htm : m ≤ top T := by
      rw [htop]
      simp only
      rw [le_div_iff₀ (mul_pos two_pos hT0)]
      nlinarith [sq_nonneg (T - m)]
    set w : ℝ → ℝ := fun a => c * (r a * ((T - a) * (T * a - m ^ 2) / 2
      - T * (a ^ 2 - m ^ 2) / 6)) with hw
    have hwc : Continuous w := by
      rw [hw, hr]
      fun_prop
    have hfacts : ∀ a ∈ Icc m (top T), 0 ≤ r a ∧ r a ^ 2 = a ^ 2 - m ^ 2 ∧ a + r a ≤ T := by
      intro a ha
      have h2 : 0 ≤ a ^ 2 - m ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hm.le ha.1 2)
      have h3 : r a ^ 2 = a ^ 2 - m ^ 2 := sq_sqrt h2
      have h4 : a * (2 * T) ≤ T ^ 2 + m ^ 2 := (le_div_iff₀ (mul_pos two_pos hT0)).1 ha.2
      have haT : a ≤ T := by nlinarith
      have h5 : r a ≤ T - a := by
        refine (pow_le_pow_iff_left₀ (sqrt_nonneg _) (sub_nonneg.2 haT) two_ne_zero).1 ?_
        rw [sq_sqrt h2]
        nlinarith
      exact ⟨sqrt_nonneg _, h3, by linarith⟩
    have hb : ∀ a ∈ Icc m (top T),
        ∫⁻ b in Icc ((T - a - r a) / 2) ((T - a + r a) / 2), F (b, a, T - a - b)
          = ENNReal.ofReal (w a) ∧ 0 ≤ w a := by
      intro a ha
      obtain ⟨hr0, hr2, hrT⟩ := hfacts a ha
      have hle : (T - a - r a) / 2 ≤ (T - a + r a) / 2 := by linarith
      have h1 : ∀ b : ℝ, F (b, a, T - a - b)
          = ENNReal.ofReal (c * b * (T ^ 2 - m ^ 2 - 2 * T * b)) := by
        intro b
        rw [hF]
        simp only
        congr 1
        ring
      have hpos : ∀ b ∈ Icc ((T - a - r a) / 2) ((T - a + r a) / 2),
          0 ≤ c * b * (T ^ 2 - m ^ 2 - 2 * T * b) := by
        intro b hb
        have hb0 : 0 ≤ b := by linarith [hb.1]
        have h2 : m ^ 2 ≤ T * (a - r a) := by
          have h3 : m ^ 2 = (a + r a) * (a - r a) := by linear_combination hr2
          have h4 : 0 ≤ a - r a := by
            refine sub_nonneg.2 ((pow_le_pow_iff_left₀ hr0 (hm.le.trans ha.1) two_ne_zero).1 ?_)
            rw [hr2]
            exact sub_le_self _ (sq_nonneg _)
          rw [h3]
          exact mul_le_mul_of_nonneg_right hrT h4
        have h5 : 0 ≤ T ^ 2 - m ^ 2 - 2 * T * b := by
          have := mul_le_mul_of_nonneg_left hb.2 (mul_nonneg zero_le_two hT0.le)
          nlinarith
        exact mul_nonneg (mul_nonneg hc hb0) h5
      have hval : ∫ b in ((T - a - r a) / 2)..((T - a + r a) / 2),
          c * b * (T ^ 2 - m ^ 2 - 2 * T * b) = w a := by
        have h2 : (fun b => c * b * (T ^ 2 - m ^ 2 - 2 * T * b))
            = fun b => (c * (T ^ 2 - m ^ 2)) * b - (2 * c * T) * b ^ 2 := by
          funext b
          ring
        rw [h2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
          integral_pow, hw]
        push_cast
        linear_combination (-(c * T * r a) / 6) * hr2
      refine ⟨?_, hval ▸ intervalIntegral.integral_nonneg hle hpos⟩
      simp only [h1]
      rw [setLIntegral_ofReal_Icc (by fun_prop) hle hpos, hval]
    have hwval : ∫ a in m..top T, w a = c * totalSpectrum m T := by
      rw [hw, intervalIntegral.integral_const_mul, totalSpectrum,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htm]
      · have hpos : ∀ a ∈ Icc m (top T), a + shellRadius m a ≠ 0 := fun a ha =>
          (add_pos_of_pos_of_nonneg (hm.trans_le ha.1) (sqrt_nonneg _)).ne'
        unfold spectrumPrimitive
        fun_prop (disch := assumption)
      · intro a ha
        exact hasDerivAt_spectrumPrimitive hm ha.1 T
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hnn : 0 ≤ c * totalSpectrum m T :=
      hwval ▸ intervalIntegral.integral_nonneg htm fun a ha => (hb a ha).2
    refine ⟨?_, hnn⟩
    rw [setLIntegral_congr_fun measurableSet_Icc fun a ha => (hb a ha).1,
      setLIntegral_ofReal_Icc hwc htm fun a ha => (hb a ha).2, hwval]
  have hcont : ContinuousOn (fun T => c * totalSpectrum m T) (Icc m E) :=
    continuousOn_const.mul ((continuousOn_totalSpectrum hm).mono Icc_subset_Ici_self)
  refine ⟨?_, intervalIntegral.integral_nonneg hE fun T hT => (hinner T hT).2⟩
  rw [hreg, setLIntegral_congr_fun measurableSet_Icc fun T hT => (hinner T hT).1,
    intervalIntegral.integral_of_le hE, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun T hT => (hinner T hT).2))]

/-- **The lifetime of the muon with a massive electron**: the golden rule holds exactly for
`Γ = (G² m⁵/(192π³)) f(m_e²/m²)`. -/
theorem isDecayRate_muon_electronMass_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G : ℝ) {M me Γ : ℝ} (hme : 0 < me) (hM : me < M) {uμ : Fin 2 → n → ℂ}
    {uν ue v : Momentum → Fin 2 → n → ℂ} (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ me (fourMomentum me q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 me 0 (muonSquare γ G uμ uν ue v) Γ
      ↔ Γ = G ^ 2 * M ^ 5 / (192 * π ^ 3) * electronMassFactor (me ^ 2 / M ^ 2) := by
  classical
  have hM0 : 0 < M := hme.trans hM
  set c : ℝ := 32 * G ^ 2 * M with hc
  have hc0 : 0 ≤ c := by positivity
  have h2 : muonSquareOn me univ γ G uμ uν ue v = muonSquare γ G uμ uν ue v := by
    funext p q
    exact ite_eq_left (mem_univ _)
  have hstates := muon_states_integral h hcard G hM0 hme.le hμ hν he hv (S := univ)
    MeasurableSet.univ
  simp only [h2, preimage_univ, indicator_univ, ← hc] at hstates
  have hrule : IsDecayRate₃ M 0 me 0 (muonSquare γ G uμ uν ue v)
      ((2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹ * (π ^ 2 * (c * totalSpectrum me M))) := by
    refine ⟨fun E => (hstates E).1, ?_⟩
    have hcont : ContinuousOn (fun T => c * totalSpectrum me T) (Ici me) :=
      continuousOn_const.mul (continuousOn_totalSpectrum hme)
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := me) (b := M)
      (f := fun T => c * totalSpectrum me T)
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hM.le)
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi M hM)
      (hcont.continuousAt (Ici_mem_nhds hM))
    refine ((h1.const_mul (π ^ 2)).const_mul
      ((2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hM] with E hE
    obtain ⟨h3, h4⟩ := electron_integral hme hc0 E hE.le
    refine congrArg _ ((hstates E).2.trans ?_)
    rw [h3, ENNReal.toReal_ofReal h4]
  have hval : (2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹ * (π ^ 2 * (c * totalSpectrum me M))
      = G ^ 2 * M ^ 5 / (192 * π ^ 3) * electronMassFactor (me ^ 2 / M ^ 2) := by
    have hlog : log (me ^ 2 / M ^ 2) = -(2 * log (M / me)) := by
      rw [← div_pow, log_pow, ← inv_div, log_inv]
      push_cast
      ring
    have := pi_ne_zero
    have := hM0.ne'
    rw [totalSpectrum_eq hme hM.le, show 3 * 3 - 4 = 5 from rfl, electronMassFactor, hlog, hc]
    field_simp
    ring
  rw [hval] at hrule
  exact ⟨fun h1 => h1.hasDerivAt.unique hrule.hasDerivAt, fun h1 => h1 ▸ hrule⟩

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
