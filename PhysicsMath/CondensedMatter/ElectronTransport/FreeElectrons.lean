module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.Jacobian
public import PhysicsMath.CondensedMatter.ElectronTransport.Drude
public import PhysicsMath.CondensedMatter.ElectronTransport.Heat
public import PhysicsMath.Mathematics.RadialLintegralThree

/-!
# Free electrons: the transport function and two numbers

For `ε = ħ²k²/2m` in three dimensions the transport function is

`Σ(E) = (2mE)^{3/2} τ(E)/(3π² m ħ³)`.

At the Fermi energy `ħ²k_F²/2m` it equals `n τ/m` with `n = k_F³/(3π²)`, so that `σ = e²Σ` is
Drude's conductivity.

Numbers: `(π²/3)(k_B/e)²` lies between `2.44·10⁻⁸` and `2.45·10⁻⁸ V²/K²`, and Drude's formula
`ρ = m/(ne²τ)` with the density and the resistivity of copper gives `τ ≈ 2.5·10⁻¹⁴ s`.

## Physical assumptions
Those of `Heat.lean` with the parabolic band. The numbers use the values of `k_B`, `e`, `m_e` in
SI units, the density of conduction electrons `8.49·10²⁸ m⁻³` and the resistivity
`1.68·10⁻⁸ Ω m` of copper at room temperature.

## Main results
- `isTransportFunction_free`
- `freeTransport_power`, `freeTransport_fermi`
- `lorenz_number_bounds`, `copper_relaxation_time`

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 1, 2 and 13
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics
open scoped ENNReal

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {ħ M : ℝ} {τ : ℝ → ℝ}

/-- The transport function `(2ME)^{3/2} τ(E)/(3π²Mħ³)` of free electrons; it vanishes for
`E ≤ 0`. -/
noncomputable def freeTransport (ħ M : ℝ) (τ : ℝ → ℝ) (E : ℝ) : ℝ :=
  √(2 * M * E) ^ 3 * τ E / (3 * π ^ 2 * M * ħ ^ 3)

/-- The states of free electrons with energies in `s`, weighted with twice the square of the
velocity and with the relaxation time, as an integral over the wave number. -/
private theorem map_stateMeasure_free_apply (hτm : Measurable τ) (hτ : ∀ E, 0 ≤ τ E) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (((stateMeasure Vec3 3).withDensity fun k =>
        ENNReal.ofReal (2 * (ħ * k 0 / M) ^ 2 * τ (ħ ^ 2 * ‖k‖ ^ 2 / (2 * M)))).map
        fun k => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M)) s
      = ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * (ENNReal.ofReal (4 * π / 3)
        * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 4)
          * (s.indicator 1 (ħ ^ 2 * r ^ 2 / (2 * M))
            * ENNReal.ofReal (2 * (ħ / M) ^ 2 * τ (ħ ^ 2 * r ^ 2 / (2 * M))))) := by
  have mε : Measurable fun k : Vec3 => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M) := by fun_prop
  set band : ℝ → ℝ := fun r => ħ ^ 2 * r ^ 2 / (2 * M) with hband
  set G : ℝ → ℝ≥0∞ := fun r =>
    s.indicator 1 (band r) * ENNReal.ofReal (2 * (ħ / M) ^ 2 * τ (band r)) with hG
  have mb : Measurable band := by fun_prop
  have mG : Measurable G :=
    ((measurable_one.indicator hs).comp mb).mul (by fun_prop)
  rw [Measure.map_apply mε hs, withDensity_apply _ (mε hs),
    ← lintegral_indicator (mε hs), stateMeasure, lintegral_smul_measure,
    ← lintegral_fun_norm_mul_sq_apply mG, smul_eq_mul]
  congr 1
  refine lintegral_congr fun k => ?_
  have e : 2 * (ħ * k 0 / M) ^ 2 * τ (band ‖k‖)
      = 2 * (ħ / M) ^ 2 * τ (band ‖k‖) * k 0 ^ 2 := by ring
  have nn : 0 ≤ 2 * (ħ / M) ^ 2 * τ (band ‖k‖) := mul_nonneg (by positivity) (hτ _)
  by_cases h : band ‖k‖ ∈ s
  · rw [indicator_of_mem (show k ∈ (fun k : Vec3 => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M)) ⁻¹' s from h),
      hG]
    dsimp only
    rw [indicator_of_mem h, Pi.one_apply, one_mul, ← ENNReal.ofReal_mul nn, ← e]
  · rw [indicator_of_notMem
      (show k ∉ (fun k : Vec3 => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M)) ⁻¹' s from h), hG]
    dsimp only
    rw [indicator_of_notMem h, zero_mul, zero_mul]

/-- The same states, from the transport function: the change of variables from the wave number
to the energy. -/
private theorem withDensity_freeTransport_apply (hM : 0 < M) (hħ : 0 < ħ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (volume.withDensity fun E => ENNReal.ofReal (freeTransport ħ M τ E)) s
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |ħ ^ 2 * r / M|
        * (s.indicator 1 (ħ ^ 2 * r ^ 2 / (2 * M))
          * ENNReal.ofReal (freeTransport ħ M τ (ħ ^ 2 * r ^ 2 / (2 * M)))) := by
  set band : ℝ → ℝ := fun r => ħ ^ 2 * r ^ 2 / (2 * M) with hband
  have image : band '' Ioi 0 = Ioi 0 := by
    ext E
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : (0 : ℝ) < r := hr
      exact mem_Ioi.2 (by positivity)
    · intro (hE : 0 < E)
      refine ⟨√(2 * M * E) / ħ, mem_Ioi.2 (div_pos (sqrt_pos.2 (by positivity)) hħ), ?_⟩
      rw [hband]
      dsimp only
      rw [div_pow, sq_sqrt (by positivity)]
      field_simp
  have deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt band (ħ ^ 2 * r / M) (Ioi 0) r := by
    intro r _
    refine (((hasDerivAt_pow 2 r).const_mul (ħ ^ 2)).div_const (2 * M)).hasDerivWithinAt.congr_deriv
      ?_
    push_cast
    ring
  have inj : InjOn band (Ioi 0) := by
    intro a (ha : 0 < a) b (hb : 0 < b) h
    rw [hband] at h
    dsimp only at h
    rw [div_left_inj₀ (by positivity), mul_right_inj' (by positivity)] at h
    exact (sq_eq_sq₀ ha.le hb.le).1 h
  have zero : ∫⁻ E, s.indicator (fun E => ENNReal.ofReal (freeTransport ħ M τ E)) E
      = ∫⁻ E in Ioi (0 : ℝ),
        s.indicator 1 E * ENNReal.ofReal (freeTransport ħ M τ E) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun E => ?_
    by_cases hE : E ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hE]
      by_cases h : E ∈ s <;> simp [h]
    · have : freeTransport ħ M τ E = 0 := by
        have : 2 * M * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hE)
        rw [freeTransport, sqrt_eq_zero'.2 this]
        simp
      rw [indicator_of_notMem hE]
      by_cases h : E ∈ s <;> simp [h, this]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, zero]
  conv_lhs => rw [← image]
  exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi deriv inj _

/-- **The transport function of free electrons**. -/
theorem isTransportFunction_free (hM : 0 < M) (hħ : 0 < ħ) (hτm : Measurable τ)
    (hτ : ∀ E, 0 ≤ τ E) :
    IsTransportFunction (stateMeasure Vec3 3) (fun k => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M))
      (fun k => ħ * k 0 / M) τ (freeTransport ħ M τ) := by
  have m0 : Measurable fun k : Vec3 => k 0 := by fun_prop
  have mε : Measurable fun k : Vec3 => ħ ^ 2 * ‖k‖ ^ 2 / (2 * M) := by fun_prop
  have mS : Measurable (freeTransport ħ M τ) := by
    unfold freeTransport
    fun_prop
  refine ⟨mε, by fun_prop, hτm, hτ, mS, fun E => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by positivity) (hτ E)) (by positivity)
  refine Measure.ext fun s hs => ?_
  rw [map_stateMeasure_free_apply hτm hτ hs, withDensity_freeTransport_apply hM hħ hs, ← mul_assoc,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  set band : ℝ → ℝ := fun r => ħ ^ 2 * r ^ 2 / (2 * M) with hband
  have root : √(2 * M * band r) = ħ * r := by
    have e : 2 * M * band r = (ħ * r) ^ 2 := by
      rw [hband]
      field_simp
    rw [e, sqrt_sq (by positivity)]
  have key : ((2 * π) ^ 3)⁻¹ * (4 * π / 3) * (r ^ 4 * (2 * (ħ / M) ^ 2 * τ (band r)))
      = ħ ^ 2 * r / M * freeTransport ħ M τ (band r) := by
    rw [freeTransport, root]
    field_simp
    ring
  have c0 : (0 : ℝ) ≤ ((2 * π) ^ 3)⁻¹ := by positivity
  have c1 : (0 : ℝ) ≤ 4 * π / 3 := by positivity
  have d0 : 0 ≤ ħ ^ 2 * r / M := by positivity
  rw [abs_of_nonneg d0]
  rw [mul_left_comm (ENNReal.ofReal (r ^ 4)), mul_left_comm (ENNReal.ofReal _ * _),
    mul_left_comm (ENNReal.ofReal (ħ ^ 2 * r / M))]
  congr 1
  rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg c0 c1), ← ENNReal.ofReal_mul d0, key]

/-- For a relaxation time `τ₀ |E|^r` the transport function of free electrons is a power
`∝ E^{r + 3/2}`, as in `classical_lorenz_ratio`. -/
theorem freeTransport_power (hM : 0 < M) (τ₀ r : ℝ) :
    freeTransport ħ M (fun E => τ₀ * |E| ^ r)
      = (Ioi 0).indicator fun E =>
        √(2 * M) ^ 3 * τ₀ / (3 * π ^ 2 * M * ħ ^ 3) * E ^ (r + 3 / 2) := by
  funext E
  by_cases hE : E ∈ Ioi (0 : ℝ)
  · have hE' : (0 : ℝ) < E := hE
    have pow : √E ^ 3 = E ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hE'.le]
      norm_num
    rw [indicator_of_mem hE, freeTransport, sqrt_mul (by positivity), mul_pow, abs_of_pos hE',
      pow, rpow_add hE']
    ring
  · have : 2 * M * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hE)
    rw [indicator_of_notMem hE, freeTransport, sqrt_eq_zero'.2 this]
    simp

/-- **At the Fermi surface** `Σ = nτ/m` with the density `n = k_F³/(3π²)` of the electrons, so that
`e²Σ(ε_F)` is Drude's conductivity. -/
theorem freeTransport_fermi (hM : M ≠ 0) (hħ : 0 < ħ) {kF : ℝ} (hk : 0 ≤ kF) :
    freeTransport ħ M τ (ħ ^ 2 * kF ^ 2 / (2 * M))
      = kF ^ 3 / (3 * π ^ 2) * τ (ħ ^ 2 * kF ^ 2 / (2 * M)) / M := by
  have root : √(2 * M * (ħ ^ 2 * kF ^ 2 / (2 * M))) = ħ * kF := by
    have e : 2 * M * (ħ ^ 2 * kF ^ 2 / (2 * M)) = (ħ * kF) ^ 2 := by
      field_simp
    rw [e, sqrt_sq (mul_nonneg hħ.le hk)]
  rw [freeTransport, root]
  have := hħ.ne'
  field_simp

/-- **Lorenz's number** `(π²/3)(k_B/e)²` in `V²/K²`. -/
theorem lorenz_number_bounds :
    let L := π ^ 2 / 3 * ((1.380649e-23 : ℝ) / 1.602176634e-19) ^ 2
    2.44e-8 < L ∧ L < 2.45e-8 := by
  intro L
  have lo : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  have hi : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  have c : (0 : ℝ) ≤ ((1.380649e-23 : ℝ) / 1.602176634e-19) ^ 2 / 3 := by positivity
  have e : L = π ^ 2 * (((1.380649e-23 : ℝ) / 1.602176634e-19) ^ 2 / 3) := by ring
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right lo c)
    norm_num
  · refine (mul_le_mul_of_nonneg_right hi c).trans_lt ?_
    norm_num

/-- **The relaxation time of copper**: from Drude's formula `ρ = m/(ne²τ)`. -/
theorem copper_relaxation_time {τ : ℝ}
    (h : (9.1093837e-31 : ℝ) / (8.49e28 * (1.602176634e-19) ^ 2 * τ) = 1.68e-8) :
    2.4e-14 < τ ∧ τ < 2.6e-14 := by
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [mul_zero, div_zero] at h
    norm_num at h
  have e : τ = 9.1093837e-31 / (8.49e28 * (1.602176634e-19) ^ 2 * 1.68e-8) := by
    rw [← h]
    field_simp
  rw [e]
  constructor <;> norm_num

end PhysicsMath.CondensedMatter.ElectronTransport
