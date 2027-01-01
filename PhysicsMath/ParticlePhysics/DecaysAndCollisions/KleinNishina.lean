module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Electromagnetism.Radiation.Larmor
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonCrossSection

/-!
# The total cross section of Klein and Nishina, and Thomson's limit

For a photon of the energy `ω` on an electron of mass `m` at rest, `X = ω/m`, the total cross
section of Compton scattering is

`(2πα²/m²) { (1+X)/X² [2(1+X)/(1+2X) - log(1+2X)/X] + log(1+2X)/(2X) - (1+3X)/(1+2X)² }`.

For `X → 0` it tends to **Thomson's cross section** `8πα²/(3m²)`, independent of the frequency,
which is what classical electrodynamics gives for a free charge in a plane wave. For `X → ∞`,
`σ X m²/(πα²) - log 2X → 1/2`.

## Physical assumptions
Those of `ComptonCrossSection.lean`. For the classical comparison: Newton's equation for the
charge in the electric field, and Larmor's formula for the radiation of its dipole, which follows
from Maxwell's equations. The units are Heaviside's and Lorentz's, `α = e²/(4π)`.

## Main definitions
- `kleinNishina α m X`

## Main results
- `isCrossSection_compton_total_iff`: **the total cross section**
- `tendsto_kleinNishina_zero`: **Thomson's limit**
- `tendsto_kleinNishina_atTop`: the decrease at high energies
- `thomson_classical`: the classical cross section of a free charge is `8πα²/(3m²)`

## References
- J. Larmor, *On the theory of the magnetic influence on spectra; and on the radiation from moving
  ions*, Phil. Mag. **44**, 503 (1897)
- J. J. Thomson, *Conduction of Electricity through Gases*, 2nd ed., Cambridge University Press
  (1906)
- O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen
  relativistischen Quantendynamik von Dirac*, Z. Phys. **52**, 853 (1929)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix MeasureTheory Filter Set Real PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.Electromagnetism.Radiation
  PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

/-- The total cross section of Klein and Nishina for the energy `ω = X m` of the photon in the
rest frame of the electron. -/
noncomputable def kleinNishina (α m X : ℝ) : ℝ :=
  2 * π * α ^ 2 / m ^ 2 * ((1 + X) / X ^ 2 * (2 * (1 + X) / (1 + 2 * X) - log (1 + 2 * X) / X)
    + log (1 + 2 * X) / (2 * X) - (1 + 3 * X) / (1 + 2 * X) ^ 2)

/-- The antiderivative of the integrand in the variable `t = 1 + X (1 - c)`. -/
private noncomputable def kleinNishinaPrimitive (X t : ℝ) : ℝ :=
  -(2 * t ^ 2)⁻¹ + log t - 2 / X * (log t + t⁻¹) + (X ^ 2)⁻¹ * (t - 2 * log t - t⁻¹)

private theorem integral_kleinNishinaIntegrand_eq {X : ℝ} (hX : 0 < X) :
    ∫ c in (-1 : ℝ)..1, kleinNishinaIntegrand X c
      = X⁻¹ * (kleinNishinaPrimitive X (1 + 2 * X) - kleinNishinaPrimitive X 1) := by
  have ht : ∀ c ∈ uIcc (-1 : ℝ) 1, 0 < 1 + X * (1 - c) := by
    intro c hc
    rw [uIcc_of_le (by norm_num)] at hc
    have := mul_nonneg hX.le (sub_nonneg.2 hc.2)
    linarith
  have hd : ∀ c ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun c => -X⁻¹ * kleinNishinaPrimitive X (1 + X * (1 - c)))
        (kleinNishinaIntegrand X c) c := by
    intro c hc
    have h0 := (ht c hc).ne'
    have hu : HasDerivAt (fun c => 1 + X * (1 - c)) (-X) c := by
      simpa using (((hasDerivAt_id' c).const_sub 1).const_mul X).const_add 1
    have h1 := (((hu.fun_pow 2).const_mul 2).fun_inv
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0))).fun_neg
    have h2 := hu.log h0
    have h3 := hu.fun_inv h0
    have h4 := ((h1.fun_add h2).fun_sub ((h2.fun_add h3).const_mul (2 / X))).fun_add
      (((hu.fun_sub (h2.const_mul 2)).fun_sub h3).const_mul (X ^ 2)⁻¹)
    refine (h4.const_mul (-X⁻¹)).congr_deriv ?_
    have := hX.ne'
    have hc1 : (1 - c ^ 2) = (1 - c) * (2 - (1 - c)) := by ring
    rw [kleinNishinaIntegrand, hc1]
    generalize hw : 1 + X * (1 - c) = t at h0 ⊢
    have hc2 : 1 - c = (t - 1) / X := by
      rw [← hw]
      field_simp
      ring
    rw [hc2]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have hi : IntervalIntegrable (kleinNishinaIntegrand X) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    unfold kleinNishinaIntegrand
    have h1 : ContinuousOn (fun c => (1 + X * (1 - c))⁻¹) (uIcc (-1) 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun c hc => (ht c hc).ne'
    exact (h1.pow 2).mul ((h1.add (by fun_prop)).sub (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have e1 : 1 + X * (1 - 1) = 1 := by ring
  have e2 : 1 + X * (1 - -1) = 1 + 2 * X := by ring
  rw [e1, e2]
  ring

/-- **The integral over all angles** gives the total cross section. -/
theorem integral_kleinNishinaIntegrand {α m X : ℝ} (hX : 0 < X) :
    π * α ^ 2 / m ^ 2 * ∫ c in (-1 : ℝ)..1, kleinNishinaIntegrand X c
      = kleinNishina α m X := by
  rw [integral_kleinNishinaIntegrand_eq hX, kleinNishina, kleinNishinaPrimitive,
    kleinNishinaPrimitive, log_one]
  have := hX.ne'
  have : (1 + 2 * X) ≠ 0 := by positivity
  generalize log (1 + 2 * X) = L
  field_simp
  ring

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The total cross section of Compton scattering** (Klein and Nishina): `s = m² + 2mω`, and the
final states are those with a real angle, `-1 ≤ cos θ ≤ 1`, as all states on the energy shell
are. -/
theorem isCrossSection_compton_total_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m ω σ : ℝ} (hm : 0 < m) (hω : 0 < ω) {k : Momentum}
    (hk : ‖k‖ = m * ω / √(m ^ 2 + 2 * m * ω)) {u : Fin 2 → n → ℂ}
    (hu : IsSpinorPair γ m (fourMomentum m (-k)) u) {u' : Momentum → Fin 2 → n → ℂ}
    (hu' : ∀ q, IsSpinorPair γ m (fourMomentum m q) (u' q)) :
    IsCrossSectionCM (m ^ 2 + 2 * m * ω) m 0 0 m
        (comptonSquareOn m e (Icc (-1) 1) γ k u u') σ
      ↔ σ = kleinNishina (e ^ 2 / (4 * π)) m (ω / m) := by
  rw [isCrossSection_compton_iff h hcard e hm hω le_rfl (by norm_num) le_rfl hk hu hu',
    integral_kleinNishinaIntegrand (div_pos hω hm)]

/-- **Thomson's cross section**: for photons of low energy the total cross section tends to
`8πα²/(3m²)`, independent of the frequency. -/
theorem tendsto_kleinNishina_zero (α m : ℝ) :
    Tendsto (kleinNishina α m) (𝓝[>] 0) (𝓝 (8 * π * α ^ 2 / (3 * m ^ 2))) := by
  set F : ℝ → ℝ → ℝ := fun X c =>
    ((max (1 + X * (1 - c)) 2⁻¹)⁻¹) ^ 2
      * ((max (1 + X * (1 - c)) 2⁻¹)⁻¹ + max (1 + X * (1 - c)) 2⁻¹ - (1 - c ^ 2)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun v : ℝ × ℝ => (max (1 + v.1 * (1 - v.2)) 2⁻¹)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun v =>
        ((inv_pos.2 two_pos).trans_le (le_max_right _ _)).ne'
    exact (h1.pow 2).mul ((h1.add (by fun_prop)).sub (by fun_prop))
  have hcont : Continuous fun X => ∫ c in (-1 : ℝ)..1, F X c :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have h0 : ∫ c in (-1 : ℝ)..1, F 0 c = 8 / 3 := by
    have h1 : F 0 = fun c => 1 + c ^ 2 := by
      funext c
      have : max (1 : ℝ) 2⁻¹ = 1 := max_eq_left (by norm_num)
      simp only [hF, zero_mul, add_zero, this, inv_one, one_pow, one_mul]
      ring
    rw [h1, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      integral_pow]
    norm_num
  have h2 := ((hcont.tendsto 0).const_mul (π * α ^ 2 / m ^ 2)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 : π * α ^ 2 / m ^ 2 * (8 / 3) = 8 * π * α ^ 2 / (3 * m ^ 2) := by ring
  rw [h0, h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
  rw [← integral_kleinNishinaIntegrand hX]
  congr 1
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le (by norm_num)] at hc
  have : max (1 + X * (1 - c)) 2⁻¹ = 1 + X * (1 - c) := by
    refine max_eq_left ?_
    have := mul_nonneg hX.le (sub_nonneg.2 hc.2)
    linarith [show (2 : ℝ)⁻¹ ≤ 1 by norm_num]
  simp only [hF, this, kleinNishinaIntegrand]

/-- **The decrease at high energies**: `σ X m²/(πα²) - log 2X → 1/2`. -/
theorem tendsto_kleinNishina_atTop {α m : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) :
    Tendsto (fun X => kleinNishina α m X * X * m ^ 2 / (π * α ^ 2) - log (2 * X)) atTop
      (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hT : Tendsto (fun X : ℝ => 1 + 2 * X) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop two_pos)
  have hinv : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hTinv : Tendsto (fun X : ℝ => (1 + 2 * X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hT
  -- `log (1 + 2X)/X → 0`
  have hlT : Tendsto (fun X : ℝ => log (1 + 2 * X) * X⁻¹) atTop (𝓝 0) := by
    have h1 := (hlog.comp hT).mul (hinv.const_add 2)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have h2 : (1 + 2 * X) ≠ 0 := by positivity
    have := hX.ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  -- `log (1 + 2X) - log 2X → 0`
  have hdiff : Tendsto (fun X : ℝ => log (1 + 2 * X) - log (2 * X)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℝ => log (1 + X⁻¹ / 2)) atTop (𝓝 0) := by
      have h2 := ((hinv.div_const 2).const_add 1).log (by norm_num)
      simpa using h2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have h2 : (1 + 2 * X) ≠ 0 := by positivity
    rw [← log_div h2 (mul_pos two_pos hX).ne']
    congr 1
    have := hX.ne'
    field_simp
    ring
  have h := (((hTinv.pow 2).const_mul (-2⁻¹)).add (hdiff.const_add (2⁻¹))).add
    (((hlT.add (hinv.mul hTinv)).const_mul (-2)).add
      (((hinv.mul (hinv.mul_const 1 |>.add_const 2)).sub
        (((hinv.mul hlT).const_mul 2).add ((hinv.pow 2).mul hTinv))).add (hinv.const_mul 2)))
  have hlim : (-2⁻¹ * (0 : ℝ) ^ 2 + (2⁻¹ + 0)) + (-2 * (0 + 0 * 0)
      + ((0 * (0 * 1 + 2) - (2 * (0 * 0) + 0 ^ 2 * 0)) + 2 * 0)) = 1 / 2 := by norm_num
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  have h1 : kleinNishina α m X * X * m ^ 2 / (π * α ^ 2)
      = kleinNishinaPrimitive X (1 + 2 * X) - kleinNishinaPrimitive X 1 := by
    rw [← integral_kleinNishinaIntegrand hX, integral_kleinNishinaIntegrand_eq hX]
    have := pi_ne_zero
    have := hX.ne'
    field_simp
  rw [h1, kleinNishinaPrimitive, kleinNishinaPrimitive, log_one]
  have h2 : (1 + 2 * X) ≠ 0 := by positivity
  have := hX.ne'
  generalize log (1 + 2 * X) = L
  generalize log (2 * X) = M
  field_simp
  ring

/-- **The classical cross section of a free charge** (Thomson). The charge `e` of mass `m` in the
field `E₀ cos ωt` moves on `x(t) = -(e/(mω²)) E₀ cos ωt`, a solution of `m ẍ = e E₀ cos ωt`. The
mean power that its dipole `e x` radiates, through any sphere, divided by the mean energy flux
`|E₀|²/2` of the plane wave, is `8πα²/(3m²)` with `α = e²/(4π)`, the limit of Klein and Nishina. -/
theorem thomson_classical {e m ω r : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (hr : 0 < r)
    {E₀ : Fin 3 → ℝ} (hE : radiusSq E₀ ≠ 0) :
    let x : ℝ → Fin 3 → ℝ := fun t => cos (ω * t) • (-(e / (m * ω ^ 2))) • E₀
    (∀ t, m • deriv (deriv x) t = (e * cos (ω * t)) • E₀) ∧
      (∫ t in (0 : ℝ)..2 * π / ω, radiatedPower (fun s => e • x s) t r) / (2 * π / ω)
          / (radiusSq E₀ / 2)
        = 8 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * m ^ 2) := by
  intro x
  constructor
  · intro t
    set v := (-(e / (m * ω ^ 2))) • E₀ with hv
    have hmul : ∀ s, HasDerivAt (fun u => ω * u) ω s := fun s => by
      simpa using (hasDerivAt_id' s).const_mul ω
    have d1 : deriv x = fun s => (-sin (ω * s) * ω) • v :=
      funext fun s => (((hasDerivAt_cos (ω * s)).comp s (hmul s)).smul_const v).deriv
    have d2 : deriv (deriv x) t = (-(cos (ω * t) * ω) * ω) • v := by
      rw [d1]
      exact ((((hasDerivAt_sin (ω * t)).comp t (hmul t)).neg.mul_const ω).smul_const v).deriv
    rw [d2, hv, smul_smul, smul_smul]
    congr 1
    field_simp
  · have h1 : (fun s => e • x s)
        = fun s => cos (ω * s) • ((-(e ^ 2 / (m * ω ^ 2))) • E₀) := by
      funext s
      simp only [x, smul_smul]
      congr 1
      ring
    have h2 : radiusSq ((-(e ^ 2 / (m * ω ^ 2))) • E₀)
        = (e ^ 2 / (m * ω ^ 2)) ^ 2 * radiusSq E₀ := by
      simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, Finset.mul_sum]
    rw [h1, average_radiatedPower_cos _ hω hr, h2]
    have := pi_ne_zero
    field_simp
    ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
