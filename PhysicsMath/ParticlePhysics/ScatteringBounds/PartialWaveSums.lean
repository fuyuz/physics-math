module

public import PhysicsMath.Mathematics.AngularMomentumBathtub
public import PhysicsMath.Mathematics.LegendreSeries
public import PhysicsMath.ParticlePhysics.WeakBosons.Unitarity
public import PhysicsMath.QuantumMechanics.PotentialScattering.PartialWaves

/-!
# Cross sections from infinitely many partial waves

The amplitude of elastic scattering with the momentum `k` in the centre of momentum frame is
`f(x) = (1/k) ∑ (2l+1) a_l P_l(x)`, `x = cos θ`, and `S_l = 1 + 2i a_l`. If `|S_l| ≤ 1` for all
`l` and `∑ (2l+1) Im a_l < ∞`, the total and the elastic cross section are
`(4π/k²) ∑ (2l+1) Im a_l` and `(4π/k²) ∑ (2l+1) |a_l|²`, and their difference, the inelastic one,
is not negative. For `∑ (2l+1) |a_l| < ∞` the series of the amplitude converges, the elastic cross
section is `∫ |f|² dΩ`, and the total one is `(4π/k) Im f(1)` (the optical theorem).

## Physical assumptions
**The conservation of probability**, `IsElasticUnitary (a l)` for every partial wave: the modulus
of the diagonal element `S_l` of the unitary `S` matrix on all channels of angular momentum `l` is
at most one. That the amplitude is the sum of its partial waves is an input that defines
`waveAmplitude`. The formulas for the total and the elastic cross section in terms of the `a_l`
are taken as their definitions for waves whose amplitude does not converge absolutely.
Units `ħ = c = 1`.

## Main definitions
- `IsUnitaryWaves a`
- `totalCrossSection k a`, `elasticCrossSection k a`, `inelasticCrossSection k a`
- `waveAmplitude k a`
- `phaseShiftWaves δ L`

## Main results
- `IsUnitaryWaves.elasticCrossSection_le`, `IsUnitaryWaves.inelasticCrossSection_nonneg`
- `IsUnitaryWaves.totalWave_le`, `IsUnitaryWaves.elasticWave_le`,
  `IsUnitaryWaves.inelasticWave_le`: **the largest contribution of one wave**
- `totalCrossSection_eq_im_waveAmplitude`: **the optical theorem**
- `integral_sphere_waveAmplitude`: `σ_el = ∫ |f|² dΩ`
- `waveAmplitude_phaseShiftWaves`: the finitely many real phases of `PartialWaves.lean`

## Not covered
That the amplitude of a given theory has a convergent expansion in partial waves.

## References
- A. Martin, *Unitarity and High-Energy Behavior of Scattering Amplitudes*, Phys. Rev. **129**,
  1432 (1963), doi 10.1103/PhysRev.129.1432
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped Real

namespace PhysicsMath.ParticlePhysics.ScatteringBounds

open Mathematics ParticlePhysics.WeakBosons QuantumMechanics.PotentialScattering

/-- **Partial waves that conserve probability**: `|1 + 2i a_l| ≤ 1` for every `l`, and the
absorptive part in the forward direction converges. -/
structure IsUnitaryWaves (a : ℕ → ℂ) : Prop where
  /-- `|S_l| ≤ 1`. -/
  unitary : ∀ l, IsElasticUnitary (a l)
  /-- `∑ (2l+1) Im a_l < ∞`: the total cross section is finite. -/
  summable : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im

/-- **The total cross section** `(4π/k²) ∑ (2l+1) Im a_l`. -/
noncomputable def totalCrossSection (k : ℝ) (a : ℕ → ℂ) : ℝ :=
  4 * π / k ^ 2 * ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im

/-- **The elastic cross section** `(4π/k²) ∑ (2l+1) |a_l|²`. -/
noncomputable def elasticCrossSection (k : ℝ) (a : ℕ → ℂ) : ℝ :=
  4 * π / k ^ 2 * ∑' l : ℕ, (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2

/-- **The inelastic cross section**: what is not scattered elastically. -/
noncomputable def inelasticCrossSection (k : ℝ) (a : ℕ → ℂ) : ℝ :=
  totalCrossSection k a - elasticCrossSection k a

theorem normSq_le_im {a : ℂ} (h : IsElasticUnitary a) : ‖a‖ ^ 2 ≤ a.im := h.bounds.2.2

theorem im_nonneg_of_unitary {a : ℂ} (h : IsElasticUnitary a) : 0 ≤ a.im :=
  (sq_nonneg _).trans (normSq_le_im h)

theorem im_le_one_of_unitary {a : ℂ} (h : IsElasticUnitary a) : a.im ≤ 1 :=
  (im_le_norm a).trans h.bounds.1

/-- `Im a - |a|² ≤ 1/4`. -/
theorem im_sub_normSq_le_of_unitary (a : ℂ) : a.im - ‖a‖ ^ 2 ≤ 1 / 4 := by
  have h : a.im ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm a) 2
  nlinarith [sq_nonneg (a.im - 1 / 2)]

namespace IsUnitaryWaves

variable {a : ℕ → ℂ}

theorem summable_normSq (h : IsUnitaryWaves a) :
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2 :=
  .of_nonneg_of_le (fun _ => by positivity)
    (fun l => mul_le_mul_of_nonneg_left (normSq_le_im (h.unitary l)) (by positivity)) h.summable

theorem elasticCrossSection_nonneg (k : ℝ) (a : ℕ → ℂ) : 0 ≤ elasticCrossSection k a :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

/-- **`σ_el ≤ σ_tot`.** -/
theorem elasticCrossSection_le (h : IsUnitaryWaves a) (k : ℝ) :
    elasticCrossSection k a ≤ totalCrossSection k a :=
  mul_le_mul_of_nonneg_left (h.summable_normSq.tsum_le_tsum
    (fun l => mul_le_mul_of_nonneg_left (normSq_le_im (h.unitary l)) (by positivity)) h.summable)
    (by positivity)

/-- **`σ_inel ≥ 0`.** -/
theorem inelasticCrossSection_nonneg (h : IsUnitaryWaves a) (k : ℝ) :
    0 ≤ inelasticCrossSection k a :=
  sub_nonneg.2 (h.elasticCrossSection_le k)

theorem inelasticCrossSection_eq (h : IsUnitaryWaves a) (k : ℝ) :
    inelasticCrossSection k a
      = 4 * π / k ^ 2 * ∑' l : ℕ, (2 * (l : ℝ) + 1) * ((a l).im - ‖a l‖ ^ 2) := by
  simp only [inelasticCrossSection, totalCrossSection, elasticCrossSection, mul_sub]
  rw [h.summable.tsum_sub h.summable_normSq, mul_sub]

private theorem wave_le (k : ℝ) (l : ℕ) {t c : ℝ} (ht : t ≤ c) :
    4 * π / k ^ 2 * ((2 * l + 1) * t) ≤ 4 * π * c * (2 * l + 1) / k ^ 2 := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg k)
  rw [mul_assoc (4 * π), mul_comm c]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

/-- The wave `l` contributes at most `4π(2l+1)/k²` to the total cross section. -/
theorem totalWave_le (h : IsUnitaryWaves a) (k : ℝ) (l : ℕ) :
    4 * π / k ^ 2 * ((2 * l + 1) * (a l).im) ≤ 4 * π * (2 * l + 1) / k ^ 2 := by
  simpa using wave_le k l (im_le_one_of_unitary (h.unitary l))

/-- The wave `l` contributes at most `4π(2l+1)/k²` to the elastic cross section. -/
theorem elasticWave_le (h : IsUnitaryWaves a) (k : ℝ) (l : ℕ) :
    4 * π / k ^ 2 * ((2 * l + 1) * ‖a l‖ ^ 2) ≤ 4 * π * (2 * l + 1) / k ^ 2 := by
  simpa using wave_le k l (pow_le_one₀ (n := 2) (norm_nonneg _) (h.unitary l).bounds.1)

/-- The wave `l` contributes at most `π(2l+1)/k²` to the inelastic cross section. -/
theorem inelasticWave_le (k : ℝ) (a : ℕ → ℂ) (l : ℕ) :
    4 * π / k ^ 2 * ((2 * l + 1) * ((a l).im - ‖a l‖ ^ 2)) ≤ π * (2 * l + 1) / k ^ 2 := by
  refine (wave_le k l (im_sub_normSq_le_of_unitary (a l))).trans_eq ?_
  ring

end IsUnitaryWaves

/-! ### The amplitude -/

/-- The coefficient `(2l+1) a_l` of `P_l`. -/
noncomputable def waveCoeff (a : ℕ → ℂ) (l : ℕ) : ℂ := (2 * (l : ℝ) + 1 : ℝ) * a l

/-- **The amplitude** `f(x) = (1/k) ∑ (2l+1) a_l P_l(x)` at `x = cos θ`. -/
noncomputable def waveAmplitude (k : ℝ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  (1 / k : ℝ) * ∑' l : ℕ, waveCoeff a l * (((legendrePoly l).eval x : ℝ) : ℂ)

private theorem norm_waveCoeff (a : ℕ → ℂ) (l : ℕ) : ‖waveCoeff a l‖ = (2 * l + 1) * ‖a l‖ := by
  rw [waveCoeff, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]

private theorem summable_norm_waveCoeff {a : ℕ → ℂ}
    (ha : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖a l‖) :
    Summable fun l => ‖waveCoeff a l‖ := by
  simpa only [norm_waveCoeff] using ha

/-- **The optical theorem**: `σ_tot = (4π/k) Im f(1)`. -/
theorem totalCrossSection_eq_im_waveAmplitude (k : ℝ) {a : ℕ → ℂ}
    (ha : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖a l‖) :
    totalCrossSection k a = 4 * π / k * (waveAmplitude k a 1).im := by
  have hs := summable_mul_eval_legendrePoly (summable_norm_waveCoeff ha) (x := 1)
    ⟨by norm_num, le_rfl⟩
  have e : (waveAmplitude k a 1).im = 1 / k * ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im := by
    rw [waveAmplitude, im_ofReal_mul, im_tsum hs]
    congr 1
    refine tsum_congr fun l => ?_
    rw [legendrePoly_eval_one, ofReal_one, mul_one, waveCoeff, im_ofReal_mul]
  rw [totalCrossSection, e]
  ring

/-- **The elastic cross section is the integral of `|f|²`** over the directions, `a` being the
direction of the incoming particle. -/
theorem integral_sphere_waveAmplitude (k : ℝ) {a : ℕ → ℂ}
    (ha : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖a l‖) {e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) :
    ∫ m, ‖waveAmplitude k a (m ⬝ᵥ e)‖ ^ 2 ∂sphereMeasure 3 = elasticCrossSection k a := by
  have hc := summable_norm_waveCoeff ha
  -- a continuous function on the line that agrees with `|f|²` on `[-1, 1]`
  set g : ℝ → ℝ := fun x => ‖waveAmplitude k a (projIcc (-1 : ℝ) 1 (by norm_num) x)‖ ^ 2 with hg
  have hgc : Continuous g := by
    have h := (continuousOn_tsum_legendrePoly hc).domRestrict
    exact ((continuous_const.mul (h.comp continuous_projIcc)).norm.pow 2)
  have hge : ∀ x ∈ Icc (-1 : ℝ) 1, g x = ‖waveAmplitude k a x‖ ^ 2 := fun x hx => by
    simp only [hg, projIcc_of_mem _ hx]
  have h1 : ∫ m, ‖waveAmplitude k a (m ⬝ᵥ e)‖ ^ 2 ∂sphereMeasure 3
      = ∫ m, g (m ⬝ᵥ e) ∂sphereMeasure 3 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    refine (hge _ (abs_le_of_sq_le_sq' ?_ zero_le_one)).symm
    simp only [dotProduct, Fin.sum_univ_three] at hm he ⊢
    nlinarith [sq_nonneg (m 0 * e 1 - m 1 * e 0), sq_nonneg (m 0 * e 2 - m 2 * e 0),
      sq_nonneg (m 1 * e 2 - m 2 * e 1)]
  have h2 : ∫ x in (-1 : ℝ)..1, g x = ∫ x in (-1 : ℝ)..1, ‖waveAmplitude k a x‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => hge x ?_
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [h1, integral_sphere_zonal he hgc, h2]
  simp only [waveAmplitude, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  rw [intervalIntegral.integral_const_mul, integral_normSq_tsum_legendrePoly hc,
    elasticCrossSection]
  have e2 : ∀ l : ℕ, 2 * ‖waveCoeff a l‖ ^ 2 / (2 * l + 1) = 2 * ((2 * l + 1) * ‖a l‖ ^ 2) :=
    fun l => by
      rw [norm_waveCoeff]
      field_simp
  rw [tsum_congr e2, tsum_mul_left]
  ring

/-! ### Finitely many real phases -/

/-- The partial waves `e^{iδ_l} sin δ_l` for `l < L`, and none above. -/
noncomputable def phaseShiftWaves (δ : ℕ → ℝ) (L l : ℕ) : ℂ :=
  if l < L then exp (I * δ l) * (Real.sin (δ l) : ℂ) else 0

/-- The amplitude is that of `PartialWaves.lean`. -/
theorem waveAmplitude_phaseShiftWaves (k : ℝ) (δ : ℕ → ℝ) (L : ℕ) (x : ℝ) :
    waveAmplitude k (phaseShiftWaves δ L) x = partialWaveAmplitude k δ L x := by
  rw [waveAmplitude, partialWaveAmplitude, tsum_eq_sum (s := Finset.range L)]
  · congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [waveCoeff, phaseShiftWaves, ite_eq_left (Finset.mem_range.1 hl), partialWaveCoeff,
      ← mul_assoc]
  · intro l hl
    rw [Finset.mem_range] at hl
    simp [waveCoeff, phaseShiftWaves, hl]

/-- A real phase shift conserves probability without absorption: `|a|² = Im a`. -/
theorem isUnitaryWaves_phaseShiftWaves (δ : ℕ → ℝ) (L : ℕ) :
    IsUnitaryWaves (phaseShiftWaves δ L) ∧
      ∀ l, ‖phaseShiftWaves δ L l‖ ^ 2 = (phaseShiftWaves δ L l).im := by
  have him : ∀ l, ‖phaseShiftWaves δ L l‖ ^ 2 = (phaseShiftWaves δ L l).im := fun l => by
    unfold phaseShiftWaves
    split_ifs
    · rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs,
        sq_abs, im_mul_ofReal, exp_ofReal_mul_I_im, sq]
    · simp
  refine ⟨⟨fun l => ?_, summable_of_ne_finset_zero (s := Finset.range L) fun l hl => ?_⟩, him⟩
  · have h : ‖1 + 2 * I * phaseShiftWaves δ L l‖ ^ 2 = 1 := by
      have h1 := him l
      rw [Complex.sq_norm, normSq_apply] at h1 ⊢
      simp only [add_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one,
        sub_self, zero_mul, mul_im, add_zero, add_im, one_im, zero_add, zero_sub]
      linear_combination 4 * h1
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h).le
  · rw [Finset.mem_range] at hl
    simp [phaseShiftWaves, hl]

end PhysicsMath.ParticlePhysics.ScatteringBounds
