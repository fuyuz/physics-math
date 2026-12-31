module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.ParticlePhysics.ForwardDispersion.SumRule
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Positivity of the forward amplitude at low energy

Let a forward amplitude have a gap, `Im f = 0` on `[0, s₀]`. Then
`f(iy) = f(0) - c y² + o(y²)` with `c = (2/π) ∫₀^∞ Im f(x)/x³ dx`. If the absorptive part is not
negative on `x > 0`, then `c ≥ 0`, and `c = 0` only if `Im f` vanishes on the whole real axis.
So the coefficient of `s²` in the forward amplitude at low energy is positive.

For a massless scalar with `L = X + λX²`, `X = ½ ∂φ·∂φ`, the four point amplitude of lowest order
is `2λ ∑ (k_i·k_j)(k_k·k_l)` over the three pairings, and in the forward direction `λs²`. A
negative `λ` therefore cannot come from a theory with these properties. The exchange of a heavy
scalar gives the positive coefficient `g²/(2M²)`.

## Physical assumptions
Those of `IsForwardAmplitude` (analyticity, crossing, a polynomial bound), which describe the
amplitude and are not derived here; **the gap** `Im f = 0` below `s₀`; **the optical theorem**,
`Im f ≥ 0` for `x > 0`. The amplitude of a quartic interaction is the fourth derivative of the
interaction term of the Lagrangian with respect to the four plane waves (as for the potential in
`WeakBosons/HiggsMassBound.lean`); this vertex rule and the exchange amplitude of a heavy scalar
are inputs. A massless theory with its loops has no gap: that the positivity survives, with the
low energy region subtracted, is the argument of Adams et al. and is not proved here.
Units `ħ = c = 1`.

## Main definitions
- `lowEnergyCoefficient f`
- `quarticDerivativeAmplitude λ k₁ k₂ k₃ k₄`

## Main results
- `IsForwardAmplitude.isLittleO_of_gap`: `f(iy) = f(0) - cy² + o(y²)`
- `IsForwardAmplitude.eq_lowEnergyCoefficient`: the coefficient of `z²` is `c`
- `IsForwardAmplitude.lowEnergyCoefficient_nonneg`, `lowEnergyCoefficient_pos`
- `quarticDerivativeAmplitude_eq`, `quarticDerivativeAmplitude_forward`: `M = λs²`
- `not_isForwardAmplitude_of_neg`: **no such amplitude for `λ < 0`**
- `tendsto_heavyExchange`
- an example with a gap is in `GapExample.lean`

## References
- T. N. Pham, T. N. Truong, *Evaluation of the derivative quartic terms of the meson chiral
  Lagrangian from forward dispersion relations*, Phys. Rev. D **31**, 3027 (1985)
- A. Adams, N. Arkani-Hamed, S. Dubovsky, A. Nicolis, R. Rattazzi, *Causality, analyticity and an
  IR obstruction to UV completion*, JHEP **10** (2006) 014, doi 10.1088/1126-6708/2006/10/014
-/

@[expose] public section

open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.ParticlePhysics.ForwardDispersion

open PhysicsMath.SpaceTime.Minkowski

/-- **The coefficient of `s²` from the dispersion relation**, `(2/π) ∫₀^∞ Im f(x)/x³ dx`. -/
noncomputable def lowEnergyCoefficient (f : ℂ → ℂ) : ℝ :=
  2 / π * ∫ x in Ioi (0 : ℝ), absorptivePart f x / x ^ 3

namespace IsForwardAmplitude

variable {f : ℂ → ℂ} {s₀ : ℝ} (h : IsForwardAmplitude f)

include h

/-- With a gap the integral converges at both ends. -/
theorem integrableOn_div_cube (hs : 0 < s₀)
    (hgap : ∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0) :
    IntegrableOn (fun x => absorptivePart f x / x ^ 3) (Ioi 0) := by
  obtain ⟨α, hα, C, hC⟩ := h.growth
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 (by simp))
    simpa using this
  set α' := max α 0 with hα'
  have hα'0 : 0 ≤ α' := le_max_right _ _
  set K := C * (1 + s₀⁻¹) ^ α'
  have hbound : IntegrableOn (fun x : ℝ => K * x ^ (α' - 3)) (Ioi s₀) :=
    (integrableOn_Ioi_rpow_of_lt (by
      have : α' < 2 := max_lt hα two_pos
      linarith) hs).const_mul K
  have h1 : IntegrableOn (fun x => absorptivePart f x / x ^ 3) (Ioi s₀) := by
    refine hbound.mono' (h.continuous_absorptivePart.measurable.div
      (measurable_id.pow_const 3)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : s₀ < x)
    have hx0 : 0 < x := hs.trans hx
    have hfx : |absorptivePart f x| ≤ C * (1 + x) ^ α' := by
      refine (abs_im_le_norm _).trans ((hC x (by simp)).trans ?_)
      rw [norm_real, Real.norm_of_nonneg hx0.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) hC0
    have h2 : (1 + x) ^ α' ≤ (1 + s₀⁻¹) ^ α' * x ^ α' := by
      rw [← Real.mul_rpow (by positivity) hx0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hα'0
      have : 1 ≤ s₀⁻¹ * x := by
        rw [inv_mul_eq_div, one_le_div hs]
        exact hx.le
      linarith
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hx0.le,
      Real.rpow_sub hx0, Real.rpow_ofNat, mul_div_assoc']
    refine div_le_div_of_nonneg_right (hfx.trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left h2 hC0).trans_eq (mul_assoc _ _ _).symm
  have h0 : IntegrableOn (fun x => absorptivePart f x / x ^ 3) (Ioc 0 s₀) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun x hx => by
      rw [hgap x hx.1.le hx.2, zero_div]) measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi hs.le]
  exact h0.union h1

/-- `(f(iy) - f(0))/y² → -c`. -/
theorem tendsto_div_sq (hs : 0 < s₀) (hgap : ∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0) :
    Tendsto (fun y : ℝ => ((f (I * y)).re - (f 0).re) / y ^ 2) (𝓝[>] 0)
      (𝓝 (-lowEnergyCoefficient f)) := by
  have hc := h.integrableOn_div_cube hs hgap
  have hle : ∀ x y : ℝ, 0 < x → ‖absorptivePart f x / (x * (x ^ 2 + y ^ 2))‖
      ≤ ‖absorptivePart f x / x ^ 3‖ := by
    intro x y hx
    rw [norm_div, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ x * (x ^ 2 + y ^ 2)),
      Real.norm_of_nonneg (by positivity : 0 ≤ x ^ 3)]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    nlinarith [mul_nonneg hx.le (sq_nonneg y)]
  have hm : ∀ y : ℝ, AEStronglyMeasurable
      (fun x => absorptivePart f x / (x * (x ^ 2 + y ^ 2))) (volume.restrict (Ioi 0)) := fun y =>
    (h.continuous_absorptivePart.measurable.div
      (measurable_id.mul ((measurable_id.pow_const 2).add_const _))).aestronglyMeasurable
  have hint : ∀ y : ℝ,
      IntegrableOn (fun x => absorptivePart f x / (x * (x ^ 2 + y ^ 2))) (Ioi 0) := fun y =>
    hc.norm.mono' (hm y) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hle x y hx)
  have hlim : Tendsto
      (fun y : ℝ => ∫ x in Ioi (0 : ℝ), absorptivePart f x / (x * (x ^ 2 + y ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), absorptivePart f x / x ^ 3)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
      (.of_forall fun y => ?_) hc.norm ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hle x y hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hct : ContinuousAt (fun y : ℝ => absorptivePart f x / (x * (x ^ 2 + y ^ 2))) 0 :=
        continuousAt_const.div (by fun_prop) (by positivity)
      have e : absorptivePart f x / (x * (x ^ 2 + 0 ^ 2)) = absorptivePart f x / x ^ 3 := by
        ring
      exact e ▸ hct.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := hlim.const_mul (-(2 / π))
  rw [neg_mul] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [h.sub_eq_integral hy (hint y)]
  have := hy.ne'
  field_simp

/-- **The amplitude at low energy**: `f(iy) = f(0) - c y² + o(y²)`. -/
theorem isLittleO_of_gap (hs : 0 < s₀)
    (hgap : ∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0) :
    (fun y : ℝ => (f (I * y)).re - ((f 0).re - lowEnergyCoefficient f * y ^ 2))
      =o[𝓝[>] 0] fun y => y ^ 2 := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y) h0
    exact absurd h0 (pow_ne_zero 2 hy.ne')
  · have h1 := (h.tendsto_div_sq hs hgap).add_const (lowEnergyCoefficient f)
    rw [neg_add_cancel] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have := hy.ne'
    field_simp
    ring

/-- **The coefficient of `z²`**: if `(f(z) - f(0))/z² → a` for `z → 0` in the closed upper
half-plane, then `a = (2/π) ∫₀^∞ Im f(x)/x³ dx`. -/
theorem eq_lowEnergyCoefficient (hs : 0 < s₀)
    (hgap : ∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0) {a : ℂ}
    (ha : Tendsto (fun z => (f z - f 0) / z ^ 2) (𝓝[{z | 0 ≤ z.im} \ {0}] 0) (𝓝 a)) :
    a = lowEnergyCoefficient f := by
  have hI : Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.im} \ {0}] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.mul continuous_ofReal).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact ⟨by simpa using hy.le, mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy.ne')⟩
  have h1 := ha.comp hI
  have h2 := ((continuous_ofReal.tendsto _).comp (h.tendsto_div_sq hs hgap)).neg
  rw [ofReal_neg, neg_neg] at h2
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hre : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have e1 := hre _ (h.im_imaginaryAxis hy.le)
  have e0 := hre _ (by simpa using h.im_imaginaryAxis le_rfl : (f 0).im = 0)
  simp only [Function.comp_apply, ofReal_div, ofReal_sub, ofReal_pow, e1, e0, mul_pow, I_sq,
    neg_one_mul, div_neg]

omit h in
/-- **Positivity**: `c ≥ 0`. -/
theorem lowEnergyCoefficient_nonneg (hpos : ∀ x, 0 < x → 0 ≤ absorptivePart f x) :
    0 ≤ lowEnergyCoefficient f := by
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => ?_)
  exact div_nonneg (hpos x hx) (by positivity)

/-- **Strict positivity**: `c > 0` unless the absorptive part vanishes everywhere. -/
theorem lowEnergyCoefficient_pos (hs : 0 < s₀)
    (hgap : ∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0)
    (hpos : ∀ x, 0 < x → 0 ≤ absorptivePart f x) {x : ℝ} (hx : absorptivePart f x ≠ 0) :
    0 < lowEnergyCoefficient f := by
  -- `Im f` is odd
  have hodd : absorptivePart f (-x) = -absorptivePart f x := by
    rw [absorptivePart, h.apply_neg_ofReal, conj_im, absorptivePart]
  obtain ⟨t, ht, htne⟩ : ∃ t, 0 < t ∧ absorptivePart f t ≠ 0 := by
    rcases lt_trichotomy x 0 with h0 | rfl | h0
    · exact ⟨-x, neg_pos.2 h0, by rwa [hodd, neg_ne_zero]⟩
    · exact absurd h.absorptivePart_zero hx
    · exact ⟨x, h0, hx⟩
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hopen : IsOpen (Ioi (0 : ℝ) ∩ {u | 0 < absorptivePart f u}) :=
      isOpen_Ioi.inter (isOpen_lt continuous_const h.continuous_absorptivePart)
    refine (hopen.measure_pos volume ⟨t, ht, (hpos t ht).lt_of_ne' htne⟩).trans_le
      (measure_mono fun u hu => ⟨?_, hu.1⟩)
    exact (div_pos hu.2 (pow_pos hu.1 3)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact div_nonneg (hpos u hu) (pow_nonneg hu.le 3)
  · exact h.integrableOn_div_cube hs hgap

end IsForwardAmplitude

/-! ### The quartic interaction of a massless scalar -/

/-- The quartic term `λX²`, `X = ½ v·v`, of the Lagrangian, at the gradient `v`. -/
noncomputable def quarticTerm (lam : ℝ) (v : FourVector) : ℝ := lam * (minkowski v v / 2) ^ 2

/-- **The four point amplitude**: the fourth derivative of `λX²` with respect to the amplitudes
of four plane waves with the momenta `k_i`, all incoming (the factors `i⁴` give one). -/
noncomputable def quarticDerivativeAmplitude (lam : ℝ) (k₁ k₂ k₃ k₄ : FourVector) : ℝ :=
  deriv (fun t₁ : ℝ => deriv (fun t₂ : ℝ => deriv (fun t₃ : ℝ => deriv (fun t₄ : ℝ =>
    quarticTerm lam (t₁ • k₁ + t₂ • k₂ + t₃ • k₃ + t₄ • k₄)) 0) 0) 0) 0

private theorem hasDerivAt_minkowski_line (a b c : FourVector) (t : ℝ) :
    HasDerivAt (fun t : ℝ => minkowski (a + t • b) c) (minkowski b c) t := by
  have e : (fun t : ℝ => minkowski (a + t • b) c)
      = fun t => minkowski a c + t * minkowski b c := by
    funext t
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [e]
  simpa using ((hasDerivAt_id' t).mul_const (minkowski b c)).const_add (minkowski a c)

private theorem hasDerivAt_minkowski_self (a b : FourVector) (t : ℝ) :
    HasDerivAt (fun t : ℝ => minkowski (a + t • b) (a + t • b))
      (2 * minkowski (a + t • b) b) t := by
  have e : (fun t : ℝ => minkowski (a + t • b) (a + t • b))
      = fun t => minkowski a a + 2 * minkowski a b * t + minkowski b b * t ^ 2 := by
    funext t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      minkowski_comm b a]
    ring
  rw [e]
  refine ((((hasDerivAt_id' t).const_mul (2 * minkowski a b)).const_add (minkowski a a)).add
    ((hasDerivAt_pow 2 t).const_mul (minkowski b b))).congr_deriv ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The amplitude**, `2λ ((k₁·k₂)(k₃·k₄) + (k₁·k₃)(k₂·k₄) + (k₁·k₄)(k₂·k₃))`. -/
theorem quarticDerivativeAmplitude_eq (lam : ℝ) (k₁ k₂ k₃ k₄ : FourVector) :
    quarticDerivativeAmplitude lam k₁ k₂ k₃ k₄
      = 2 * lam * (minkowski k₁ k₂ * minkowski k₃ k₄ + minkowski k₁ k₃ * minkowski k₂ k₄
        + minkowski k₁ k₄ * minkowski k₂ k₃) := by
  have h4 : ∀ V : FourVector, deriv (fun t : ℝ => quarticTerm lam (V + t • k₄)) 0
      = lam * (minkowski V V * minkowski V k₄) := fun V => by
    have h := (((hasDerivAt_minkowski_self V k₄ 0).div_const 2).fun_pow 2).const_mul lam
    simp only [zero_smul, add_zero] at h
    unfold quarticTerm
    rw [h.deriv]
    push_cast
    ring
  have h3 : ∀ U : FourVector,
      deriv (fun t : ℝ => lam * (minkowski (U + t • k₃) (U + t • k₃)
        * minkowski (U + t • k₃) k₄)) 0
      = lam * (2 * minkowski U k₃ * minkowski U k₄ + minkowski U U * minkowski k₃ k₄) := fun U => by
    have h := ((hasDerivAt_minkowski_self U k₃ 0).fun_mul
      (hasDerivAt_minkowski_line U k₃ k₄ 0)).const_mul lam
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have h2 : ∀ W : FourVector, deriv (fun t : ℝ => lam * (2 * minkowski (W + t • k₂) k₃
        * minkowski (W + t • k₂) k₄ + minkowski (W + t • k₂) (W + t • k₂) * minkowski k₃ k₄)) 0
      = lam * (2 * minkowski k₂ k₃ * minkowski W k₄ + 2 * minkowski W k₃ * minkowski k₂ k₄
        + 2 * minkowski W k₂ * minkowski k₃ k₄) := fun W => by
    have h := ((((hasDerivAt_minkowski_line W k₂ k₃ 0).const_mul 2).fun_mul
      (hasDerivAt_minkowski_line W k₂ k₄ 0)).fun_add
      ((hasDerivAt_minkowski_self W k₂ 0).mul_const (minkowski k₃ k₄))).const_mul lam
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have h1 : deriv (fun t : ℝ => lam * (2 * minkowski k₂ k₃ * minkowski (t • k₁) k₄
        + 2 * minkowski (t • k₁) k₃ * minkowski k₂ k₄
        + 2 * minkowski (t • k₁) k₂ * minkowski k₃ k₄)) 0
      = lam * (2 * minkowski k₂ k₃ * minkowski k₁ k₄ + 2 * minkowski k₁ k₃ * minkowski k₂ k₄
        + 2 * minkowski k₁ k₂ * minkowski k₃ k₄) := by
    have hl : ∀ c : FourVector,
        HasDerivAt (fun t : ℝ => minkowski (t • k₁) c) (minkowski k₁ c) 0 := fun c => by
      simpa using hasDerivAt_minkowski_line 0 k₁ c 0
    exact (((((hl k₄).const_mul _).fun_add (((hl k₃).const_mul 2).mul_const _)).fun_add
      (((hl k₂).const_mul 2).mul_const _)).const_mul lam).deriv
  simp only [quarticDerivativeAmplitude, h4, h3, h2, h1]
  ring

/-- **The forward amplitude is `λs²`**, `s = (k₁ + k₂)²`, for massless particles: `k₃ = -k₁` and
`k₄ = -k₂` are the outgoing ones. -/
theorem quarticDerivativeAmplitude_forward (lam : ℝ) {k₁ k₂ : FourVector}
    (h₁ : minkowski k₁ k₁ = 0) (h₂ : minkowski k₂ k₂ = 0) :
    quarticDerivativeAmplitude lam k₁ k₂ (-k₁) (-k₂)
      = lam * minkowski (k₁ + k₂) (k₁ + k₂) ^ 2 := by
  rw [quarticDerivativeAmplitude_eq]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, h₁, h₂,
    minkowski_comm k₂ k₁]
  ring

/-- **A negative `λ` has no analytic completion**: no forward amplitude with a gap and a
nonnegative absorptive part behaves like `f(0) + λz²` at low energy for `λ < 0`. -/
theorem not_isForwardAmplitude_of_neg {lam s₀ : ℝ} (hlam : lam < 0) (hs : 0 < s₀) :
    ¬ ∃ f : ℂ → ℂ, IsForwardAmplitude f
      ∧ (∀ x, 0 ≤ x → x ≤ s₀ → absorptivePart f x = 0)
      ∧ (∀ x, 0 < x → 0 ≤ absorptivePart f x)
      ∧ Tendsto (fun z => (f z - f 0) / z ^ 2) (𝓝[{z | 0 ≤ z.im} \ {0}] 0) (𝓝 (lam : ℂ)) := by
  rintro ⟨f, hf, hgap, hpos, hlim⟩
  have h1 := ofReal_injective (hf.eq_lowEnergyCoefficient hs hgap hlim)
  exact (h1 ▸ IsForwardAmplitude.lowEnergyCoefficient_nonneg hpos).not_gt hlam

/-- **The exchange of a heavy scalar**: `g²s²/4 (1/(M² - s) + 1/(M² + s))` has the coefficient
`g²/(2M²)` of `s²`. -/
theorem tendsto_heavyExchange (g : ℝ) {M : ℝ} (hM : M ≠ 0) :
    Tendsto (fun s : ℝ => g ^ 2 * s ^ 2 / 4 * (1 / (M ^ 2 - s) + 1 / (M ^ 2 + s)) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (g ^ 2 / (2 * M ^ 2))) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hc : ContinuousAt (fun s : ℝ => g ^ 2 / 4 * (1 / (M ^ 2 - s) + 1 / (M ^ 2 + s))) 0 :=
    continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by simpa)).add (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simpa)))
  have e : g ^ 2 / 4 * (1 / (M ^ 2 - 0) + 1 / (M ^ 2 + 0)) = g ^ 2 / (2 * M ^ 2) := by
    rw [sub_zero, add_zero]
    ring
  refine (e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  field_simp

end PhysicsMath.ParticlePhysics.ForwardDispersion
