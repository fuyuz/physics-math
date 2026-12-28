module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.StuartLandau

/-!
# The ansatz of Ott and Antonsen

Infinitely many oscillators of one natural frequency `ω`, driven by an order parameter `z`, have a
phase density `f(t, θ)` that obeys the **continuity equation** `∂ₜf + ∂_θ(f v) = 0` with
`v = ω + K Im(z e^{-iθ})`, that is `v = ω + K r sin(ψ - θ)`. The Poisson kernel
`f = (1 - |a|²) / (2π |e^{iθ} - a|²)` solves it if the amplitude `a`, the mean of `e^{iθ}`, obeys
`a' = iω a + (K/2)(z - z̄ a²)`. If all oscillators are identical, `z = a`, and the amplitude
equation is solved explicitly.

## Physical assumptions
The continuity equation for infinitely many oscillators is the description used here; that it is
the limit of finitely many oscillators is **not** proven. For a Lorentz distribution of
frequencies Ott and Antonsen obtain a closed equation for `z` by residues, under analyticity in
`ω`; this step is **not** proven here.

## Main definitions
- `oaDensity a θ`

## Main results
- `integral_oaDensity`, `integral_oaDensity_mul_exp`
- `oaDensity_continuity`
- `hasDerivAt_identical_amplitude`, `tendsto_norm_identical_amplitude`: identical oscillators with
  `K > 0` synchronize completely from every state of the family with `a ≠ 0`

## References
- E. Ott, T. M. Antonsen, *Low dimensional behavior of large systems of globally coupled
  oscillators*, Chaos **18**, 037113 (2008)
-/

@[expose] public section

open Complex ComplexConjugate Set Filter Metric
open scoped Real Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

/-- The **Poisson kernel** as a density of phases with the mean phase factor `a`, `|a| < 1`. -/
noncomputable def oaDensity (a : ℂ) (θ : ℝ) : ℝ :=
  (1 - normSq a) / (2 * π * normSq (exp (θ * I) - a))

/-- The velocity `ω + K Im(z e^{-iθ})` of an oscillator in the field of the order parameter `z`. -/
noncomputable def oaVelocity (ω K : ℝ) (z : ℂ) (θ : ℝ) : ℝ :=
  ω + K * (z * exp (-(θ * I))).im

private theorem average_poisson {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f
    (ball 0 1)) : ∫ θ in (0 : ℝ)..2 * π, oaDensity a θ • f (exp (θ * I)) = f a := by
  have hw : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
  have h := hf.circleAverage_poissonKernel_smul hw
  have h' : Real.circleAverage (poissonKernel 0 a • f) 0 1 = f a := by simpa using h
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h'
  rw [← h']
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hc : circleMap 0 1 θ = exp (θ * I) := by simp [circleMap_zero]
  have hk : poissonKernel 0 a (exp (θ * I))
      = (1 - normSq a) / normSq (exp (θ * I) - a) := by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_exp_ofReal_mul_I, one_pow, Complex.sq_norm,
      Complex.sq_norm]
  simp only [Pi.smul_apply', hc, hk, smul_smul, oaDensity]
  congr 1
  ring

/-- The density is normalized. -/
theorem integral_oaDensity {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, oaDensity a θ = 1 := by
  have h := average_poisson ha (f := fun _ => 1) diffContOnCl_const
  have h1 : ∀ θ, oaDensity a θ • (1 : ℂ) = (oaDensity a θ : ℂ) := fun θ => by
    rw [real_smul, mul_one]
  simp only [h1, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- **The amplitude is the mean of `e^{iθ}`**, the order parameter of the oscillators. -/
theorem integral_oaDensity_mul_exp {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, oaDensity a θ • exp (θ * I) = a :=
  average_poisson ha (f := fun w => w) differentiable_id.diffContOnCl

/-- **Ott and Antonsen**: the Poisson kernel solves the continuity equation if its amplitude obeys
`a' = iω a + (K/2)(z - z̄ a²)`. -/
theorem oaDensity_continuity {a : ℝ → ℂ} {z : ℂ} {ω K t : ℝ}
    (ha : HasDerivAt a (I * ω * a t + K / 2 * (z - conj z * a t ^ 2)) t) (h1 : ‖a t‖ < 1)
    (θ : ℝ) : ∃ dt dθ : ℝ, HasDerivAt (fun s => oaDensity (a s) θ) dt t ∧
      HasDerivAt (fun x => oaDensity (a t) x * oaVelocity ω K z x) dθ θ ∧ dt + dθ = 0 := by
  set p := (a t).re with hp
  set q := (a t).im with hq
  set m := z.re with hm
  set n := z.im with hn
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  set D := (c - p) ^ 2 + (s - q) ^ 2 with hD
  have hN : ∀ (b : ℂ) (x : ℝ), normSq (exp (x * I) - b)
      = (Real.cos x - b.re) ^ 2 + (Real.sin x - b.im) ^ 2 := fun b x => by
    rw [normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  have hD0 : D ≠ 0 := by
    have h : exp (θ * I) - a t ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [← h, norm_exp_ofReal_mul_I] at h1
      exact lt_irrefl _ h1
    have := normSq_pos.mpr h
    rw [hN] at this
    exact this.ne'
  set a' := I * ω * a t + K / 2 * (z - conj z * a t ^ 2) with ha'
  have hre : a'.re = -(ω * q) + K / 2 * (m - (m * (p ^ 2 - q ^ 2) + n * (2 * p * q))) := by
    simp only [ha', hp, hq, hm, hn, add_re, sub_re, mul_re, mul_im, sq, conj_re, conj_im, I_re,
      I_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im]
    ring
  have him : a'.im = ω * p + K / 2 * (n - (m * (2 * p * q) - n * (p ^ 2 - q ^ 2))) := by
    simp only [ha', hp, hq, hm, hn, add_im, sub_im, mul_re, mul_im, sq, conj_re, conj_im, I_re,
      I_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im]
    ring
  have hpd : HasDerivAt (fun s => (a s).re) a'.re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t ha
  have hqd : HasDerivAt (fun s => (a s).im) a'.im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t ha
  -- the derivative with respect to time
  have hDt : HasDerivAt (fun u => (c - (a u).re) ^ 2 + (s - (a u).im) ^ 2)
      (-2 * ((c - p) * a'.re + (s - q) * a'.im)) t := by
    refine (((hpd.const_sub c).pow 2).add ((hqd.const_sub s).pow 2)).congr_deriv ?_
    simp only [← hp, ← hq]
    ring
  have hNt : HasDerivAt (fun u => 1 - ((a u).re ^ 2 + (a u).im ^ 2))
      (-2 * (p * a'.re + q * a'.im)) t := by
    refine (((hpd.pow 2).add (hqd.pow 2)).const_sub 1).congr_deriv ?_
    simp only [← hp, ← hq]
    ring
  have hft : (fun u => oaDensity (a u) θ) = fun u => (1 - ((a u).re ^ 2 + (a u).im ^ 2))
      / (2 * π * ((c - (a u).re) ^ 2 + (s - (a u).im) ^ 2)) := funext fun u => by
    rw [oaDensity, hN, normSq_apply, ← hc, ← hs, sq (a u).re, sq (a u).im]
  have h2π : (2 * π) ≠ 0 := by positivity
  have hdt := hNt.div (hDt.const_mul (2 * π)) (mul_ne_zero h2π hD0)
  -- the derivative with respect to the phase
  have hDθ : HasDerivAt (fun x => (Real.cos x - p) ^ 2 + (Real.sin x - q) ^ 2)
      (2 * (p * s - q * c)) θ := by
    refine ((((Real.hasDerivAt_cos θ).sub_const p).pow 2).add
      (((Real.hasDerivAt_sin θ).sub_const q).pow 2)).congr_deriv ?_
    rw [← hc, ← hs]
    ring
  have hfx : (fun x => oaDensity (a t) x)
      = fun x => (1 - (p ^ 2 + q ^ 2)) / (2 * π * ((Real.cos x - p) ^ 2
        + (Real.sin x - q) ^ 2)) := funext fun x => by
    rw [oaDensity, hN, normSq_apply, ← hp, ← hq, sq p, sq q]
  have hv : (fun x => oaVelocity ω K z x)
      = fun x => ω + K * (n * Real.cos x - m * Real.sin x) := funext fun x => by
    rw [oaVelocity, mul_im, ← neg_mul, ← ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, hm, hn]
    ring
  have hvd : HasDerivAt (fun x => ω + K * (n * Real.cos x - m * Real.sin x))
      (K * (n * -s - m * c)) θ :=
    ((((Real.hasDerivAt_cos θ).const_mul n).sub ((Real.hasDerivAt_sin θ).const_mul m)).const_mul
      K).const_add ω
  have hfd := (hasDerivAt_const θ (1 - (p ^ 2 + q ^ 2))).div (hDθ.const_mul (2 * π))
    (mul_ne_zero h2π hD0)
  have hdθ := hfd.mul hvd
  have hx := hdθ.congr_of_eventuallyEq
    (f₁ := fun x => oaDensity (a t) x * oaVelocity ω K z x) (Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [congrFun hfx x, congrFun hv x])
  have ht := hdt.congr_of_eventuallyEq (f₁ := fun u => oaDensity (a u) θ)
    (Eventually.of_forall fun u => by
      simp only [Pi.div_apply]
      exact congrFun hft u)
  refine ⟨_, _, ht, hx, ?_⟩
  simp only [Pi.div_apply, ← hp, ← hq, ← hc, ← hs, ← hD, hre, him]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  rw [hD]
  linear_combination (K * ((q * n + p * m - n * s - m * c) + q ^ 2 * (n * s + m * c - q * n - p * m)
    + p ^ 2 * (n * s + m * c - q * n - p * m))) * hcs


/-! ### Identical oscillators -/

variable {ω K : ℝ} {a₀ : ℂ} {t : ℝ}

/-- For identical oscillators, `z = a`, the amplitude equation is solved explicitly. -/
theorem hasDerivAt_identical_amplitude (hK : 0 ≤ K) (ht : 0 ≤ t) :
    HasDerivAt (cubicSolution (K / 2) ω (K / 2) a₀)
      (I * ω * cubicSolution (K / 2) ω (K / 2) a₀ t + K / 2 *
        (cubicSolution (K / 2) ω (K / 2) a₀ t
          - conj (cubicSolution (K / 2) ω (K / 2) a₀ t)
            * cubicSolution (K / 2) ω (K / 2) a₀ t ^ 2)) t := by
  refine (hasDerivAt_cubicSolution (div_nonneg hK two_pos.le) ht).congr_deriv ?_
  set b := cubicSolution (K / 2) ω (K / 2) a₀ t
  have h : conj b * b = (‖b‖ : ℂ) ^ 2 := conj_mul' b
  rw [cubicField, sq b, ← mul_assoc (conj b), h]
  push_cast
  ring

/-- The amplitude of identical oscillators stays inside the unit disc. -/
theorem norm_identical_amplitude_lt_one (hK : 0 < K) (ha : ‖a₀‖ < 1) (ht : 0 ≤ t) :
    ‖cubicSolution (K / 2) ω (K / 2) a₀ t‖ < 1 := by
  have h := norm_sq_cubicSolution (μ := K / 2) (ω := ω) (b := K / 2) (z₀ := a₀)
    (by positivity) ht
  have hE : expSquareIntegral (K / 2) t = (Real.exp (K * t) - 1) / K := by
    have h2 : ∀ s, 2 * (K / 2) * s = K * s := fun s => by ring
    simp only [expSquareIntegral, h2]
    rw [intervalIntegral.integral_comp_mul_left _ hK.ne', integral_exp, mul_zero,
      Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
  have h3 : 2 * (K / 2) * ‖a₀‖ ^ 2 * ((Real.exp (K * t) - 1) / K)
      = ‖a₀‖ ^ 2 * (Real.exp (K * t) - 1) := by
    field_simp
  rw [hE, h3, show 2 * (K / 2) * t = K * t by ring] at h
  have h0 : ‖a₀‖ ^ 2 < 1 := by
    rw [sq_lt_one_iff₀ (norm_nonneg _)]
    exact ha
  have h1 : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK.le ht)
  have h2 : 0 < 1 + ‖a₀‖ ^ 2 * (Real.exp (K * t) - 1) := by
    have := mul_nonneg (sq_nonneg ‖a₀‖) (sub_nonneg.mpr h1)
    linarith
  rw [← sq_lt_one_iff₀ (norm_nonneg _), h, div_lt_one h2]
  linarith

/-- **Identical oscillators synchronize completely**: `|a| → 1`. -/
theorem tendsto_norm_identical_amplitude (hK : 0 < K) (ha : a₀ ≠ 0) :
    Tendsto (fun t => ‖cubicSolution (K / 2) ω (K / 2) a₀ t‖) atTop (𝓝 1) := by
  have h := (tendsto_cubicSolution_cycle (ω := ω) (half_pos hK) (half_pos hK) ha).norm
  rw [norm_zero] at h
  have h1 : ∀ t : ℝ, ‖(√(K / 2 / (K / 2)) : ℂ) * (a₀ / (‖a₀‖ : ℂ)) * exp (ω * I * t)‖ = 1 :=
    fun t => by
      have h2 : ‖exp (ω * I * t)‖ = 1 := by
        rw [show (ω : ℂ) * I * t = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      rw [div_self (half_pos hK).ne', Real.sqrt_one, ofReal_one, one_mul, norm_mul, norm_div,
        norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr ha), one_mul, h2]
  have h3 : Tendsto (fun t => ‖cubicSolution (K / 2) ω (K / 2) a₀ t‖ - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) h
    rw [Real.norm_eq_abs, ← h1 t]
    exact abs_norm_sub_norm_le _ _
  simpa using h3.add_const 1

end PhysicsMath.StatisticalMechanics.SelfOrganization
