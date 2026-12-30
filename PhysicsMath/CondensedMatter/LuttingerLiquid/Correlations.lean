module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.CondensedMatter.LuttingerLiquid.GroundState
public import PhysicsMath.Mathematics.LogCosineSeries

/-!
# Correlations of the Luttinger liquid: power laws and no jump at the Fermi surface

The difference of the phase fields at two points of the ring at the angle `θ = 2πx/L` is made of the
densities of `Liquid.lean`: `φ(x) - φ(0) = ∑_{q>0} (i/2q)((e^{iqθ} - 1)ρ(q) - (e^{-iqθ} - 1)ρ(-q))`
with the total density `ρ(q) = √q (b' + d)` of both directions. In the ground state the mean square
of the part with momenta `±q` is `K (1 - cos qθ)/q`. With the cutoff `e^{-aq}`, `a = 2πα/L`, the
sum over `q` tends for `L → ∞` to `(K/2) log(1 + x²/α²)`. So the correlation of the density with
wave number `2k_F` decays as `x^{-2K}`: **power laws with exponents that depend on the
interaction**, instead of the `x^{-2}` of free fermions.

The one-particle function of the right movers is `G(x) = (i/2π)(x + iα)⁻¹ (α²/(α² + x²))^γ`,
`γ = (K + 1/K - 2)/4`. For `γ > 0` it is integrable, so the distribution of the momenta is
continuous: **there is no jump at the Fermi surface**, unlike for free fermions. `G(x)` is the mean
of `ψ†(x) ψ(0)`, so the wave number `k` in its Fourier integral is counted from `k_F` *into* the
sea: `k > 0` are the levels below the Fermi surface.

## Physical assumptions
Those of `Liquid.lean`. In addition:
- The field `φ` is defined by the densities (`∂ₓφ = -π n`), and the **cutoff** `e^{-aq}` at a fixed
  length `α` stands for the range of the interaction and the width of the band; it is an input.
- The expectation value of the exponential of the field, which is Gaussian, is **taken** to be
  `e^{-⟨·²⟩/2}` (not derived here from the operators).
- The formula for the one-particle function `G` (bosonization of the fermion field) is **an input**.

## Main results
- `hasSum_normSq_phaseMode`: the mean square `K (1 - cos qθ)/q` of one momentum in the ground state
- `hasSum_phaseMeanSquare`, `tendsto_phaseMeanSquare`: the sum, and its limit
- `tendsto_exp_neg_two_mul_phaseMeanSquare`, `tendsto_rpow_mul_densityWaveCorrelation`: the power
  law `x^{-2K}`
- `continuous_momentumDistribution`: for `γ > 0` the distribution of momenta is continuous
- `integral_stepDistribution`: for `γ = 0`, `G` is the Fourier integral of `e^{-αk}` for `k > 0`
  (inside the sea) and `0` for `k < 0`, a step of height `1` (`tendsto_stepDistribution`)

## Not covered
The other parts of the density correlation; the fermion field operator. For `γ = 0` the function `G`
is not integrable, and the direction "distribution from `G`" is only meant in the sense that `G` is
the Fourier integral of the step.

## References
- F. D. M. Haldane, *Effective Harmonic-Fluid Approach to Low-Energy Properties of
  One-Dimensional Quantum Fluids*, Phys. Rev. Lett. **47**, 1840 (1981)
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
- J. M. Luttinger, *An Exactly Soluble Model of a Many-Fermion System*, J. Math. Phys. **4**,
  1154 (1963)
-/

@[expose] public section

open Real Filter MeasureTheory Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {v g₄ g₂ a α γ K : ℝ}

/-! ### The phase field -/

/-- The part of momenta `±q` of the difference `φ(θ) - φ(0)` of the phase fields,
`(i/2q)((e^{iqθ} - 1) ρ(q) - (e^{-iqθ} - 1) ρ(-q))`, with `ρ(q) = √q (b' + d)` and
`ρ(-q) = √q (b + d')`; `b`, `d` are represented as in `GroundState.lean`. -/
noncomputable def phaseMode (q : ℕ) (θ : ℝ) : Module.End ℂ TwoModeSpace :=
  (Complex.I / (2 * q)) •
    ((Complex.exp ((q * θ : ℝ) * Complex.I) - 1) • ((√q : ℝ) : ℂ) • (raiseFirst + lowerSecond)
      - (Complex.exp (-(q * θ : ℝ) * Complex.I) - 1) •
        ((√q : ℝ) : ℂ) • (lowerFirst + raiseSecond))

private theorem normSq_exp_sub_one (s : ℝ) :
    ‖Complex.exp (s * Complex.I) - 1‖ ^ 2 = 2 * (1 - cos s) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  linear_combination sin_sq_add_cos_sq s

/-- The mean square of `φ(θ) - φ(0)` for one momentum in the state `|t⟩`. -/
private theorem hasSum_normSq_phaseMode_squeezed {t : ℝ} (ht : |t| < 1) (q : ℕ) (θ : ℝ) :
    HasSum (fun p => ‖phaseMode q θ (squeezedState t) p‖ ^ 2)
      ((1 + t) / (1 - t) * ((1 - cos (q * θ)) / q)) := by
  have ht1 := abs_lt.1 ht
  have h1t : 1 - t ≠ 0 := by linarith [ht1.2]
  have hs : 0 < 1 - t ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 ht)
  set N : ℝ := √(1 - t ^ 2) with hN
  -- the amplitudes lie next to the diagonal
  have hup : ∀ m : ℕ, phaseMode q θ (squeezedState t) (m + 1, m)
      = (Complex.I / (2 * q)) * (Complex.exp ((q * θ : ℝ) * Complex.I) - 1)
        * ((√q * √(m + 1) * N * t ^ m * (1 + t) : ℝ) : ℂ) := by
    intro m
    have h1 : m + 1 ≠ m := by omega
    have h2 : m + 1 + 1 ≠ m := by omega
    have h3 : m + 1 ≠ m - 1 := by omega
    have e : (√m : ℂ) * squeezedState t (m + 1, m - 1) = 0 := by
      rcases m with - | m
      · simp
      · rw [squeezedState, ite_eq_right (show ¬(m + 1 + 1 = m + 1 - 1) by omega), mul_zero]
    simp only [phaseMode, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, raiseFirst_apply, lowerSecond_apply,
      lowerFirst_apply, raiseSecond_apply, Nat.add_sub_cancel, e, add_zero]
    simp only [squeezedState, ite_eq_left, ite_eq_right h2, mul_zero, sub_zero,
      Nat.cast_add_one, ← hN]
    push_cast
    rw [pow_succ (t : ℂ) m]
    ring
  have hdown : ∀ m : ℕ, phaseMode q θ (squeezedState t) (m, m + 1)
      = -((Complex.I / (2 * q)) * (Complex.exp (-(q * θ : ℝ) * Complex.I) - 1)
        * ((√q * √(m + 1) * N * t ^ m * (1 + t) : ℝ) : ℂ)) := by
    intro m
    have h1 : m ≠ m + 1 + 1 := by omega
    have e : (√m : ℂ) * squeezedState t (m - 1, m + 1) = 0 := by
      rcases m with - | m
      · simp
      · rw [squeezedState, ite_eq_right (show ¬(m + 1 - 1 = m + 1 + 1) by omega), mul_zero]
    simp only [phaseMode, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, raiseFirst_apply, lowerSecond_apply,
      lowerFirst_apply, raiseSecond_apply, Nat.add_sub_cancel, e, zero_add]
    simp only [squeezedState, ite_eq_left, ite_eq_right h1, mul_zero, zero_sub,
      Nat.cast_add_one, ← hN]
    push_cast
    rw [pow_succ (t : ℂ) m]
    ring
  have hzero : ∀ p : ℕ × ℕ, p.1 ≠ p.2 + 1 → p.2 ≠ p.1 + 1 →
      phaseMode q θ (squeezedState t) p = 0 := by
    rintro ⟨n, m⟩ h1 h2
    simp only at h1 h2
    have e1 : (√n : ℂ) * squeezedState t (n - 1, m) = 0 := by
      rcases n with - | n
      · simp
      · rw [squeezedState, ite_eq_right (show ¬(n + 1 - 1 = m) by omega), mul_zero]
    have e2 : (√m : ℂ) * squeezedState t (n, m - 1) = 0 := by
      rcases m with - | m
      · simp
      · rw [squeezedState, ite_eq_right (show ¬(n = m + 1 - 1) by omega), mul_zero]
    have e3 : squeezedState t (n, m + 1) = 0 := ite_eq_right h1
    have e4 : squeezedState t (n + 1, m) = 0 := ite_eq_right h2.symm
    simp only [phaseMode, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, raiseFirst_apply, lowerSecond_apply,
      lowerFirst_apply, raiseSecond_apply, e1, e2, e3, e4, mul_zero, add_zero, sub_zero]
  set C : ℝ := (1 - cos (q * θ)) / (2 * q) * (1 - t ^ 2) * (1 + t) ^ 2 with hC
  have hnorm : ∀ (s : ℝ) (m : ℕ), cos s = cos (q * θ) →
      ‖(Complex.I / (2 * q)) * (Complex.exp (s * Complex.I) - 1)
        * ((√q * √(m + 1) * N * t ^ m * (1 + t) : ℝ) : ℂ)‖ ^ 2
      = C * ((m : ℝ) * (t ^ 2) ^ m + (t ^ 2) ^ m) := by
    intro s m hcos
    have hI : ‖Complex.I / (2 * q)‖ = (2 * q : ℝ)⁻¹ := by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, one_div]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hI, normSq_exp_sub_one, hcos, Complex.norm_real,
      norm_eq_abs, sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg q),
      sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1), hN, sq_sqrt hs.le, hC, ← pow_mul t m,
      mul_comm m 2, pow_mul]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    field_simp
  have hsum : HasSum (fun m : ℕ => C * ((m : ℝ) * (t ^ 2) ^ m + (t ^ 2) ^ m))
      (C * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)) := by
    have hr : ‖t ^ 2‖ < 1 := by
      rw [norm_pow, norm_eq_abs]
      exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
      (hasSum_geometric_of_norm_lt_one hr)).mul_left C
  have hA : HasSum (fun p : ℕ × ℕ => if p.1 = p.2 + 1 then
      ‖phaseMode q θ (squeezedState t) p‖ ^ 2 else 0)
      (C * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)) := by
    have hinj : Function.Injective fun m : ℕ => (m + 1, m) := fun x y h => (Prod.ext_iff.1 h).2
    refine (hinj.hasSum_iff fun p hp => ite_eq_right fun h => hp ⟨p.2, Prod.ext h.symm rfl⟩).1
      (hsum.congr_fun fun m => ?_)
    rw [Function.comp_apply, ite_eq_left rfl, hup, hnorm _ _ rfl]
  have hB : HasSum (fun p : ℕ × ℕ => if p.2 = p.1 + 1 then
      ‖phaseMode q θ (squeezedState t) p‖ ^ 2 else 0)
      (C * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)) := by
    have hinj : Function.Injective fun m : ℕ => (m, m + 1) := fun x y h => (Prod.ext_iff.1 h).1
    refine (hinj.hasSum_iff fun p hp => ite_eq_right fun h => hp ⟨p.1, Prod.ext rfl h.symm⟩).1
      (hsum.congr_fun fun m => ?_)
    rw [Function.comp_apply, ite_eq_left rfl, hdown, norm_neg,
      show -((q * θ : ℝ) : ℂ) = ((-(q * θ) : ℝ) : ℂ) by push_cast; ring,
      hnorm _ _ (cos_neg _)]
  have hval : C * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)
      + C * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)
      = (1 + t) / (1 - t) * ((1 - cos (q * θ)) / q) := by
    have h1t' : 1 + t ≠ 0 := by linarith [ht1.1]
    have e : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rcases eq_or_ne q 0 with rfl | hq
    · simp [hC]
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [hC, e]
    field_simp
    ring
  rw [← hval]
  refine (hA.add hB).congr_fun fun p => ?_
  by_cases h1 : p.1 = p.2 + 1
  · have h2 : p.2 ≠ p.1 + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, add_zero]
  by_cases h2 : p.2 = p.1 + 1
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
  rw [ite_eq_right h1, ite_eq_right h2, add_zero, hzero p h1 h2, norm_zero, zero_pow two_ne_zero]

/-- **The fluctuation of the phase in the ground state**: the mean square `‖Xψ‖²` of the part with
momenta `±q` of `φ(θ) - φ(0)` is `K (1 - cos qθ)/q`. -/
theorem hasSum_normSq_phaseMode (hg : |g₂| < v + g₄) (q : ℕ) (θ : ℝ) :
    HasSum (fun p => ‖phaseMode q θ (groundState v g₄ g₂) p‖ ^ 2)
      (luttingerK v g₄ g₂ * ((1 - cos (q * θ)) / q)) := by
  have h1 := sq_mixingU_sub_sq_mixingV hg
  have h2 := sq_mixingU_add_sq_mixingV hg
  have h3 := two_mul_mixingU_mul_mixingV hg
  set U := mixingU v g₄ g₂ with hU
  set V := mixingV v g₄ g₂ with hV
  have hU0 : U ≠ 0 := fun h0 => by
    rw [h0] at h1
    nlinarith [sq_nonneg V]
  have hUV : (U - V) * (U + V) = 1 := by linear_combination h1
  have hsum0 : U + V ≠ 0 := right_ne_zero_of_mul_eq_one hUV
  have ht : |-(V / U)| < 1 := by
    rw [abs_neg, abs_div, div_lt_one (abs_pos.2 hU0), ← sq_lt_sq]
    linarith
  have hK : (1 + -(V / U)) / (1 - -(V / U)) = luttingerK v g₄ g₂ := by
    have hsq : (U - V) ^ 2 = luttingerK v g₄ g₂ := by
      have hu := (luttingerVelocity_pos hg).ne'
      have hmul := luttingerVelocity_mul_K hg
      have e : (U - V) ^ 2 = (v + g₄ - g₂) / luttingerVelocity v g₄ g₂ := by
        rw [sub_div]
        linear_combination h2 - h3
      rw [e, ← hmul, mul_div_cancel_left₀ _ hu]
    rw [← hsq, sub_neg_eq_add, ← sub_eq_add_neg, one_sub_div hU0, one_add_div hU0,
      div_div_div_cancel_right₀ hU0, div_eq_iff hsum0]
    linear_combination -(U - V) * hUV
  rw [← hK]
  exact hasSum_normSq_phaseMode_squeezed ht q θ

/-- The mean square of `φ(θ) - φ(0)` in the ground state with the cutoff `e^{-aq}`. -/
noncomputable def phaseMeanSquare (v g₄ g₂ a θ : ℝ) : ℝ :=
  ∑' q : ℕ, exp (-(a * q)) * ∑' p, ‖phaseMode q θ (groundState v g₄ g₂) p‖ ^ 2

/-- `⟨(φ(θ) - φ(0))²⟩ = (K/2) log(1 + sin²(θ/2)/sinh²(a/2))`. -/
theorem hasSum_phaseMeanSquare (hg : |g₂| < v + g₄) (ha : 0 < a) (θ : ℝ) :
    HasSum (fun q : ℕ => exp (-(a * q)) * ∑' p, ‖phaseMode q θ (groundState v g₄ g₂) p‖ ^ 2)
      (luttingerK v g₄ g₂ / 2 * log (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2)) := by
  have h := (hasSum_exp_div_mul_one_sub_cos ha θ).mul_left (luttingerK v g₄ g₂)
  rw [← mul_assoc, mul_one_div] at h
  refine h.congr_fun fun q => ?_
  rw [(hasSum_normSq_phaseMode hg q θ).tsum_eq]
  ring

/-- **On a long ring** the mean square of the difference of the phases at the distance `x` is
`(K/2) log(1 + x²/α²)`. -/
theorem tendsto_phaseMeanSquare (hg : |g₂| < v + g₄) (hα : 0 < α) (x : ℝ) :
    Tendsto (fun L => phaseMeanSquare v g₄ g₂ (2 * π * α / L) (2 * π * x / L)) atTop
      (𝓝 (luttingerK v g₄ g₂ / 2 * log (1 + x ^ 2 / α ^ 2))) := by
  have h := (((tendsto_sin_div_sinh_atTop x hα.ne').pow 2).const_add 1).log
    (by positivity)
  rw [div_pow] at h
  refine (h.const_mul (luttingerK v g₄ g₂ / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have ha : 0 < 2 * π * α / L := by positivity
  rw [phaseMeanSquare, (hasSum_phaseMeanSquare hg ha _).tsum_eq, div_pow (sin _)]
  have e : ∀ y : ℝ, 2 * π * y / L / 2 = π * y / L := fun y => by ring
  rw [e, e]

/-- The `2k_F` part `cos(2k_F x) e^{-2⟨(φ(x) - φ(0))²⟩}` of the correlation of the density on the
infinite line. -/
noncomputable def densityWaveCorrelation (K α k_F x : ℝ) : ℝ :=
  cos (2 * k_F * x) * exp (-2 * (K / 2 * log (1 + x ^ 2 / α ^ 2)))

/-- `cos(2k_F x) (α²/(α² + x²))^K`; free fermions have `K = 1`. -/
theorem densityWaveCorrelation_eq (hα : α ≠ 0) (k_F x : ℝ) :
    densityWaveCorrelation K α k_F x = cos (2 * k_F * x) * (α ^ 2 / (α ^ 2 + x ^ 2)) ^ K := by
  have h1 : 0 < 1 + x ^ 2 / α ^ 2 := by positivity
  have e : α ^ 2 / (α ^ 2 + x ^ 2) = (1 + x ^ 2 / α ^ 2)⁻¹ := by
    have : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    rw [one_add_div this, inv_div]
  rw [densityWaveCorrelation, e, inv_rpow h1.le, ← rpow_neg h1.le, rpow_def_of_pos h1]
  ring_nf

/-- The Gaussian average of the ring at finite length tends to the envelope of
`densityWaveCorrelation`. -/
theorem tendsto_exp_neg_two_mul_phaseMeanSquare (hg : |g₂| < v + g₄) (hα : 0 < α) (x : ℝ) :
    Tendsto (fun L => exp (-2 * phaseMeanSquare v g₄ g₂ (2 * π * α / L) (2 * π * x / L))) atTop
      (𝓝 ((α ^ 2 / (α ^ 2 + x ^ 2)) ^ luttingerK v g₄ g₂)) := by
  have h := ((tendsto_phaseMeanSquare hg hα x).const_mul (-2)).rexp
  have e := densityWaveCorrelation_eq (K := luttingerK v g₄ g₂) hα.ne' 0 x
  rw [densityWaveCorrelation, mul_zero, zero_mul, cos_zero, one_mul, one_mul] at e
  rwa [e] at h

/-- **A power law**: `x^{2K} (α²/(α² + x²))^K → α^{2K}`, the envelope decays as `x^{-2K}`. -/
theorem tendsto_rpow_mul_densityWaveCorrelation (α K : ℝ) :
    Tendsto (fun x => x ^ (2 * K) * (α ^ 2 / (α ^ 2 + x ^ 2)) ^ K) atTop
      (𝓝 ((α ^ 2) ^ K)) := by
  have h : Tendsto (fun x : ℝ => α ^ 2 / (α ^ 2 / x ^ 2 + 1)) atTop (𝓝 (α ^ 2 / (0 + 1))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop two_ne_zero)).add_const 1) (by norm_num)
  rw [zero_add, div_one] at h
  have h' : Tendsto (fun x : ℝ => (α ^ 2 / (α ^ 2 / x ^ 2 + 1)) ^ K) atTop (𝓝 ((α ^ 2) ^ K)) := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    exact h.rpow_const (Or.inl (pow_ne_zero 2 hα))
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [rpow_mul hx.le, rpow_two, ← mul_rpow (sq_nonneg x) (by positivity)]
  congr 1
  have : x ^ 2 ≠ 0 := by positivity
  rw [div_add_one this, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-! ### The distribution of momenta -/

/-- The one-particle function `G(x) = (i/2π)(x + iα)⁻¹ (α²/(α² + x²))^γ` of the right movers, the
mean of `ψ†(x) ψ(0)` without the factor `e^{-ik_F x}` (an input). -/
noncomputable def oneParticleFunction (α γ x : ℝ) : ℂ :=
  Complex.I / (2 * π) * (x + α * Complex.I)⁻¹ * (((α ^ 2 / (α ^ 2 + x ^ 2)) ^ γ : ℝ) : ℂ)

/-- The distribution `n(k) = ∫ G(x) e^{-ikx} dx` of the momenta `k_F - k`, for an integrable `G`:
`k` is counted from the Fermi surface into the sea. -/
noncomputable def momentumDistribution (α γ k : ℝ) : ℂ :=
  ∫ x, oneParticleFunction α γ x * Complex.exp (-(k * x : ℝ) * Complex.I)

private theorem add_mul_I_ne_zero (hα : α ≠ 0) (x : ℝ) : (x : ℂ) + α * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [hα] at this

theorem continuous_oneParticleFunction (hα : α ≠ 0) :
    Continuous (oneParticleFunction α γ) := by
  unfold oneParticleFunction
  have h : ∀ x : ℝ, 0 < α ^ 2 + x ^ 2 := fun x => by positivity
  refine (continuous_const.mul ((by fun_prop : Continuous fun x : ℝ =>
    (x : ℂ) + α * Complex.I).inv₀ (add_mul_I_ne_zero hα))).mul
    (Complex.continuous_ofReal.comp ?_)
  refine (continuous_const.div (by fun_prop) fun x => (h x).ne').rpow_const fun x => Or.inl ?_
  exact (div_pos (by positivity) (h x)).ne'

/-- **For `γ > 0` the one-particle function is integrable.** -/
theorem integrable_oneParticleFunction (hα : 0 < α) (hγ : 0 < γ) :
    Integrable (oneParticleFunction α γ) := by
  have h1 : Integrable fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(2 * γ + 1) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by simp only [Module.finrank_self, Nat.cast_one]; linarith)
  have h2 := (h1.comp_div hα.ne').const_mul (1 / (2 * π * α))
  refine h2.mono' (continuous_oneParticleFunction hα.ne').aestronglyMeasurable
    (Eventually.of_forall fun x => le_of_eq ?_)
  set w := 1 + (x / α) ^ 2 with hw
  have hw0 : 0 < w := by positivity
  have e1 : α ^ 2 / (α ^ 2 + x ^ 2) = w⁻¹ := by
    rw [hw, div_pow, one_add_div (pow_ne_zero 2 hα.ne'), inv_div]
  have e2 : ‖(x : ℂ) + α * Complex.I‖ = α * w ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_add_mul_I, ← sqrt_eq_rpow, ← sqrt_sq hα.le, ← sqrt_mul (sq_nonneg _),
      sqrt_sq hα.le, hw]
    congr 1
    field_simp
    ring
  have e3 : w ^ (-(2 * γ + 1) / 2) = (w ^ (1 / 2 : ℝ))⁻¹ * w⁻¹ ^ γ := by
    rw [inv_rpow hw0.le, ← rpow_neg hw0.le, ← rpow_neg hw0.le, ← rpow_add hw0]
    ring_nf
  have e4 : ‖Complex.I / (2 * π)‖ = (2 * π)⁻¹ := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs,
      abs_of_pos pi_pos, one_div]
  rw [oneParticleFunction, norm_mul, norm_mul, norm_inv, e1, e2, e4, Complex.norm_real,
    norm_eq_abs, abs_of_nonneg (by positivity), norm_eq_abs, sq_abs, ← hw, e3]
  field_simp

/-- **No jump at the Fermi surface**: for `γ > 0`, that is `K ≠ 1`, the distribution of momenta is
continuous. -/
theorem continuous_momentumDistribution (hα : 0 < α) (hγ : 0 < γ) :
    Continuous (momentumDistribution α γ) := by
  have hi := integrable_oneParticleFunction hα hγ
  have hc : ∀ k x : ℝ, ‖Complex.exp (-(k * x : ℝ) * Complex.I)‖ = 1 := fun k x => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  refine continuous_of_dominated (bound := fun x => ‖oneParticleFunction α γ x‖)
    (fun k => ?_) (fun k => Eventually.of_forall fun x => ?_) hi.norm
    (Eventually.of_forall fun x => by fun_prop)
  · exact hi.aestronglyMeasurable.mul (by fun_prop)
  · rw [norm_mul, hc, mul_one]

/-- The exponent `γ = (K + 1/K - 2)/4` is positive unless `K = 1`. -/
theorem exponent_pos_iff (hK : 0 < K) : 0 < (K + K⁻¹ - 2) / 4 ↔ K ≠ 1 := by
  have e : (K + K⁻¹ - 2) / 4 = (K - 1) ^ 2 / (4 * K) := by
    field_simp
    ring
  rw [e, div_pos_iff_of_pos_right (by positivity), sq_pos_iff, sub_ne_zero]

/-- The step `e^{-αk}` for `k > 0`, `0` otherwise: the distribution of the momenta `k_F - k` of free
fermions with the cutoff. The levels below the Fermi surface (`k > 0`) are filled. -/
noncomputable def stepDistribution (α k : ℝ) : ℝ := if 0 < k then exp (-(α * k)) else 0

/-- **Free fermions** (`γ = 0`): `G(x) = ∫ n(k) e^{ikx} dk/2π` with the step `n`. -/
theorem integral_stepDistribution (hα : 0 < α) (x : ℝ) :
    ∫ k, (stepDistribution α k : ℂ) * Complex.exp ((k * x : ℝ) * Complex.I) / (2 * π)
      = oneParticleFunction α 0 x := by
  have e : (fun k => (stepDistribution α k : ℂ) * Complex.exp ((k * x : ℝ) * Complex.I) / (2 * π))
      = (Ioi (0 : ℝ)).indicator fun k : ℝ =>
        Complex.exp ((x * Complex.I - α) * k) / (2 * π) := by
    funext k
    by_cases hk : 0 < k
    · rw [indicator_of_mem (mem_Ioi.2 hk), stepDistribution, ite_eq_left hk, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [indicator_of_notMem (notMem_Ioi.2 (not_lt.1 hk)), stepDistribution, ite_eq_right hk,
        Complex.ofReal_zero, zero_mul, zero_div]
  have hre : (x * Complex.I - α : ℂ).re < 0 := by simpa using hα
  rw [e, integral_indicator measurableSet_Ioi, integral_div,
    integral_exp_mul_complex_Ioi hre, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    oneParticleFunction, rpow_zero, Complex.ofReal_one, mul_one]
  have h1 := add_mul_I_ne_zero hα.ne' x
  have h2 : (x * Complex.I - α : ℂ) = Complex.I * (x + α * Complex.I) := by
    linear_combination (-(α : ℂ)) * Complex.I_mul_I
  have h3 : (-1 : ℂ) / (Complex.I * (x + α * Complex.I)) = Complex.I / (x + α * Complex.I) := by
    rw [div_eq_div_iff (mul_ne_zero Complex.I_ne_zero h1) h1]
    linear_combination (-((x : ℂ) + α * Complex.I)) * Complex.I_mul_I
  rw [h2, h3]
  ring

/-- The step has the height `1`. -/
theorem tendsto_stepDistribution (α : ℝ) :
    Tendsto (stepDistribution α) (𝓝[>] 0) (𝓝 1)
      ∧ Tendsto (stepDistribution α) (𝓝[<] 0) (𝓝 0) := by
  constructor
  · have h : Tendsto (fun k => exp (-(α * k))) (𝓝[>] 0) (𝓝 (exp (-(α * 0)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, neg_zero, exp_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact (ite_eq_left hk).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k < 0)
    exact (ite_eq_right hk.not_gt).symm

end PhysicsMath.CondensedMatter.LuttingerLiquid
