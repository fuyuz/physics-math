module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.CondensedMatter.Electrons.TightBinding
public import PhysicsMath.CondensedMatter.ElectronTransport.Boltzmann
public import PhysicsMath.Mathematics.FermiTail

/-!
# Ohm's law fails in a narrow band

Electrons in the band `ε = -2t cos ka` of the tight-binding chain, in a field `E`: `ħk̇ = -eE`. For
every even distribution `f₀` with the period `2π/a` the current of the stationary solution of the
Boltzmann equation is, for fields of any strength,

`j = j₀ x/(1 + x²)`, `x = eEaτ/ħ`, `j₀ = (2eta/πħ) ∫₀^{2π/a} cos(ka) f₀(k) dk`.

For `x > 1` the current decreases when the field grows (**negative differential conductivity**,
Esaki and Tsu), and without collisions, `τ → ∞`, it vanishes: the electrons only perform Bloch
oscillations (`Electrons/BlochOscillations.lean`).

## Physical assumptions
Those of `Boltzmann.lean`, with the band `chainBand` of one dimension and the semiclassical
equation `ħk̇ = -eE`. The wave numbers are taken over one period of the band.

## Main results
- `chain_current`: the formula
- `strictAntiOn_chain_current`: the current decreases for `x > 1`
- `tendsto_chain_current_no_collisions`
- `chain_amplitude_pos`: `j₀ > 0` for Fermi's distribution

## Not covered
Transitions between bands, inhomogeneous states (domains of the field).

## References
- L. Esaki, R. Tsu, *Superlattice and Negative Differential Conductivity in Semiconductors*,
  IBM J. Res. Dev. **14**, 61 (1970)
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Topology

namespace PhysicsMath.CondensedMatter.ElectronTransport

/-- `∫₀^∞ (ds/τ) e^{-s/τ} sin ωs = ωτ/(1 + ω²τ²)`. -/
theorem integral_exp_div_mul_sin {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) :
    ∫ s in Ioi (0 : ℝ), exp (-s / τ) / τ * sin (ω * s) = ω * τ / (1 + (ω * τ) ^ 2) := by
  set z : ℂ := -(τ : ℂ)⁻¹ + ω * Complex.I with hz
  have re : z.re < 0 := by
    simpa [hz, ← Complex.ofReal_inv] using inv_pos.2 hτ
  have h := integral_exp_mul_complex_Ioi re 0
  have i := integrableOn_exp_mul_complex_Ioi re 0
  have im : ∀ s : ℝ, (Complex.exp (z * s)).im = exp (-s / τ) * sin (ω * s) := by
    intro s
    have re' : (z * s).re = -s / τ := by
      simp [hz, ← Complex.ofReal_inv]
      ring
    have im' : (z * s).im = ω * s := by
      simp [hz, ← Complex.ofReal_inv]
    rw [Complex.exp_im, re', im']
  have h2 := congrArg Complex.im h
  rw [show (∫ s in Ioi (0 : ℝ), Complex.exp (z * s)).im
      = ∫ s in Ioi (0 : ℝ), (Complex.exp (z * s)).im from (integral_im i).symm] at h2
  simp only [im, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  have value : (-1 / z).im = ω * τ ^ 2 / (1 + (ω * τ) ^ 2) := by
    have zre : z.re = -τ⁻¹ := by simp [hz, ← Complex.ofReal_inv]
    have zim : z.im = ω := by simp [hz, ← Complex.ofReal_inv]
    have h1 : (1 : ℝ) + (ω * τ) ^ 2 ≠ 0 := by positivity
    rw [Complex.div_im, Complex.normSq_apply, zre, zim]
    have := hτ.ne'
    simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_mul, zero_div, Complex.neg_re,
      Complex.one_re, zero_sub]
    field_simp
  rw [value] at h2
  simp only [div_mul_eq_mul_div]
  rw [integral_div, h2]
  have := hτ.ne'
  field_simp

/-- The **saturation amplitude** `j₀ = (2eta/πħ) ∫₀^{2π/a} cos(ka) f₀(k) dk`. -/
noncomputable def chainAmplitude (e t a ħ : ℝ) (f₀ : ℝ → ℝ) : ℝ :=
  2 * e * t * a / (π * ħ) * ∫ k in (0 : ℝ)..2 * π / a, cos (k * a) * f₀ k

/-- The current density of the electrons of the chain in the stationary solution in the field
`E`: `-2e ∫ v f dk/2π` over one period. -/
noncomputable def chainCurrent (e t a ħ τ E : ℝ) (f₀ : ℝ → ℝ) : ℝ :=
  currentDensity (-e) (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π / a)))
    (groupVelocity ħ (chainBand t a)) (chambers τ (driftFlow (-(e * E / ħ))) f₀)

variable {e t a ħ τ E : ℝ} {f₀ : ℝ → ℝ}

/-- **The current of a narrow band**: `j = j₀ x/(1 + x²)` with `x = eEaτ/ħ`. By
`SolvesBoltzmann.eq_chambers` this is the current of the only bounded stationary solution. -/
theorem chain_current (hτ : 0 < τ) (ha : 0 < a) (hf : Continuous f₀) (heven : f₀.Even)
    (hper : Function.Periodic f₀ (2 * π / a)) :
    chainCurrent e t a ħ τ E f₀
      = chainAmplitude e t a ħ f₀
        * ((e * E * a * τ / ħ) / (1 + (e * E * a * τ / ħ) ^ 2)) := by
  set P := 2 * π / a with hP
  have P0 : 0 < P := div_pos two_pi_pos ha
  set c := e * E / ħ with hc
  set w := fun s => exp (-s / τ) / τ with hw
  set v : ℝ → ℝ := fun k => 2 * t * a * sin (k * a) / ħ with hv
  have hgv : groupVelocity ħ (chainBand t a) = v := funext (groupVelocity_chainBand ħ t a)
  have contv : Continuous v := by fun_prop
  have aP : a * P = 2 * π := by
    rw [hP]
    field_simp
  have pv : Function.Periodic v P := by
    intro k
    have : (k + P) * a = k * a + 2 * π := by rw [add_mul, mul_comm P, aP]
    simp only [hv, this, sin_add_two_pi]
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, |f₀ k| ≤ M := by
    obtain ⟨M, hM⟩ := hper.isBounded_of_continuous P0.ne' hf |>.exists_norm_le
    exact ⟨M, fun k => hM _ (mem_range_self k)⟩
  have shiftflow : ∀ s k : ℝ, driftFlow (-c) (-s) k = k + s * c := by
    intro s k
    change k + -s • -c = k + s * c
    rw [smul_eq_mul, neg_mul_neg]
  -- exchange the order of the integrations
  have swap : ∫ k in (0 : ℝ)..P, chambers τ (driftFlow (-c)) f₀ k * v k
      = ∫ s in Ioi (0 : ℝ), w s * ∫ k in (0 : ℝ)..P, f₀ (k + s * c) * v k := by
    have int : Integrable (Function.uncurry fun k s => w s * (f₀ (k + s * c) * v k))
        ((volume.restrict (Ioc 0 P)).prod (volume.restrict (Ioi 0))) := by
      obtain ⟨V, hV⟩ : ∃ V, ∀ k, |v k| ≤ V := by
        obtain ⟨V, hV⟩ := pv.isBounded_of_continuous P0.ne' contv |>.exists_norm_le
        exact ⟨V, fun k => hV _ (mem_range_self k)⟩
      have base : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * w p.2)
          ((volume.restrict (Ioc 0 P)).prod (volume.restrict (Ioi 0))) :=
        (integrable_const 1).mul_prod (integrableOn_exp_div hτ)
      refine Integrable.mono' (base.const_mul (M * V)) ?_ (ae_of_all _ fun p => ?_)
      · exact (Continuous.aestronglyMeasurable (by simp only [hw]; fun_prop))
      · have w0 : 0 ≤ w p.2 := div_nonneg (exp_pos _).le hτ.le
        rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_of_nonneg w0, one_mul,
          mul_comm (M * V)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hV _) (norm_nonneg _)
          ((abs_nonneg _).trans (hM 0))) w0
    rw [intervalIntegral.integral_of_le P0.le]
    simp only [intervalIntegral.integral_of_le P0.le, ← integral_const_mul]
    rw [← integral_integral_swap int]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [chambers, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [shiftflow, hw, mul_assoc]
  -- shift the variable and use that `f₀` is even
  have cosint : IntervalIntegrable (fun k => cos (k * a) * f₀ k) volume 0 P :=
    (by fun_prop : Continuous fun k => cos (k * a) * f₀ k).intervalIntegrable _ _
  have sinint : IntervalIntegrable (fun k => sin (k * a) * f₀ k) volume 0 P :=
    (by fun_prop : Continuous fun k => sin (k * a) * f₀ k).intervalIntegrable _ _
  have sin0 : ∫ k in (0 : ℝ)..P, sin (k * a) * f₀ k = 0 := by
    set g := fun k => sin (k * a) * f₀ k with hg
    have pg : Function.Periodic g P := by
      intro k
      have : (k + P) * a = k * a + 2 * π := by rw [add_mul, mul_comm P, aP]
      simp only [hg, this, sin_add_two_pi, hper k]
    have odd : ∀ k, g (-k) = -g k := fun k => by
      simp only [hg, neg_mul, sin_neg, heven k]
    have h1 := pg.intervalIntegral_add_eq 0 (-(P / 2))
    rw [zero_add, show -(P / 2) + P = P / 2 by ring] at h1
    have h2 := intervalIntegral.integral_comp_neg (a := -(P / 2)) (b := P / 2) g
    simp only [odd, intervalIntegral.integral_neg, neg_neg] at h2
    rw [h1]
    linarith
  have inner : ∀ s : ℝ, ∫ k in (0 : ℝ)..P, f₀ (k + s * c) * v k
      = -(2 * t * a / ħ) * sin (c * a * s)
        * ∫ k in (0 : ℝ)..P, cos (k * a) * f₀ k := by
    intro s
    have per : Function.Periodic (fun k => f₀ k * v (k - s * c)) P := by
      intro k
      simp only [add_sub_right_comm, pv (k - s * c), hper k]
    have h1 := intervalIntegral.integral_comp_add_right
      (fun k => f₀ k * v (k - s * c)) (a := 0) (b := P) (s * c)
    simp only [add_sub_cancel_right] at h1
    have h2 := per.intervalIntegral_add_eq (s * c) 0
    rw [zero_add, add_comm (s * c)] at h2
    rw [zero_add] at h1
    rw [h1, h2]
    have expand : ∀ k, f₀ k * v (k - s * c)
        = 2 * t * a / ħ * cos (c * a * s) * (sin (k * a) * f₀ k)
          - 2 * t * a / ħ * sin (c * a * s) * (cos (k * a) * f₀ k) := by
      intro k
      have : (k - s * c) * a = k * a - c * a * s := by ring
      simp only [hv, this, sin_sub]
      ring
    simp only [expand]
    rw [intervalIntegral.integral_sub (sinint.const_mul _) (cosint.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sin0]
    ring
  have total : ∫ k in (0 : ℝ)..P, chambers τ (driftFlow (-c)) f₀ k * v k
      = -(2 * t * a / ħ) * (∫ k in (0 : ℝ)..P, cos (k * a) * f₀ k)
        * (c * a * τ / (1 + (c * a * τ) ^ 2)) := by
    rw [swap, ← integral_exp_div_mul_sin hτ (c * a), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [inner, hw]
    ring
  have x : e * E * a * τ / ħ = c * a * τ := by
    rw [hc]
    ring
  rw [chainCurrent, currentDensity, hgv, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 two_pi_pos.le), ← intervalIntegral.integral_of_le P0.le,
    ← hc]
  simp only [smul_eq_mul]
  rw [total, x, chainAmplitude, ← hP]
  ring

/-- `x/(1 + x²)` decreases for `x ≥ 1`. -/
theorem strictAntiOn_div_one_add_sq : StrictAntiOn (fun x : ℝ => x / (1 + x ^ 2)) (Ici 1) := by
  intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (y - x) * (x * y - 1) :=
    mul_pos (sub_pos.2 hxy) (sub_pos.2 (by nlinarith))
  nlinarith

/-- **Negative differential conductivity**: for `x = eEaτ/ħ > 1` the current decreases when the
field grows. -/
theorem strictAntiOn_chain_current (hτ : 0 < τ) (ha : 0 < a) (he : 0 < e) (hħ : 0 < ħ)
    (hf : Continuous f₀) (heven : f₀.Even) (hper : Function.Periodic f₀ (2 * π / a))
    (hj : 0 < chainAmplitude e t a ħ f₀) :
    StrictAntiOn (fun E => chainCurrent e t a ħ τ E f₀) (Ici (ħ / (e * a * τ))) := by
  intro E₁ h₁ E₂ _ h
  have pos : 0 < e * a * τ / ħ := by positivity
  have scale : ∀ E, e * E * a * τ / ħ = e * a * τ / ħ * E := fun E => by ring
  have one : e * a * τ / ħ * (ħ / (e * a * τ)) = 1 := by
    have := hτ.ne'
    have := ha.ne'
    have := he.ne'
    have := hħ.ne'
    field_simp
  have mem : ∀ E, ħ / (e * a * τ) ≤ E → e * a * τ / ħ * E ∈ Ici (1 : ℝ) := fun E hE =>
    mem_Ici.2 (one.symm.le.trans (mul_le_mul_of_nonneg_left hE pos.le))
  simp only [chain_current hτ ha hf heven hper, scale]
  exact mul_lt_mul_of_pos_left (strictAntiOn_div_one_add_sq (mem _ h₁)
    (mem _ (le_trans h₁ h.le)) (mul_lt_mul_of_pos_left h pos)) hj

/-- **Without collisions there is no current**: `j → 0` for `τ → ∞` in any field `E ≠ 0`. -/
theorem tendsto_chain_current_no_collisions (ha : 0 < a) (he : e ≠ 0) (hħ : ħ ≠ 0) (hE : E ≠ 0)
    (hf : Continuous f₀) (heven : f₀.Even) (hper : Function.Periodic f₀ (2 * π / a)) :
    Tendsto (fun τ => chainCurrent e t a ħ τ E f₀) atTop (𝓝 0) := by
  set c := e * E * a / ħ with hc
  have c0 : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero he hE) ha.ne') hħ
  have lim : Tendsto (fun τ : ℝ => (c * τ)⁻¹ / ((c * τ)⁻¹ ^ 2 + 1)) atTop (𝓝 (0 / (0 ^ 2 + 1))) := by
    have h : Tendsto (fun τ : ℝ => (c * τ)⁻¹) atTop (𝓝 0) := by
      simp only [mul_inv]
      simpa using tendsto_inv_atTop_zero.const_mul c⁻¹
    exact h.div ((h.pow 2).add_const 1) (by norm_num)
  have h := lim.const_mul (chainAmplitude e t a ħ f₀)
  rw [zero_div, mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ => ?_)
  have x : e * E * a * τ / ħ = c * τ := by
    rw [hc]
    ring
  dsimp only
  rw [chain_current hτ ha hf heven hper, x]
  have : c * τ ≠ 0 := mul_ne_zero c0 hτ.ne'
  field_simp

/-- For Fermi's distribution of the band `-2t cos ka` with `t > 0` the amplitude `j₀` is positive:
the current of weak fields is in the direction of the field. -/
theorem chain_amplitude_pos {μ T : ℝ} (he : 0 < e) (ht : 0 < t) (ha : 0 < a) (hħ : 0 < ħ)
    (hT : 0 < T) :
    0 < chainAmplitude e t a ħ fun k => fermi ((chainBand t a k - μ) / T) := by
  set f := fun k => fermi ((chainBand t a k - μ) / T) with hf
  set P := 2 * π / a with hP
  have P0 : 0 < P := div_pos two_pi_pos ha
  have contf : Continuous f :=
    continuous_fermi.comp (by unfold chainBand; fun_prop)
  have half : P / 2 * a = π := by
    rw [hP]
    field_simp
  have flip : ∀ k, (k + P / 2) * a = k * a + π := fun k => by rw [add_mul, half]
  have per : Function.Periodic (fun k => cos (k * a) * f k) P := by
    intro k
    have : (k + P) * a = k * a + 2 * π := by
      rw [add_mul, hP]
      field_simp
    simp only [hf, chainBand, this, cos_add_two_pi]
  have i1 : IntervalIntegrable (fun k => cos (k * a) * f k) volume 0 P :=
    (by fun_prop : Continuous fun k => cos (k * a) * f k).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun k => cos ((k + P / 2) * a) * f (k + P / 2)) volume 0 P :=
    (by fun_prop : Continuous fun k => cos ((k + P / 2) * a) * f (k + P / 2)).intervalIntegrable _ _
  have shift : ∫ k in (0 : ℝ)..P, cos ((k + P / 2) * a) * f (k + P / 2)
      = ∫ k in (0 : ℝ)..P, cos (k * a) * f k := by
    rw [intervalIntegral.integral_comp_add_right (fun k => cos (k * a) * f k), zero_add,
      add_comm P, per.intervalIntegral_add_eq (P / 2) 0, zero_add]
  -- the states at `k` and `k + π/a` together
  have pointwise : ∀ k, cos (k * a) ≠ 0 →
      0 < cos (k * a) * f k + cos ((k + P / 2) * a) * f (k + P / 2) := by
    intro k hk
    have e1 : (chainBand t a k - μ) / T = (-(2 * t * cos (k * a)) - μ) / T := by
      rw [chainBand, neg_mul]
    have e2 : (chainBand t a (k + P / 2) - μ) / T = (2 * t * cos (k * a) - μ) / T := by
      rw [chainBand, flip, cos_add_pi, neg_mul_neg]
    have h : (-(2 * t * cos (k * a)) - μ) / T ≠ (2 * t * cos (k * a) - μ) / T := by
      intro h
      rw [div_left_inj₀ hT.ne', sub_left_inj, neg_eq_self] at h
      exact (mul_ne_zero (mul_ne_zero two_ne_zero ht.ne') hk) h
    have pos := fermi_sub_mul_sub_pos h
    have diff : (2 * t * cos (k * a) - μ) / T - (-(2 * t * cos (k * a)) - μ) / T
        = 4 * t / T * cos (k * a) := by ring
    rw [diff] at pos
    simp only [hf, e1, e2, flip, cos_add_pi]
    have key := pos_of_mul_pos_right (a := 4 * t / T)
      (b := cos (k * a) * (fermi ((-(2 * t * cos (k * a)) - μ) / T)
        - fermi ((2 * t * cos (k * a) - μ) / T))) (pos.trans_eq (by ring))
      (div_pos (by positivity) hT).le
    linear_combination key
  have sum : 0 < ∫ k in (0 : ℝ)..P,
      (cos (k * a) * f k + cos ((k + P / 2) * a) * f (k + P / 2)) := by
    have nonneg : ∀ k, 0 ≤ cos (k * a) * f k + cos ((k + P / 2) * a) * f (k + P / 2) := by
      intro k
      rcases eq_or_ne (cos (k * a)) 0 with h | h
      · rw [flip, cos_add_pi, h]
        simp
      · exact (pointwise k h).le
    refine intervalIntegral.integral_pos P0 (by fun_prop) (fun k _ => nonneg k)
      ⟨0, left_mem_Icc.2 P0.le, pointwise 0 ?_⟩
    rw [zero_mul, cos_zero]
    exact one_ne_zero
  rw [intervalIntegral.integral_add i1 i2, shift] at sum
  refine mul_pos (div_pos (by positivity) (by positivity)) ?_
  rw [← hP]
  linarith

end PhysicsMath.CondensedMatter.ElectronTransport
