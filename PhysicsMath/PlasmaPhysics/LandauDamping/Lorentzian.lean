module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhysicsMath.Mathematics.LorentzianFourier
public import PhysicsMath.Mathematics.OscillatorVolterra
public import PhysicsMath.PlasmaPhysics.LandauDamping.Volterra

/-!
# Landau damping for a Lorentzian velocity distribution

For `f₀(v) = (v₀/π)/(v² + v₀²)` the linearized Vlasov equation is solved exactly. With
`A = |k| v₀` and `H(t) = e^{A|t|} S(t)`,
`N(t) = e^{-A|t|} (H(t) - ω_p ∫₀ᵗ sin(ω_p (t - s)) H(s) ds)`.
If the density `S` of free streaming decays faster than `e^{-A t}`, then the density `N`, and
with it the field `E = i e n₀ N/k`, is **damped** like `e^{-A t}`, without any collisions.

## Physical assumptions
- `SolvesLinearVlasov` (`Basic.lean`) with the Lorentzian velocity distribution `f₀`, which
  describes the plasma.

## Main results
- `SolvesLinearVlasov.densityMode_lorentzian`: **the density of every solution**
- `exists_solvesLinearVlasov_lorentzian`: there is a solution for every integrable initial value
- `SolvesLinearVlasov.norm_densityMode_le`: **Landau damping**, `|N(t)| ≤ C' e^{-|k|v₀t}`
- `SolvesLinearVlasov.densityMode_lorentzian_initial`: for the initial values that give
  `S(t) = e^{-a|t|}`, the density is a damped oscillation `∝ e^{-|k|v₀t} cos(ω_p t + φ)` and a term
  `∝ e^{-at}`

## Not covered
- Other velocity distributions, in particular Maxwell's: the asymptotic damping rate there is found
  by analytic continuation of the dielectric function, which is not done here.
- Nonlinear Landau damping.

## References
- L. D. Landau, *On the vibrations of the electronic plasma*, J. Phys. USSR **10**, 25 (1946)
-/

@[expose] public section

open MeasureTheory Complex intervalIntegral Set PhysicsMath.Mathematics
open scoped Interval Real

namespace PhysicsMath.PlasmaPhysics

/-- The derivative `-(v₀/π) 2v/(v² + v₀²)²` of the Lorentzian velocity distribution. -/
noncomputable def lorentzianDeriv (v₀ v : ℝ) : ℝ :=
  -(v₀ / π * (2 * v)) / (v ^ 2 + v₀ ^ 2) ^ 2

/-- The solution of Volterra's equation for the Lorentzian distribution:
`e^{-A|t|} (H(t) - ω_p ∫₀ᵗ sin(ω_p (t - s)) H(s) ds)` with `H(s) = e^{A|s|} S(s)`. -/
noncomputable def lorentzianDensity (ωp A : ℝ) (S : ℝ → ℂ) (t : ℝ) : ℂ :=
  Real.exp (-A * |t|) * (Real.exp (A * |t|) * S t
    - ωp * ∫ s in (0)..t, (Real.sin (ωp * (t - s)) : ℂ) * (Real.exp (A * |s|) * S s))

variable {v₀ k ωp a : ℝ} {f : ℝ → ℝ → ℂ} {g S N : ℝ → ℂ}

theorem hasDerivAt_lorentzian (hv : v₀ ≠ 0) (v : ℝ) :
    HasDerivAt (lorentzian v₀) (lorentzianDeriv v₀ v) v := by
  have h0 : v ^ 2 + v₀ ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const v (v₀ / π)).fun_div ((hasDerivAt_pow 2 v).add_const (v₀ ^ 2)) h0
  refine h.congr_deriv ?_
  rw [lorentzianDeriv]
  simp

theorem integrable_lorentzianDeriv (hv : 0 < v₀) : Integrable (lorentzianDeriv v₀) := by
  refine ((integrable_lorentzian hv).const_mul v₀⁻¹).mono' ?_ (ae_of_all _ fun v => ?_)
  · unfold lorentzianDeriv
    exact (Continuous.div (by fun_prop) (by fun_prop) fun v => by positivity).aestronglyMeasurable
  have h0 : 0 < v ^ 2 + v₀ ^ 2 := by positivity
  have h1 : 2 * |v| * v₀ ≤ v ^ 2 + v₀ ^ 2 := by
    have := two_mul_le_add_sq |v| v₀
    rwa [sq_abs] at this
  have hπ := Real.pi_pos
  have h2 : ‖lorentzianDeriv v₀ v‖ = v₀ / π * (2 * |v|) / (v ^ 2 + v₀ ^ 2) ^ 2 := by
    rw [lorentzianDeriv, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
      abs_of_pos (div_pos hv hπ), abs_mul, abs_two, abs_of_pos (pow_pos h0 2)]
  have h3 : v₀⁻¹ * lorentzian v₀ v - v₀ / π * (2 * |v|) / (v ^ 2 + v₀ ^ 2) ^ 2
      = (v ^ 2 + v₀ ^ 2 - 2 * |v| * v₀) / (π * (v ^ 2 + v₀ ^ 2) ^ 2) := by
    rw [lorentzian]
    field_simp
  rw [h2, ← sub_nonneg, h3]
  exact div_nonneg (sub_nonneg.2 h1) (by positivity)

/-- `f̂₀(u) = e^{-v₀|u|}` for the Lorentzian distribution. -/
theorem velocityFourier_lorentzian (hv : 0 < v₀) (u : ℝ) :
    velocityFourier (lorentzian v₀) u = Real.exp (-v₀ * |u|) :=
  integral_exp_mul_lorentzian hv u

theorem continuous_freeDensity (hg : Integrable g) : Continuous (freeDensity k g) := by
  unfold freeDensity
  refine continuous_of_dominated (F := fun (t v : ℝ) => cexp (-(I * k * v * t)) * g v)
    (bound := fun v => ‖g v‖) (fun t => ?_) (fun t => ae_of_all _ fun v => ?_) hg.norm
    (ae_of_all _ fun v => by fun_prop)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  · rw [norm_mul, show -(I * k * v * t) = ((-(k * v * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]

private theorem continuous_exp_abs_mul (A : ℝ) (hS : Continuous S) :
    Continuous fun t => (Real.exp (A * |t|) : ℂ) * S t := by
  fun_prop

private theorem abs_sub_of_mem_uIcc {s t : ℝ} (hs : s ∈ [[0, t]]) : |t - s| = |t| - |s| := by
  rcases mem_uIcc.1 hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), abs_of_nonneg (sub_nonneg.2 h1)]
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1), abs_of_nonpos (sub_nonpos.2 h0)]
    ring

theorem continuous_lorentzianDensity (A : ℝ) (hS : Continuous S) :
    Continuous (lorentzianDensity ωp A S) := by
  have hH := continuous_exp_abs_mul A hS
  have h : Continuous fun t : ℝ =>
      ∫ s in (0)..t, (Real.sin (ωp * (t - s)) : ℂ) * (Real.exp (A * |s|) * S s) := by
    refine continuous_parametric_intervalIntegral_of_continuous ?_ continuous_id
    exact (continuous_ofReal.comp (by fun_prop)).mul (hH.comp continuous_snd)
  unfold lorentzianDensity
  exact (continuous_ofReal.comp (by fun_prop)).mul (hH.sub (continuous_const.mul h))

/-- **Volterra's equation for the Lorentzian distribution is solved by `lorentzianDensity`**, and
only by it. -/
theorem volterra_lorentzian_iff (hv : 0 < v₀) (hS : Continuous S) (hN : Continuous N) :
    (∀ t, N t = S t - ωp ^ 2 * ∫ s in (0)..t,
        ((t - s : ℝ) : ℂ) * velocityFourier (lorentzian v₀) (k * (t - s)) * N s) ↔
      ∀ t, N t = lorentzianDensity ωp (|k| * v₀) S t := by
  set A := |k| * v₀ with hA
  have h1 : ∀ t : ℝ, (Real.exp (A * |t|) : ℂ) * Real.exp (-A * |t|) = 1 := fun t => by
    rw [← ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hker : ∀ t : ℝ, ∫ s in (0)..t,
        ((t - s : ℝ) : ℂ) * velocityFourier (lorentzian v₀) (k * (t - s)) * N s
      = Real.exp (-A * |t|)
        * ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * (Real.exp (A * |s|) * N s) := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s hs => ?_
    have h : Real.exp (-v₀ * |k * (t - s)|) = Real.exp (-A * |t|) * Real.exp (A * |s|) := by
      rw [← Real.exp_add, abs_mul, abs_sub_of_mem_uIcc hs, hA]
      ring_nf
    simp only [velocityFourier_lorentzian hv, h, ofReal_mul]
    ring
  have hG := volterra_linearKernel_iff (ω := ωp) (continuous_exp_abs_mul A hN)
    (continuous_exp_abs_mul A hS)
  refine Iff.trans (forall_congr' fun t => ?_) (hG.trans (forall_congr' fun t => ?_))
  · rw [hker]
    constructor
    · intro h
      linear_combination (Real.exp (A * |t|) : ℂ) * h
        - ωp ^ 2 * (∫ s in (0)..t, ((t - s : ℝ) : ℂ) * (Real.exp (A * |s|) * N s)) * h1 t
    · intro h
      linear_combination (Real.exp (-A * |t|) : ℂ) * h - (N t - S t) * h1 t
  · unfold lorentzianDensity
    constructor
    · intro h
      linear_combination (Real.exp (-A * |t|) : ℂ) * h - N t * h1 t
    · intro h
      linear_combination (Real.exp (A * |t|) : ℂ) * h
        + (Real.exp (A * |t|) * S t - ωp * ∫ s in (0)..t,
            (Real.sin (ωp * (t - s)) : ℂ) * (Real.exp (A * |s|) * S s)) * h1 t

/-- **The density of every solution** of the linearized Vlasov equation with a Lorentzian
distribution. -/
theorem SolvesLinearVlasov.densityMode_lorentzian
    (h : SolvesLinearVlasov ωp k (lorentzianDeriv v₀) f) (hv : 0 < v₀) (hk : k ≠ 0) (t : ℝ) :
    densityMode f t = lorentzianDensity ωp (|k| * v₀) (freeDensity k (f 0)) t :=
  (volterra_lorentzian_iff hv (continuous_freeDensity (h.integrable 0)) h.continuous_density).1
    (h.volterra hk (integrable_lorentzian hv) (integrable_lorentzianDeriv hv)
      (hasDerivAt_lorentzian hv.ne')) t

/-- There is a solution for every integrable initial value. -/
theorem exists_solvesLinearVlasov_lorentzian (hv : 0 < v₀) (hk : k ≠ 0) (hg : Integrable g)
    (ωp : ℝ) : ∃ f, SolvesLinearVlasov ωp k (lorentzianDeriv v₀) f ∧ f 0 = g := by
  have hS := continuous_freeDensity (k := k) hg
  have hN := continuous_lorentzianDensity (ωp := ωp) (|k| * v₀) hS
  have h := solvesLinearVlasov_duhamelMode (ωp := ωp) hk (integrable_lorentzian hv)
    (integrable_lorentzianDeriv hv) (hasDerivAt_lorentzian hv.ne') hg hN
    ((volterra_lorentzian_iff hv hS hN).2 fun _ => rfl)
  exact ⟨_, h.1, h.2.2⟩

/-- **Landau damping**: if the density of free streaming decays like `e^{-at}` with `a > |k|v₀`,
then the density, and with it the field, decays like `e^{-|k|v₀t}`. -/
theorem SolvesLinearVlasov.norm_densityMode_le
    (h : SolvesLinearVlasov ωp k (lorentzianDeriv v₀) f) (hv : 0 < v₀) (hk : k ≠ 0) {C : ℝ}
    (ha : |k| * v₀ < a) (hS : ∀ t, 0 ≤ t → ‖freeDensity k (f 0) t‖ ≤ C * Real.exp (-a * t))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖densityMode f t‖ ≤ C * (1 + |ωp| / (a - |k| * v₀)) * Real.exp (-(|k| * v₀) * t) := by
  set A := |k| * v₀ with hA
  set δ := a - A with hδ
  have hδ0 : 0 < δ := sub_pos.2 ha
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hS 0 le_rfl)
    rwa [mul_zero, Real.exp_zero, mul_one] at h0
  have hH : ∀ s, 0 ≤ s → ‖(Real.exp (A * |s|) : ℂ) * freeDensity k (f 0) s‖
      ≤ C * Real.exp (-δ * s) := by
    intro s hs
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (hS s hs) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, hδ]
    ring_nf
  -- the integral of the sine against `H` is bounded
  have hI : ‖∫ s in (0)..t, (Real.sin (ωp * (t - s)) : ℂ)
      * (Real.exp (A * |s|) * freeDensity k (f 0) s)‖ ≤ C / δ := by
    have hbound : ∫ s in (0)..t, C * Real.exp (-δ * s) = C * (1 - Real.exp (-δ * t)) / δ := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s => -(C / δ) * Real.exp (-δ * s))
          (C * Real.exp (-δ * s)) s := fun s => by
        refine (((hasDerivAt_id' s).const_mul (-δ)).exp.const_mul _).congr_deriv ?_
        field_simp
      rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_zero, Real.exp_zero]
      ring
    refine (norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun s => C * Real.exp (-δ * s))
        _ _)).trans ?_
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hH s hs.1.le)
    · rw [hbound]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hC (sub_le_self _ (Real.exp_pos _).le)) hδ0.le
  have hHt : ‖(Real.exp (A * |t|) : ℂ) * freeDensity k (f 0) t‖ ≤ C :=
    (hH t ht).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ0.le) ht)))
  rw [h.densityMode_lorentzian hv hk, lorentzianDensity, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg ht, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (norm_sub_le _ _).trans ?_
  rw [abs_of_nonneg ht] at hHt
  rw [norm_mul (ωp : ℂ), norm_real ωp, Real.norm_eq_abs]
  refine (add_le_add hHt (mul_le_mul_of_nonneg_left hI (abs_nonneg ωp))).trans_eq ?_
  ring

/-- `∫₀ᵗ sin(ω (t - s)) e^{-δs} ds`. -/
private theorem integral_sin_mul_exp {ω δ t : ℝ} (h : ω ^ 2 + δ ^ 2 ≠ 0) :
    ∫ s in (0)..t, Real.sin (ω * (t - s)) * Real.exp (-δ * s)
      = (ω * Real.exp (-δ * t) - ω * Real.cos (ω * t) + δ * Real.sin (ω * t))
        / (ω ^ 2 + δ ^ 2) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-δ * s)
        * (ω * Real.cos (ω * (t - s)) - δ * Real.sin (ω * (t - s))) / (ω ^ 2 + δ ^ 2))
      (Real.sin (ω * (t - s)) * Real.exp (-δ * s)) s := fun s => by
    have h1 : HasDerivAt (fun s => ω * (t - s)) (ω * -1) s :=
      ((hasDerivAt_id' s).const_sub t).const_mul ω
    refine ((((hasDerivAt_id' s).const_mul (-δ)).exp.mul
      ((h1.cos.const_mul ω).sub (h1.sin.const_mul δ))).div_const _).congr_deriv ?_
    rw [div_eq_iff h]
    simp only [Pi.sub_apply]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, Real.exp_zero, one_mul,
    mul_one]
  ring

/-- **An exactly solvable initial value**: the initial distribution of the disturbance with a
Lorentzian of half width `a/|k|` gives `S(t) = e^{-a|t|}`, and the density is, for `t ≥ 0`,
`(ω_p/√(ω_p² + δ²)) e^{-At} cos(ω_p t + arctan(δ/ω_p)) + (δ²/(ω_p² + δ²)) e^{-at}` with
`A = |k|v₀` and `δ = a - A`. -/
theorem SolvesLinearVlasov.densityMode_lorentzian_initial
    (h : SolvesLinearVlasov ωp k (lorentzianDeriv v₀) f) (hv : 0 < v₀) (hk : k ≠ 0)
    (hp : 0 < ωp) (ha : 0 < a) (h0 : f 0 = fun v => (lorentzian (a / |k|) v : ℂ)) {t : ℝ}
    (ht : 0 ≤ t) :
    let δ := a - |k| * v₀
    densityMode f t = ((ωp / √(ωp ^ 2 + δ ^ 2) * Real.exp (-(|k| * v₀) * t)
          * Real.cos (ωp * t + Real.arctan (δ / ωp))
        + δ ^ 2 / (ωp ^ 2 + δ ^ 2) * Real.exp (-a * t) : ℝ) : ℂ) := by
  intro δ
  set A := |k| * v₀ with hA
  have hk0 : 0 < |k| := abs_pos.2 hk
  have hS : ∀ s, freeDensity k (f 0) s = (Real.exp (-a * |s|) : ℂ) := by
    intro s
    have h1 := integral_exp_mul_lorentzian (div_pos ha hk0) (k * s)
    have h2 : -(a / |k|) * |k * s| = -a * |s| := by
      rw [abs_mul]
      field_simp
    rw [h2] at h1
    rw [freeDensity, h0, ← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    congr 2
    push_cast
    ring
  have hH : ∀ s, 0 ≤ s → (Real.exp (A * |s|) : ℂ) * freeDensity k (f 0) s
      = (Real.exp (-δ * s) : ℂ) := by
    intro s hs
    rw [hS, ← ofReal_mul, ← Real.exp_add, abs_of_nonneg hs]
    congr 2
    simp only [δ]
    ring
  have hI : ∫ s in (0)..t, (Real.sin (ωp * (t - s)) : ℂ)
        * (Real.exp (A * |s|) * freeDensity k (f 0) s)
      = ((∫ s in (0)..t, Real.sin (ωp * (t - s)) * Real.exp (-δ * s) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hH s hs.1, ofReal_mul]
  have hD : 0 < ωp ^ 2 + δ ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg δ)
  rw [h.densityMode_lorentzian hv hk, lorentzianDensity, hH t (by exact ht), hI,
    integral_sin_mul_exp hD.ne', abs_of_nonneg ht, ← ofReal_mul, ← ofReal_sub, ← ofReal_mul,
    ofReal_inj]
  -- the amplitude and the phase of the oscillation
  have hsq : √(1 + (δ / ωp) ^ 2) = √(ωp ^ 2 + δ ^ 2) / ωp := by
    rw [show 1 + (δ / ωp) ^ 2 = (ωp ^ 2 + δ ^ 2) / ωp ^ 2 by field_simp,
      Real.sqrt_div hD.le, Real.sqrt_sq hp.le]
  have hr : √(ωp ^ 2 + δ ^ 2) ^ 2 = ωp ^ 2 + δ ^ 2 := Real.sq_sqrt hD.le
  have hr0 : √(ωp ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hcos : ωp / √(ωp ^ 2 + δ ^ 2) * Real.cos (ωp * t + Real.arctan (δ / ωp))
      = (ωp ^ 2 * Real.cos (ωp * t) - ωp * δ * Real.sin (ωp * t)) / (ωp ^ 2 + δ ^ 2) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hsq]
    have hp0 := hp.ne'
    have hr2 : √(ωp ^ 2 + δ ^ 2) * √(ωp ^ 2 + δ ^ 2) = ωp ^ 2 + δ ^ 2 := by rw [← sq, hr]
    field_simp
    rw [hr]
  have he : Real.exp (-A * t) * Real.exp (-δ * t) = Real.exp (-a * t) := by
    rw [← Real.exp_add]
    congr 1
    simp only [δ]
    ring
  rw [mul_right_comm (ωp / _), hcos, ← he]
  have hD0 := hD.ne'
  simp only [← hA]
  field_simp
  ring

end PhysicsMath.PlasmaPhysics
