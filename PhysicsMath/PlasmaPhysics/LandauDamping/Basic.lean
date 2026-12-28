module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Mathematics.ScalarLinearODE
public import PhysicsMath.PlasmaPhysics.ColdPlasma.Basic

/-!
# The linearized Vlasov equation of a plasma, and phase mixing

Electrons with the velocity distribution `n₀ f₀(v)` in one dimension, in a fixed neutralizing
background, and a small disturbance `n₀ F(t, x, v)`. The linearized Vlasov and Poisson equations are
`∂_t F + v ∂_x F - (e/m) E ∂_v f₀ = 0` and `∂_x E = -e n₀ ∫ F dv`. For one Fourier mode
`F = f(t, v) e^{ikx}` with `k ≠ 0` and the amplitude `N(t) = ∫ f(t, v) dv` of the density this is
`∂_t f + ikv f = i (ω_p²/k) N f₀'`, with `ω_p² = n₀e²/m`.

Without the field the velocities only move apart: the density of a mode tends to zero, although
`|f|` does not change (phase mixing).

## Physical assumptions
The equations describe a system (`SolvesVlasovPoisson`); they are not postulates of this file.
- The Vlasov equation: the electrons move in the mean field, and collisions are neglected. For
  smooth pair forces it is derived from Newton's laws in `StatisticalMechanics/MeanField/`; the
  Coulomb force is not covered there.
- Gauss's law in one dimension, Heaviside–Lorentz units; no magnetic field; the ions do not move.
- **Linearization** about a uniform neutral state; it is not derived here.

The fields are complex; since the equations are linear with real coefficients, their real parts are
solutions too.

## Main definitions
- `SolvesVlasovPoisson e m n₀ f₀' F E`: the linearized Vlasov and Poisson equations
- `densityMode f t`: `N(t) = ∫ f(t, v) dv`
- `SolvesLinearVlasov ωp k f₀' f`: the equation of one Fourier mode

## Main results
- `solvesVlasovPoisson_mode_iff`: **the equations of a Fourier mode**
- `freeStreaming_iff`: without the field `f(t, v) = e^{-ikvt} g(v)`
- `tendsto_densityMode_freeStreaming`: **phase mixing**: `N(t) → 0` as `t → ±∞`

## Not covered
- Nonlinear Landau damping (C. Mouhot, C. Villani, *On Landau damping*, Acta Math. **207**, 29
  (2011)).
- Collisions, the motion of the ions, a magnetic field, several dimensions.

## References
- L. D. Landau, *On the vibrations of the electronic plasma*, J. Phys. USSR **10**, 25 (1946)
-/

@[expose] public section

open MeasureTheory Filter Complex
open scoped Topology Real FourierTransform

namespace PhysicsMath.PlasmaPhysics

/-- The amplitude `N(t) = ∫ f(t, v) dv` of the density of a Fourier mode. -/
noncomputable def densityMode (f : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ v, f t v

/-- The **linearized Vlasov and Poisson equations** for the disturbance `F(t, x, v)` of the
distribution and the electric field `E(t, x)`, about the velocity distribution with the derivative
`f₀'`. -/
structure SolvesVlasovPoisson (e m n₀ : ℝ) (f₀' : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℂ)
    (E : ℝ → ℝ → ℂ) : Prop where
  integrable : ∀ t x, Integrable (F t x)
  continuous_density : ∀ x, Continuous fun t => ∫ v, F t x v
  differentiable_space : ∀ t v, Differentiable ℝ fun x => F t x v
  /-- `∂_t F = -v ∂_x F + (e/m) E f₀'`. -/
  vlasov : ∀ t x v, HasDerivAt (fun s => F s x v)
    (-(v * deriv (fun y => F t y v) x) + e / m * E t x * f₀' v) t
  /-- `∂_x E = -e n₀ ∫ F dv`. -/
  gauss : ∀ t x, HasDerivAt (E t) (-(e * n₀ * ∫ v, F t x v)) x

/-- The **linearized Vlasov equation of a Fourier mode** `e^{ikx}`,
`∂_t f + ikv f = i (ω_p²/k) N f₀'`, where `N(t) = ∫ f(t, v) dv` is continuous. -/
structure SolvesLinearVlasov (ωp k : ℝ) (f₀' : ℝ → ℝ) (f : ℝ → ℝ → ℂ) : Prop where
  integrable : ∀ t, Integrable (f t)
  continuous_density : Continuous (densityMode f)
  /-- The equation of the mode at every velocity. -/
  eq : ∀ t v, HasDerivAt (fun s => f s v)
    (-(I * k * v) * f t v + I * (ωp ^ 2 / k) * densityMode f t * f₀' v) t

variable {e m n₀ k ωp : ℝ} {f₀' : ℝ → ℝ} {f : ℝ → ℝ → ℂ}

private theorem hasDerivAt_exp_space (k x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (I * k * y)) (I * k * cexp (I * k * x)) x := by
  have h : HasDerivAt (fun y : ℝ => I * k * y) (I * k) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.const_mul (I * (k : ℂ))
  simpa [mul_comm] using h.cexp

/-- **The equations of a Fourier mode**: `F = f(t, v) e^{ikx}` and `E = E₁(t) e^{ikx}` with `k ≠ 0`
solve the linearized Vlasov and Poisson equations iff `f` solves the equation of the mode with
`ω_p² = n₀e²/m`, and `E₁ = i e n₀ N/k`. -/
theorem solvesVlasovPoisson_mode_iff (hm : 0 < m) (hn : 0 ≤ n₀) (hk : k ≠ 0) (E₁ : ℝ → ℂ) :
    SolvesVlasovPoisson e m n₀ f₀' (fun t x v => f t v * cexp (I * k * x))
        (fun t x => E₁ t * cexp (I * k * x)) ↔
      SolvesLinearVlasov (plasmaFrequency n₀ e m) k f₀' f ∧
        ∀ t, E₁ t = I * e * n₀ / k * densityMode f t := by
  have hex : ∀ x : ℝ, cexp (I * k * x) ≠ 0 := fun x => exp_ne_zero _
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hp : (plasmaFrequency n₀ e m : ℂ) ^ 2 = n₀ * e ^ 2 / m := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ))
      (plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le))
  have hint : ∀ t (x : ℝ), ∫ v, f t v * cexp (I * k * x) = densityMode f t * cexp (I * k * x) :=
    fun t x => integral_mul_const _ _
  -- the right side of the Vlasov equation, once the field is given by the density
  have hrhs : ∀ t x v, E₁ t = I * e * n₀ / k * densityMode f t →
      -(v * deriv (fun y : ℝ => f t v * cexp (I * k * y)) x)
          + e / m * (E₁ t * cexp (I * k * x)) * f₀' v
        = (-(I * k * v) * f t v
            + I * (plasmaFrequency n₀ e m ^ 2 / k) * densityMode f t * f₀' v)
          * cexp (I * k * x) := by
    intro t x v hE
    rw [((hasDerivAt_exp_space k x).const_mul (f t v)).deriv, hE, hp]
    field_simp
  -- Gauss's law fixes the field
  have hgauss : (∀ t (x : ℝ), HasDerivAt (fun y : ℝ => E₁ t * cexp (I * k * y))
        (-(e * n₀ * ∫ v, f t v * cexp (I * k * x))) x) ↔
      ∀ t, E₁ t = I * e * n₀ / k * densityMode f t := by
    constructor
    · intro h t
      have h1 := (h t 0).unique ((hasDerivAt_exp_space k 0).const_mul (E₁ t))
      rw [hint] at h1
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1
      field_simp
      linear_combination (I : ℂ) * h1 + (E₁ t * k) * I_sq
    · intro h t x
      refine ((hasDerivAt_exp_space k x).const_mul (E₁ t)).congr_deriv ?_
      rw [hint, h]
      field_simp
      rw [I_sq]
      ring
  constructor
  · intro h
    have hE := hgauss.1 h.gauss
    refine ⟨⟨fun t => ?_, ?_, fun t v => ?_⟩, hE⟩
    · simpa using h.integrable t 0
    · unfold densityMode
      simpa using h.continuous_density 0
    · have h1 := h.vlasov t 0 v
      rw [hrhs t 0 v (hE t)] at h1
      simpa using h1
  · rintro ⟨h, hE⟩
    refine ⟨fun t x => (h.integrable t).mul_const _, fun x => ?_, fun t v => ?_,
      fun t x v => ?_, hgauss.2 hE⟩
    · simp only [hint]
      exact h.continuous_density.mul_const _
    · exact fun x => ((hasDerivAt_exp_space k x).const_mul (f t v)).differentiableAt
    · rw [hrhs t x v (hE t)]
      exact (h.eq t v).mul_const _

/-- **Free streaming**: without a field, `∂_t f + ikv f = 0`, every solution is
`f(t, v) = e^{-ikvt} f(0, v)`. -/
theorem freeStreaming_iff :
    (∀ t v, HasDerivAt (fun s => f s v) (-(I * k * v) * f t v) t) ↔
      ∀ t v, f t v = cexp (-(I * k * v * t)) * f 0 v := by
  constructor
  · intro h t v
    rw [Mathematics.eq_cexp_mul_of_hasDerivAt (u := fun s => f s v) (fun s => h s v) t]
    ring_nf
  · intro h t v
    have h1 : HasDerivAt (fun s : ℝ => -(I * k * v * s)) (-(I * k * v)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * k * v)).fun_neg
    have he : (fun s => f s v) = fun s : ℝ => cexp (-(I * k * v * s)) * f 0 v :=
      funext fun s => h s v
    rw [he]
    refine (h1.cexp.mul_const (f 0 v)).congr_deriv ?_
    rw [h t v]
    ring

/-- Free streaming does not change `|f|`. -/
theorem norm_freeStreaming (k t v : ℝ) (z : ℂ) : ‖cexp (-(I * k * v * t)) * z‖ = ‖z‖ := by
  rw [norm_mul, show -(I * k * v * t) = ((-(k * v * t) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

/-- **Phase mixing**: the density `∫ e^{-ikvt} g(v) dv` of a free-streaming mode with `k ≠ 0` tends
to zero as `t → ±∞`, by the lemma of Riemann and Lebesgue, although `|f(t, v)| = |g(v)|`. The
statement is of interest for integrable `g`. -/
theorem tendsto_densityMode_freeStreaming (hk : k ≠ 0) (g : ℝ → ℂ) :
    Tendsto (densityMode fun t v => cexp (-(I * k * v * t)) * g v) (cocompact ℝ) (𝓝 0) := by
  have hc : k / (2 * π) ≠ 0 := div_ne_zero hk Real.two_pi_pos.ne'
  have h := (Real.tendsto_integral_exp_smul_cocompact g).comp
    (Homeomorph.mulLeft₀ (k / (2 * π)) hc).isClosedEmbedding.tendsto_cocompact
  refine h.congr fun t => integral_congr_ae (ae_of_all _ fun v => ?_)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Homeomorph.coe_mulLeft₀, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp

end PhysicsMath.PlasmaPhysics
