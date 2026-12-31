module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Mathematics.LinearOscillator
public import PhysicsMath.Mathematics.MixedDerivative

/-!
# The tone of a bubble (Minnaert)

A bubble of gas in a liquid, whose pressure follows the adiabatic law
`p_b = p_∞ (R₀/R)^{3γ}`, obeys `ρ (R R'' + (3/2) R'²) = p_b - p_∞`. Its small pulsations
`y = ∂_ε R` obey `y'' + ω² y = 0` with `ω² = 3γp_∞/(ρR₀²)`: the tone is inversely proportional to
the radius. For air in water at `101325 Pa`, `ν R₀` is between `3.2` and `3.4 m/s`, so a bubble with a
radius of one millimetre sounds at about `3 kHz`.

## Physical assumptions
- The equation of Rayleigh and Plesset (`Rayleigh.lean`).
- The adiabatic equation of state of the gas in the bubble, with a uniform pressure (an input and
  an approximation: no conduction of heat, a bubble that is small compared with the wavelength).
- No surface tension, no viscosity, no vapour.

## Inputs
A family of solutions, jointly `C³` in the parameter and the time.

## Main definitions
- `IsBubbleFamily p∞ ρ R₀ γ U R`, `minnaertFrequency`

## Main results
- `IsBubbleFamily.linearized`, `IsBubbleFamily.pulsation`
- `minnaert_air_water`

## Not covered
Whether the family exists for given initial values (the example is the bubble at rest), damping
by the radiation of sound.

## References
- M. Minnaert, *On musical air-bubbles and the sounds of running water*, Philos. Mag. **16**, 235
  (1933), doi 10.1080/14786443309462277
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- A **family of pulsations of a gas bubble** around the radius `R₀` at rest: `R ε t` is the radius
at the time `t`, and `ε = 0` is the bubble at rest. -/
structure IsBubbleFamily (pinf ρ R₀ γ : ℝ) (U : Set ℝ) (R : ℝ → ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : ℝ) ∈ U
  contDiffOn : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => R q.1 q.2) (U ×ˢ univ)
  radius_pos : ∀ ε ∈ U, ∀ t, 0 < R ε t
  /-- The equation of Rayleigh and Plesset with the adiabatic pressure of the gas. -/
  rayleigh : ∀ ε ∈ U, ∀ t,
    ρ * (R ε t * deriv (deriv (R ε)) t + 3 / 2 * deriv (R ε) t ^ 2)
      = pinf * (R₀ / R ε t) ^ (3 * γ) - pinf
  at_rest : ∀ t, R 0 t = R₀

/-- The bubble at rest: an example of a family. -/
theorem isBubbleFamily_rest (pinf ρ γ : ℝ) {R₀ : ℝ} (hR : 0 < R₀) :
    IsBubbleFamily pinf ρ R₀ γ univ fun _ _ => R₀ where
  isOpen := isOpen_univ
  zero_mem := mem_univ _
  contDiffOn := contDiffOn_const
  radius_pos := fun _ _ _ => hR
  rayleigh := fun _ _ t => by
    simp [div_self hR.ne']
  at_rest := fun _ => rfl

/-- The frequency `ν = √(3γp_∞/ρ)/(2πR₀)` of Minnaert. -/
noncomputable def minnaertFrequency (pinf ρ γ R₀ : ℝ) : ℝ :=
  √(3 * γ * pinf / ρ) / (2 * π * R₀)

namespace IsBubbleFamily

variable {pinf ρ R₀ γ : ℝ} {U : Set ℝ} {R : ℝ → ℝ → ℝ}

/-- The pulsation of first order `y = ∂_ε R`, and the equation `ρR₀ y'' = -3γp_∞ y/R₀`. -/
theorem linearized (h : IsBubbleFamily pinf ρ R₀ γ U R) (hR : 0 < R₀) :
    let y := fun t => deriv (fun ε => R ε t) 0
    ContDiff ℝ 2 y ∧ ∀ t, ρ * R₀ * deriv (deriv y) t = -(3 * γ * pinf / R₀) * y t := by
  intro y
  have hW : IsOpen (U ×ˢ (univ : Set ℝ)) := h.isOpen.prod isOpen_univ
  have h0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ U ×ˢ (univ : Set ℝ) := fun t => ⟨h.zero_mem, trivial⟩
  refine ⟨contDiff_deriv_param (n := 2) h.isOpen h.contDiffOn h.zero_mem, fun t => ?_⟩
  -- the velocity of the surface as a family
  set F : ℝ → ℝ → ℝ := fun ε s => deriv (R ε) s with hF
  have hF2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => F q.1 q.2) (U ×ˢ univ) := by
    simpa only [fderiv_apply_one_eq_deriv, hF, Nat.cast_ofNat] using
      contDiffOn_fderiv_point (n := 2) hW h.contDiffOn (1 : ℝ)
  have hR2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => R q.1 q.2) (U ×ˢ univ) :=
    h.contDiffOn.of_le (by norm_num)
  -- the derivatives in the parameter and in the time commute
  have hcomm : ∀ {G : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => G q.1 q.2) (U ×ˢ univ) →
      ∀ s, HasDerivAt (fun ε => deriv (G ε) s) (deriv (fun s => deriv (fun ε => G ε s) 0) s) 0 :=
    fun hG s => by
      simpa only [fderiv_apply_one_eq_deriv] using hasDerivAt_fderiv_param hW hG (h0 s) (1 : ℝ)
  have hy1 : ∀ s, deriv (fun ε => F ε s) 0 = deriv y s := fun s => (hcomm hR2 s).deriv
  have hacc : HasDerivAt (fun ε => deriv (F ε) t) (deriv (deriv y) t) 0 := by
    have := hcomm hF2 t
    simpa only [hy1] using this
  -- differentiate the equation at `ε = 0`
  have hdiff : ∀ {G : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => G q.1 q.2) (U ×ˢ univ) →
      DifferentiableAt ℝ (fun ε => G ε t) 0 := fun hG =>
    ((hG.contDiffAt (hW.mem_nhds (h0 t))).differentiableAt two_ne_zero).comp (0 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hRd : HasDerivAt (fun ε => R ε t) (y t) 0 := (hdiff hR2).hasDerivAt
  have hFd := (hdiff hF2).hasDerivAt
  have hL := ((hRd.mul hacc).add ((hFd.fun_pow 2).const_mul (3 / 2))).const_mul ρ
  have hq : HasDerivAt (fun ε => R₀ / R ε t) (-(y t) / R₀) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) R₀).div hRd (by rw [h.at_rest]; exact hR.ne')).congr_deriv ?_
    rw [h.at_rest]
    field_simp
    ring
  have hRHS := ((hq.rpow_const (p := 3 * γ)
    (Or.inl (by rw [h.at_rest, div_self hR.ne']; exact one_ne_zero))).const_mul pinf).sub_const pinf
  have heq := hL.unique (hRHS.congr_of_eventuallyEq
    ((h.isOpen.eventually_mem h.zero_mem).mono fun ε hε => h.rayleigh ε hε t))
  -- the bubble at rest has no velocity and no acceleration
  have hrest : R 0 = fun _ => R₀ := funext h.at_rest
  simp only [F, hrest, deriv_const, div_self hR.ne', one_rpow] at heq
  linear_combination heq

/-- **The pulsation of a bubble** is a harmonic oscillation with `ω = 2πν`, the frequency of
Minnaert. -/
theorem pulsation (h : IsBubbleFamily pinf ρ R₀ γ U R) (hρ : 0 < ρ) (hR : 0 < R₀) (hp : 0 < pinf)
    (hγ : 0 < γ) (t : ℝ) :
    let y := fun t => deriv (fun ε => R ε t) 0
    let w := 2 * π * minnaertFrequency pinf ρ γ R₀
    y t = y 0 * cos (w * t) + deriv y 0 / w * sin (w * t) := by
  intro y w
  obtain ⟨hy, heq⟩ := h.linearized hR
  have hw : w = √(3 * γ * pinf / (ρ * R₀ ^ 2)) := by
    simp only [w, minnaertFrequency]
    rw [show 3 * γ * pinf / (ρ * R₀ ^ 2) = 3 * γ * pinf / ρ / R₀ ^ 2 by ring,
      sqrt_div' _ (sq_nonneg _), sqrt_sq hR.le]
    have := pi_ne_zero
    field_simp
  have hμ : 0 < 3 * γ * pinf / (ρ * R₀ ^ 2) := by positivity
  have hy1 : ∀ s, HasDerivAt y (deriv y s) s := fun s =>
    (hy.differentiable two_ne_zero s).hasDerivAt
  have hy2 : ∀ s, HasDerivAt (deriv y) (-(3 * γ * pinf / (ρ * R₀ ^ 2)) * y s) s := fun s => by
    have hd : HasDerivAt (deriv y) (deriv (deriv y) s) s :=
      ((hy.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
    refine hd.congr_deriv (mul_left_cancel₀ (mul_pos hρ hR).ne' ?_)
    rw [heq s]
    simp only [y]
    have := hρ.ne'
    have := hR.ne'
    field_simp
  have key := eq_cosMode_add_sinMode hy1 hy2 t
  rw [cosMode_of_pos hμ, sinMode_of_pos hμ, ← hw] at key
  rw [key]
  ring

end IsBubbleFamily

/-- **The number for air in water** (`γ = 7/5`, `p_∞ = 101325 Pa`, `ρ = 998 kg/m³`):
`3.2 < ν R₀ < 3.4` in metres per second. -/
theorem minnaert_air_water {R₀ : ℝ} (hR : R₀ ≠ 0) :
    3.2 < minnaertFrequency 101325 998 (7 / 5) R₀ * R₀ ∧
      minnaertFrequency 101325 998 (7 / 5) R₀ * R₀ < 3.4 := by
  have e : minnaertFrequency 101325 998 (7 / 5) R₀ * R₀
      = √(3 * (7 / 5) * 101325 / 998) / (2 * π) := by
    rw [minnaertFrequency]
    have := pi_ne_zero
    field_simp
  have h1 : (20.6 : ℝ) < √(3 * (7 / 5) * 101325 / 998) := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h2 : √(3 * (7 / 5) * 101325 / 998) < 20.7 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have h3 := pi_gt_d2
  have h4 := pi_lt_d2
  rw [e, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

end PhysicsMath.FluidDynamics.Sound
