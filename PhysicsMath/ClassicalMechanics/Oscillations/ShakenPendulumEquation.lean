module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction

/-!
# The equation of the shaken pendulum

A mass `m` on a rigid rod of length `l`, whose support moves vertically as `h t`, is at
`(l sin θ, h t + l cos θ)`, with the angle `θ` measured from the upper position. Its Lagrangian is
the kinetic minus the potential energy, and the Euler–Lagrange equation, hence stationary action,
is

`l θ'' = (g + h'') sin θ`.

## Physical assumptions
The principle of stationary action (`Lagrangian/Postulates.lean`) with the Lagrangian of a point
mass in a uniform gravitational field, kinetic minus potential energy.

## Inputs
* The system: a point mass on a rigid massless rod with a support whose motion `h` is given. `h` is
  `C³` here, because a Lagrangian of the library is `C²` in the time and `h'` occurs in it.
* The linear equation `l θ'' = (g + h'') θ` used in `ShakenPendulum.lean` is the approximation
  `sin θ = θ + O(θ³)` near the upper position. It is not derived here.
* There the acceleration of the support is piecewise constant, `h'' = ±a`, so that
  `(g + h'')/l = ω₀² ± d²` with `ω₀² = g/l` and `d² = a/l`. Such a motion is not `C³`; the switching
  is an idealization that the derivation here does not cover.

## Main definitions
- `shakenPendulumLagrangian m l g h`

## Main results
- `shakenPendulumLagrangian_eq_kinetic_sub_potential`
- `solvesEulerLagrangeOn_shakenPendulum_iff`, `isStationaryOn_shakenPendulum_iff`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

open Real Set
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Oscillations

open PhysicsMath.ClassicalMechanics PhysicsMath.ClassicalMechanics.Lagrangian

variable {m l g : ℝ} {h θ : ℝ → ℝ}

/-- **The Lagrangian of the pendulum on a moving support**:
`m/2 ((l cos θ θ')² + (h' - l sin θ θ')²) - m g (h + l cos θ)`. -/
noncomputable def shakenPendulumLagrangian (m l g : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ 3 h) :
    Lagrangian ℝ :=
  Lagrangian.ofContDiff
    (fun t q w => m / 2 * ((l * cos q * w) ^ 2 + (deriv h t - l * sin q * w) ^ 2)
      - m * g * (h t + l * cos q))
    (by
      have h2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
      have h3 : ContDiff ℝ 2 (deriv h) := ContDiff.deriv' (n := 2) hh
      fun_prop)

/-- The Lagrangian is the kinetic minus the potential energy of the mass at
`(l sin θ, h + l cos θ)`. -/
theorem shakenPendulumLagrangian_eq_kinetic_sub_potential (hh : ContDiff ℝ 3 h)
    (hθ : Differentiable ℝ θ) (t : ℝ) :
    (shakenPendulumLagrangian m l g h hh).toFun t (θ t) (deriv θ t)
      = m / 2 * (deriv (fun s => l * sin (θ s)) t ^ 2
          + deriv (fun s => h s + l * cos (θ s)) t ^ 2)
        - m * g * (h t + l * cos (θ t)) := by
  have hx : HasDerivAt (fun s => l * sin (θ s)) (l * (cos (θ t) * deriv θ t)) t :=
    ((hθ t).hasDerivAt.sin).const_mul l
  have hy : HasDerivAt (fun s => h s + l * cos (θ s))
      (deriv h t + l * (-sin (θ t) * deriv θ t)) t :=
    ((hh.differentiable (by norm_num)) t).hasDerivAt.add ((hθ t).hasDerivAt.cos.const_mul l)
  rw [hx.deriv, hy.deriv]
  change m / 2 * ((l * cos (θ t) * deriv θ t) ^ 2 + (deriv h t - l * sin (θ t) * deriv θ t) ^ 2)
      - m * g * (h t + l * cos (θ t)) = _
  ring

/-- The momentum `∂L/∂θ' = m l² θ' - m l h' sin θ`. -/
private theorem momentum_eq (hh : ContDiff ℝ 3 h) (t q w : ℝ) :
    (shakenPendulumLagrangian m l g h hh).momentum t q w
      = (m * l ^ 2 * w - m * l * deriv h t * sin q) • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt
      (fun w => m / 2 * ((l * cos q * w) ^ 2 + (deriv h t - l * sin q * w) ^ 2)
        - m * g * (h t + l * cos q))
      (m * l ^ 2 * w - m * l * deriv h t * sin q) w := by
    have h1 := ((hasDerivAt_id w).const_mul (l * cos q)).pow 2
    have h2 := (((hasDerivAt_id w).const_mul (l * sin q)).const_sub (deriv h t)).pow 2
    refine (((h1.add h2).const_mul (m / 2)).sub_const _).congr_deriv ?_
    simp only [id_eq]
    push_cast
    linear_combination (m * l ^ 2 * w) * sin_sq_add_cos_sq q
  refine hd.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext_ring ?_)
  simp

/-- The force `∂L/∂θ = -m l h' cos θ θ' + m g l sin θ`. -/
private theorem force_eq (hh : ContDiff ℝ 3 h) (t q w : ℝ) :
    (shakenPendulumLagrangian m l g h hh).force t q w
      = (m * g * l * sin q - m * l * deriv h t * cos q * w) • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt
      (fun q => m / 2 * ((l * cos q * w) ^ 2 + (deriv h t - l * sin q * w) ^ 2)
        - m * g * (h t + l * cos q))
      (m * g * l * sin q - m * l * deriv h t * cos q * w) q := by
    have h1 := (((hasDerivAt_cos q).const_mul l).mul_const w).pow 2
    have h2 := ((((hasDerivAt_sin q).const_mul l).mul_const w).const_sub (deriv h t)).pow 2
    have h3 := (((hasDerivAt_cos q).const_mul l).const_add (h t)).const_mul (m * g)
    refine (((h1.add h2).const_mul (m / 2)).sub h3).congr_deriv ?_
    push_cast
    ring
  refine hd.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext_ring ?_)
  simp

/-- **The Euler–Lagrange equation of the shaken pendulum** is `l θ'' = (g + h'') sin θ`. -/
theorem solvesEulerLagrangeOn_shakenPendulum_iff (hm : m ≠ 0) (hl : l ≠ 0) (hh : ContDiff ℝ 3 h)
    {s : Set ℝ} (hs : IsOpen s) (hθ : ContDiffOn ℝ 2 θ s) :
    SolvesEulerLagrangeOn (shakenPendulumLagrangian m l g h hh) s θ
      ↔ ∀ t ∈ s, l * deriv (deriv θ) t = (g + deriv (deriv h) t) * sin (θ t) := by
  -- the derivative of the momentum along the path
  have hp : ∀ t ∈ s, HasDerivAt
      (fun r => (shakenPendulumLagrangian m l g h hh).momentum r (θ r) (deriv θ r))
      ((m * l ^ 2 * deriv (deriv θ) t - (m * l * deriv (deriv h) t * sin (θ t)
        + m * l * deriv h t * (cos (θ t) * deriv θ t))) • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t ht
    have h1 : HasDerivAt θ (deriv θ t) t :=
      ((hθ.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt
    have h2 : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
      (((hθ.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
        (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have h3 : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
      ((ContDiff.deriv' (n := 2) hh).differentiable two_ne_zero t).hasDerivAt
    simp only [momentum_eq]
    exact ((h2.const_mul (m * l ^ 2)).sub
      ((h3.const_mul (m * l)).mul h1.sin)).smul_const (ContinuousLinearMap.id ℝ ℝ)
  have key : ∀ t ∈ s, (HasDerivAt
      (fun r => (shakenPendulumLagrangian m l g h hh).momentum r (θ r) (deriv θ r))
      ((shakenPendulumLagrangian m l g h hh).force t (θ t) (deriv θ t)) t
        ↔ l * deriv (deriv θ) t = (g + deriv (deriv h) t) * sin (θ t)) := by
    intro t ht
    have hml : m * l ≠ 0 := mul_ne_zero hm hl
    rw [force_eq]
    constructor
    · intro H
      have e := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (H.unique (hp t ht))
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at e
      exact mul_left_cancel₀ hml (by linear_combination -e)
    · intro e
      refine (hp t ht).congr_deriv (congrArg (· • ContinuousLinearMap.id ℝ ℝ) ?_)
      linear_combination m * l * e
  exact ⟨fun H t ht => (key t ht).1 (H.equation t ht),
    fun H => ⟨hs, hθ, fun _ _ => mem_univ _, fun t ht => (key t ht).2 (H t ht)⟩⟩

/-- **Stationary action for the shaken pendulum** is `l θ'' = (g + h'') sin θ`. -/
theorem isStationaryOn_shakenPendulum_iff (hm : m ≠ 0) (hl : l ≠ 0) (hh : ContDiff ℝ 3 h)
    {s : Set ℝ} (hs : IsOpen s) (hθ : ContDiffOn ℝ 2 θ s) :
    IsStationaryOn (shakenPendulumLagrangian m l g h hh) s θ
      ↔ ∀ t ∈ s, l * deriv (deriv θ) t = (g + deriv (deriv h) t) * sin (θ t) := by
  rw [isStationaryOn_iff_solvesEulerLagrangeOn,
    solvesEulerLagrangeOn_shakenPendulum_iff hm hl hh hs hθ]

end PhysicsMath.ClassicalMechanics.Oscillations
