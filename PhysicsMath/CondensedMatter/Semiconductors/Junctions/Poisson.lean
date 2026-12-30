module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.BoundedConvex

/-!
# Poisson's equation of a junction: at most one solution

With Boltzmann's densities `n = n_i e^u`, `p = n_i e^{-u}` in the potential `u = eφ/T`, and the
doping profile `N_d - N_a = 2 n_i s(x)`, Poisson's equation `-ϵ φ'' = e (p - n + N_d - N_a)` reads

`u'' = a (sinh u - s(x))`, `a = 2 n_i e²/(ϵ T)`.

The difference `w` of two solutions satisfies `w w'' ≥ a w²`, so a junction has **at most one
bounded potential**, for every doping profile.

The doping profile may jump, so the equation is required in the integrated form
`u'(y) - u'(x) = ∫ₓʸ a (sinh u - s)`; where `s` is continuous it is the differential equation.

## Physical assumptions
- Poisson's equation (electrostatics, Heaviside–Lorentz units with the dielectric constant `ϵ`).
- Electrons and holes in equilibrium with Boltzmann's densities in the mean potential, and all
  dopants ionized: inputs that describe the model.

## Main definitions
- `IsPoissonSolution a s u`

## Main results
- `IsPoissonSolution.hasDerivAt_deriv`
- `IsPoissonSolution.eq_of_bounded`: **uniqueness of the bounded solution**

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- `u` solves `u'' = a (sinh u - s)`: it is differentiable, and `u'` is the integral of the
right side. -/
structure IsPoissonSolution (a : ℝ) (s u : ℝ → ℝ) : Prop where
  /-- The potential has a field everywhere. -/
  differentiable : Differentiable ℝ u
  /-- The doping profile is locally integrable. -/
  integrable : ∀ x y, IntervalIntegrable s volume x y
  /-- Gauss's law over every interval. -/
  deriv_sub : ∀ x y, deriv u y - deriv u x = ∫ t in x..y, a * (sinh (u t) - s t)

variable {a : ℝ} {s u v : ℝ → ℝ}

theorem IsPoissonSolution.intervalIntegrable_right (h : IsPoissonSolution a s u) (x y : ℝ) :
    IntervalIntegrable (fun t => a * (sinh (u t) - s t)) volume x y :=
  (((continuous_sinh.comp h.differentiable.continuous).intervalIntegrable x y).sub
    (h.integrable x y)).const_mul a

/-- Where the doping profile is continuous, the solution satisfies the differential equation. -/
theorem IsPoissonSolution.hasDerivAt_deriv (h : IsPoissonSolution a s u) {x : ℝ}
    (hs : ContinuousAt s x) : HasDerivAt (deriv u) (a * (sinh (u x) - s x)) x := by
  have cont : ContinuousAt (fun t => a * (sinh (u t) - s t)) x :=
    continuousAt_const.mul
      (((continuous_sinh.comp h.differentiable.continuous).continuousAt).sub hs)
  have meas : StronglyMeasurableAtFilter (fun t => a * (sinh (u t) - s t)) (𝓝 x) :=
    ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (h.intervalIntegrable_right (x - 1) (x + 1)).1.aestronglyMeasurable⟩
  have main := (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable_right x x) meas cont).const_add (deriv u x)
  refine main.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [← h.deriv_sub x y, add_sub_cancel]

/-- **A junction has at most one bounded potential.** -/
theorem IsPoissonSolution.eq_of_bounded (ha : 0 < a) (hu : IsPoissonSolution a s u)
    (hv : IsPoissonSolution a s v) {M M' : ℝ} (hM : ∀ x, |u x| ≤ M) (hM' : ∀ x, |v x| ≤ M') :
    u = v := by
  have d : ∀ x, HasDerivAt (fun y => deriv u y - deriv v y) (a * (sinh (u x) - sinh (v x))) x := by
    intro x
    have cont : Continuous fun t => a * (sinh (u t) - sinh (v t)) :=
      continuous_const.mul ((continuous_sinh.comp hu.differentiable.continuous).sub
        (continuous_sinh.comp hv.differentiable.continuous))
    refine ((cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add
      (deriv u 0 - deriv v 0)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have e : ∫ t in (0 : ℝ)..y, a * (sinh (u t) - sinh (v t))
        = (deriv u y - deriv u 0) - (deriv v y - deriv v 0) := by
      rw [hu.deriv_sub, hv.deriv_sub, ← intervalIntegral.integral_sub
        (hu.intervalIntegrable_right 0 y) (hv.intervalIntegrable_right 0 y)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    dsimp only
    rw [e]
    ring
  have monotone : ∀ x y : ℝ, (x - y) ^ 2 ≤ (x - y) * (sinh x - sinh y) := by
    intro x y
    have m := sinh_sub_id_strictMono.monotone
    rcases le_total y x with h | h
    · have := m h
      dsimp only at this
      nlinarith [mul_le_mul_of_nonneg_left (show x - y ≤ sinh x - sinh y by linarith)
        (sub_nonneg.2 h)]
    · have := m h
      dsimp only at this
      nlinarith [mul_le_mul_of_nonneg_left (show y - x ≤ sinh y - sinh x by linarith)
        (sub_nonneg.2 h)]
  funext x
  refine sub_eq_zero.1 (eq_zero_of_bounded_of_mul_sq_le (w := fun x => u x - v x)
    (w' := fun x => deriv u x - deriv v x)
    (g := fun x => a * (sinh (u x) - sinh (v x))) (M := M + M') ha
    (fun x => (hu.differentiable x).hasDerivAt.sub (hv.differentiable x).hasDerivAt) d
    (fun x => ?_) (fun x => (abs_sub _ _).trans (add_le_add (hM x) (hM' x))) x)
  calc a * (u x - v x) ^ 2 ≤ a * ((u x - v x) * (sinh (u x) - sinh (v x))) :=
        mul_le_mul_of_nonneg_left (monotone _ _) ha.le
    _ = _ := by ring

end PhysicsMath.CondensedMatter.Semiconductors
