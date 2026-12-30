module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.MixedDerivative

/-!
# Run and tumble in one dimension: the equations and the telegraph equation

A particle on a line moves either to the right or to the left and changes its direction at random
times, at the rate `γ`: a bacterium that runs and tumbles. `R t x` and `L t x` are the densities of
the right and left movers. The right movers have the velocity `a x`, the left movers the velocity
`-b x`:

`∂ₜR = -∂ₓ(a R) - γ (R - L)`, `∂ₜL = ∂ₓ(b L) + γ (R - L)`.

With the self-propulsion speed `v`, an external force `f` and the mobility `1`, `a = v + f` and
`b = v - f`.

## Physical assumptions
The two equations are the description of the system (the rates and speeds are inputs). They are the
hypotheses `SolvesRunAndTumble` and `IsStationaryRunAndTumble`; no postulate is added.

## Main definitions
- `SolvesRunAndTumble`: the equations of motion of the densities
- `IsStationaryRunAndTumble`: densities that do not depend on the time, on a set of places

## Main results
- `SolvesRunAndTumble.telegraph`: without a force and for constant `v`, `γ`, the density
  `P = R + L` obeys `∂ₜ²P + 2γ ∂ₜP = v² ∂ₓ²P`
- `IsStationaryRunAndTumble.solves`: stationary densities solve the equations of motion

## Not covered
The existence of solutions for given initial densities.

## References
- S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*,
  Q. J. Mech. Appl. Math. **4**, 129 (1951)
-/

@[expose] public section

open Set Function

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

/-- **The equations of run and tumble**: the densities `R` of the particles with the velocity `a x`
and `L` of the particles with the velocity `-b x`, which turn into each other at the rate `γ x`. -/
structure SolvesRunAndTumble (γ a b : ℝ → ℝ) (R L : ℝ → ℝ → ℝ) : Prop where
  /-- The flux of the right movers is differentiable. -/
  differentiable_right : ∀ t, Differentiable ℝ fun x => a x * R t x
  /-- The flux of the left movers is differentiable. -/
  differentiable_left : ∀ t, Differentiable ℝ fun x => b x * L t x
  /-- `∂ₜR = -∂ₓ(a R) - γ (R - L)`. -/
  right : ∀ t x, HasDerivAt (fun s => R s x)
    (-deriv (fun y => a y * R t y) x - γ x * (R t x - L t x)) t
  /-- `∂ₜL = ∂ₓ(b L) + γ (R - L)`. -/
  left : ∀ t x, HasDerivAt (fun s => L s x)
    (deriv (fun y => b y * L t y) x + γ x * (R t x - L t x)) t

/-- **Stationary densities** of run and tumble on the set of places `s`. -/
structure IsStationaryRunAndTumble (γ a b R L : ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- `(a R)' = -γ (R - L)`. -/
  right : ∀ x ∈ s, HasDerivAt (fun y => a y * R y) (-(γ x * (R x - L x))) x
  /-- `(b L)' = -γ (R - L)`. -/
  left : ∀ x ∈ s, HasDerivAt (fun y => b y * L y) (-(γ x * (R x - L x))) x

/-- Stationary densities on the whole line are solutions of the equations of motion that do not
depend on the time. -/
theorem IsStationaryRunAndTumble.solves {γ a b R L : ℝ → ℝ}
    (h : IsStationaryRunAndTumble γ a b R L univ) :
    SolvesRunAndTumble γ a b (fun _ => R) (fun _ => L) where
  differentiable_right _ x := (h.right x (mem_univ x)).differentiableAt
  differentiable_left _ x := (h.left x (mem_univ x)).differentiableAt
  right t x := by
    refine (hasDerivAt_const t (R x)).congr_deriv ?_
    rw [(h.right x (mem_univ x)).deriv]
    ring
  left t x := by
    refine (hasDerivAt_const t (L x)).congr_deriv ?_
    rw [(h.left x (mem_univ x)).deriv]
    ring

/-- **The telegraph equation.** Without a force, with a constant speed `v` and a constant tumbling
rate `γ`, the density `P = R + L` obeys `∂ₜ²P + 2γ ∂ₜP = v² ∂ₓ²P`, for twice continuously
differentiable densities. -/
theorem SolvesRunAndTumble.telegraph {γ v : ℝ} {R L : ℝ → ℝ → ℝ}
    (h : SolvesRunAndTumble (fun _ => γ) (fun _ => v) (fun _ => v) R L)
    (hR : ContDiff ℝ 2 (uncurry R)) (hL : ContDiff ℝ 2 (uncurry L)) (t x : ℝ) :
    deriv (deriv fun s => R s x + L s x) t + 2 * γ * deriv (fun s => R s x + L s x) t
      = v ^ 2 * deriv (deriv fun y => R t y + L t y) x := by
  have hRx : ∀ s, ContDiff ℝ 2 (R s) := fun s => hR.comp (contDiff_prodMk_right s)
  have hLx : ∀ s, ContDiff ℝ 2 (L s) := fun s => hL.comp (contDiff_prodMk_right s)
  have dR : ∀ s y, HasDerivAt (R s) (deriv (R s) y) y := fun s y =>
    ((hRx s).differentiable two_ne_zero y).hasDerivAt
  have dL : ∀ s y, HasDerivAt (L s) (deriv (L s) y) y := fun s y =>
    ((hLx s).differentiable two_ne_zero y).hasDerivAt
  set P : ℝ → ℝ → ℝ := fun s y => R s y + L s y with hP
  set Q : ℝ → ℝ → ℝ := fun s y => R s y - L s y with hQ
  have dPx : ∀ s y, HasDerivAt (P s) (deriv (R s) y + deriv (L s) y) y :=
    fun s y => (dR s y).add (dL s y)
  have dQx : ∀ s y, HasDerivAt (Q s) (deriv (R s) y - deriv (L s) y) y :=
    fun s y => (dR s y).sub (dL s y)
  have hPt : ∀ s y, HasDerivAt (fun s => P s y) (-v * deriv (Q s) y) s := fun s y => by
    refine ((h.right s y).add (h.left s y)).congr_deriv ?_
    rw [((dR s y).const_mul v).deriv, ((dL s y).const_mul v).deriv, (dQx s y).deriv]
    ring
  have hQt : ∀ s y, HasDerivAt (fun s => Q s y) (-v * deriv (P s) y - 2 * γ * Q s y) s :=
    fun s y => by
    refine ((h.right s y).sub (h.left s y)).congr_deriv ?_
    rw [((dR s y).const_mul v).deriv, ((dL s y).const_mul v).deriv, (dPx s y).deriv]
    simp only [hQ]
    ring
  have hPxx : DifferentiableAt ℝ (deriv (P t)) x :=
    (show ContDiff ℝ 2 (P t) from (hRx t).add (hLx t)).differentiable_deriv_two x
  have hmixed : HasDerivAt (fun s => deriv (Q s) x)
      (-v * deriv (deriv (P t)) x - 2 * γ * deriv (Q t) x) t := by
    have hW : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Q p.1 p.2) univ := (hR.sub hL).contDiffOn
    have h1 := hasDerivAt_fderiv_param (F := Q) (u := t) (x := x) isOpen_univ hW
      (mem_univ _) 1
    simp only [fderiv_apply_one_eq_deriv] at h1
    have h2 : (fun y => deriv (fun s => Q s y) t)
        = fun y => -v * deriv (P t) y - 2 * γ * Q t y := funext fun y => (hQt t y).deriv
    rw [h2] at h1
    refine h1.congr_deriv ?_
    exact ((hPxx.hasDerivAt.const_mul (-v)).sub
      ((dQx t x).differentiableAt.hasDerivAt.const_mul (2 * γ))).deriv
  have h1 : (deriv fun s => P s x) = fun s => -v * deriv (Q s) x :=
    funext fun s => (hPt s x).deriv
  rw [h1, (hmixed.const_mul (-v)).deriv]
  dsimp only
  ring

end PhysicsMath.StatisticalMechanics.ActiveMatter
