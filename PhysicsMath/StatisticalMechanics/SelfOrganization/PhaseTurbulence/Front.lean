module

public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.StatisticalMechanics.SelfOrganization.PhaseTurbulence.Equation

/-!
# An exact front of the equation of Kuramoto and Sivashinsky

`u(x) = (15/19) √(11/19) (11 tanh³ y - 9 tanh y)` with `y = √(11/19) x / 2` is a stationary
solution on the line, with the limits `±(30/19) √(11/19)` (Kuramoto and Tsuzuki). A change of frame
turns it into a front that moves with any velocity.

## Physical assumptions
None.

## Main results
- `isKuramotoSivashinskySolution_front`: the stationary front
- `tendsto_kuramotoSivashinskyFront`: its limits
- `isKuramotoSivashinskySolution_movingFront`

## Not covered
Stability of the front.

## References
- Y. Kuramoto, T. Tsuzuki, *Persistent Propagation of Concentration Waves in Dissipative Media
  Far from Thermal Equilibrium*, Prog. Theor. Phys. **55**, 356 (1976), doi 10.1143/PTP.55.356
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

/-- The profile of the front,
`(15/19) √(11/19) (11 tanh³ y - 9 tanh y)` with `y = √(11/19) x / 2`. -/
noncomputable def kuramotoSivashinskyFront (x : ℝ) : ℝ :=
  15 / 19 * √(11 / 19)
    * (11 * tanh (√(11 / 19) / 2 * x) ^ 3 - 9 * tanh (√(11 / 19) / 2 * x))

private theorem contDiff_tanh' {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  have : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [this]
  exact contDiff_sinh.div contDiff_cosh fun x => (cosh_pos x).ne'

private theorem contDiff_front : ContDiff ℝ 4 kuramotoSivashinskyFront := by
  have h : ContDiff ℝ 4 fun x => tanh (√(11 / 19) / 2 * x) :=
    contDiff_tanh'.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((contDiff_const.mul (h.pow 3)).sub (contDiff_const.mul h))

/-- The front solves the stationary equation `u u' + u'' + u'''' = 0`. -/
theorem kuramotoSivashinskyFront_stationary (x : ℝ) :
    kuramotoSivashinskyFront x * deriv kuramotoSivashinskyFront x
      + iteratedDeriv 2 kuramotoSivashinskyFront x
      + iteratedDeriv 4 kuramotoSivashinskyFront x = 0 := by
  set κ := √(11 / 19) / 2 with hκ
  have κ2 : κ ^ 2 = 11 / 76 := by
    rw [hκ, div_pow, sq_sqrt (show (0 : ℝ) ≤ 11 / 19 by norm_num)]
    norm_num
  set A := 30 / 19 * κ with hA
  set T : ℝ → ℝ := fun x => tanh (κ * x) with hT
  have dT : ∀ x, HasDerivAt T ((1 - T x ^ 2) * κ) x := fun x => by
    have u : HasDerivAt (fun x => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    exact (hasDerivAt_tanh_one_sub_sq _).comp x u
  have e0 : kuramotoSivashinskyFront = fun x => A * (11 * T x ^ 3 - 9 * T x) := by
    funext x
    have : 15 / 19 * √(11 / 19) = A := by
      rw [hA, hκ]
      ring
    simp only [kuramotoSivashinskyFront, this, ← hκ, hT]
  have d1 : deriv (fun x => A * (11 * T x ^ 3 - 9 * T x))
      = fun x => A * κ * (-9 + 42 * T x ^ 2 - 33 * T x ^ 4) := funext fun x => by
    refine (((((dT x).fun_pow 3).const_mul 11).fun_sub ((dT x).const_mul 9)).const_mul
      A).deriv.trans ?_
    push_cast
    ring
  have d2 : deriv (fun x => A * κ * (-9 + 42 * T x ^ 2 - 33 * T x ^ 4))
      = fun x => A * κ ^ 2 * (84 * T x - 216 * T x ^ 3 + 132 * T x ^ 5) := funext fun x => by
    refine (((((dT x).fun_pow 2).const_mul 42).const_add (-9) |>.fun_sub
      (((dT x).fun_pow 4).const_mul 33)).const_mul (A * κ)).deriv.trans ?_
    push_cast
    ring
  have d3 : deriv (fun x => A * κ ^ 2 * (84 * T x - 216 * T x ^ 3 + 132 * T x ^ 5))
      = fun x => A * κ ^ 3 * (84 - 732 * T x ^ 2 + 1308 * T x ^ 4 - 660 * T x ^ 6) :=
    funext fun x => by
    refine (((((dT x).const_mul 84).fun_sub (((dT x).fun_pow 3).const_mul 216)).fun_add
      (((dT x).fun_pow 5).const_mul 132)).const_mul (A * κ ^ 2)).deriv.trans ?_
    push_cast
    ring
  have d4 : deriv (fun x => A * κ ^ 3 * (84 - 732 * T x ^ 2 + 1308 * T x ^ 4 - 660 * T x ^ 6))
      = fun x => A * κ ^ 4
        * (-1464 * T x + 6696 * T x ^ 3 - 9192 * T x ^ 5 + 3960 * T x ^ 7) := funext fun x => by
    refine ((((((dT x).fun_pow 2).const_mul 732).const_sub 84 |>.fun_add
      (((dT x).fun_pow 4).const_mul 1308)).fun_sub
      (((dT x).fun_pow 6).const_mul 660)).const_mul (A * κ ^ 3)).deriv.trans ?_
    push_cast
    ring
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [e0, d1, d2, d3, d4]
  simp only [hA]
  linear_combination (30 / 19 * κ * κ ^ 2
    * (-1464 * T x + 6696 * T x ^ 3 - 9192 * T x ^ 5 + 3960 * T x ^ 7)) * κ2

/-- **The front is a stationary solution** of the equation on the line. -/
theorem isKuramotoSivashinskySolution_front :
    IsKuramotoSivashinskySolution fun _ x => kuramotoSivashinskyFront x := by
  refine ⟨contDiff_front.comp contDiff_snd, fun t _ x => ?_⟩
  refine (hasDerivAt_const t _).congr_deriv ?_
  linear_combination kuramotoSivashinskyFront_stationary x

/-- **The limits of the front** are `±(30/19) √(11/19)`. -/
theorem tendsto_kuramotoSivashinskyFront :
    Tendsto kuramotoSivashinskyFront atTop (𝓝 (30 / 19 * √(11 / 19))) ∧
      Tendsto kuramotoSivashinskyFront atBot (𝓝 (-(30 / 19 * √(11 / 19)))) := by
  have κ0 : 0 < √(11 / 19) / 2 := by positivity
  have top : Tendsto (fun x => tanh (√(11 / 19) / 2 * x)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop κ0)
  have bot : Tendsto (fun x => tanh (√(11 / 19) / 2 * x)) atBot (𝓝 (-1)) :=
    tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot κ0)
  have lim : ∀ {l : Filter ℝ} {c : ℝ}, Tendsto (fun x => tanh (√(11 / 19) / 2 * x)) l (𝓝 c) →
      Tendsto kuramotoSivashinskyFront l
        (𝓝 (15 / 19 * √(11 / 19) * (11 * c ^ 3 - 9 * c))) := fun h =>
    (((h.pow 3).const_mul 11).sub (h.const_mul 9)).const_mul _
  refine ⟨?_, ?_⟩
  · have e : 30 / 19 * √(11 / 19) = 15 / 19 * √(11 / 19) * (11 * 1 ^ 3 - 9 * 1) := by ring
    rw [e]
    exact lim top
  · have e : -(30 / 19 * √(11 / 19))
        = 15 / 19 * √(11 / 19) * (11 * (-1) ^ 3 - 9 * (-1)) := by ring
    rw [e]
    exact lim bot

/-- **A moving front**: the stationary front seen from a moving frame. -/
theorem isKuramotoSivashinskySolution_movingFront (c : ℝ) :
    IsKuramotoSivashinskySolution fun t x => kuramotoSivashinskyFront (x - c * t) + c :=
  isKuramotoSivashinskySolution_front.galilean c

end PhysicsMath.StatisticalMechanics.SelfOrganization
