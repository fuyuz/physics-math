module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# The Swift–Hohenberg equation

`∂ₜu = ε u - (k₀² + ∂ₓ²)² u - u³`, a model of the onset of a pattern of wave number `k₀`. It is
the description of a system, not derived here from the equations of a fluid.

## Physical assumptions
None.

## Main definitions
- `IsSwiftHohenbergSolution`, `swiftHohenbergFunctional`

## Main results
- `IsSwiftHohenbergSolution.hasDerivAt_functional`: `dF/dt = -∫ (∂ₜu)²` for periodic solutions
- `IsSwiftHohenbergSolution.antitone_functional`
- `linearSwiftHohenberg_mode_iff`, `exists_growing_mode_iff`: the state `u = 0` is linearly
  unstable exactly if `ε > 0`, fastest at the wave number `k₀`

## Not covered
Existence of solutions, and the patterns that form.

## References
- J. Swift, P. C. Hohenberg, *Hydrodynamic fluctuations at the convective instability*,
  Phys. Rev. A **15**, 319 (1977)
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993)
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {ε k₀ k σ L : ℝ} {u : ℝ → ℝ → ℝ}

/-- `u` solves the **Swift–Hohenberg equation**. -/
def IsSwiftHohenbergSolution (ε k₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, HasDerivAt (fun s => u s x) (ε * u t x - (k₀ ^ 4 * u t x
    + 2 * k₀ ^ 2 * iteratedDeriv 2 (u t) x + iteratedDeriv 4 (u t) x) - u t x ^ 3) t

/-- The functional `∫₀^L (-ε u²/2 + u⁴/4 + ((k₀² + ∂ₓ²) u)²/2)`. -/
noncomputable def swiftHohenbergFunctional (ε k₀ L : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (-(ε / 2) * v x ^ 2 + v x ^ 4 / 4
    + (k₀ ^ 2 * v x + iteratedDeriv 2 v x) ^ 2 / 2)

/-- The first variation of the functional at a solution is `-∫ (∂ₜu)²`. -/
private theorem integral_variation {f : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 f)
    (hper : ∀ t, Function.Periodic (fun x => f (t, x)) L) (t : ℝ)
    (heq : ∀ x, fstDeriv f (t, x) = ε * f (t, x) - (k₀ ^ 4 * f (t, x)
      + 2 * k₀ ^ 2 * sndDeriv (sndDeriv f) (t, x)
      + sndDeriv (sndDeriv (sndDeriv (sndDeriv f))) (t, x)) - f (t, x) ^ 3) :
    ∫ x in (0 : ℝ)..L, ((-(ε * f (t, x)) + f (t, x) ^ 3) * fstDeriv f (t, x)
      + (k₀ ^ 2 * f (t, x) + sndDeriv (sndDeriv f) (t, x))
        * (k₀ ^ 2 * fstDeriv f (t, x) + sndDeriv (sndDeriv (fstDeriv f)) (t, x)))
      = -∫ x in (0 : ℝ)..L, fstDeriv f (t, x) ^ 2 := by
  have h1 : ContDiff ℝ 3 (sndDeriv f) := contDiff_sndDeriv hu
  have h2 : ContDiff ℝ 2 (sndDeriv (sndDeriv f)) := contDiff_sndDeriv h1
  have h3 : ContDiff ℝ 1 (sndDeriv (sndDeriv (sndDeriv f))) := contDiff_sndDeriv h2
  have h4 : ContDiff ℝ 0 (sndDeriv (sndDeriv (sndDeriv (sndDeriv f)))) := contDiff_sndDeriv h3
  have g0 : ContDiff ℝ 3 (fstDeriv f) := contDiff_fstDeriv hu
  have g1 : ContDiff ℝ 2 (sndDeriv (fstDeriv f)) := contDiff_sndDeriv g0
  have g2 : ContDiff ℝ 1 (sndDeriv (sndDeriv (fstDeriv f))) := contDiff_sndDeriv g1
  have ht : ∀ s x, HasDerivAt (fun s => f (s, x)) (fstDeriv f (s, x)) s := fun s x =>
    hasDerivAt_fstDeriv (p := (s, x)) (hu.differentiable (by norm_num) _)
  have hfc : Continuous f := hu.continuous
  -- integration by parts
  have hsx : ∀ {g : ℝ × ℝ → ℝ}, Differentiable ℝ g → ∀ x,
      HasDerivAt (fun y => g (t, y)) (sndDeriv g (t, x)) x := fun hg x =>
    hasDerivAt_sndDeriv (p := (t, x)) (hg _)
  set w : ℝ → ℝ := fun x => k₀ ^ 2 * f (t, x) + sndDeriv (sndDeriv f) (t, x) with hw
  set w' : ℝ → ℝ := fun x => k₀ ^ 2 * sndDeriv f (t, x)
    + sndDeriv (sndDeriv (sndDeriv f)) (t, x) with hw'
  set w'' : ℝ → ℝ := fun x => k₀ ^ 2 * sndDeriv (sndDeriv f) (t, x)
    + sndDeriv (sndDeriv (sndDeriv (sndDeriv f))) (t, x) with hw''
  have hw1 : ∀ x, HasDerivAt w (w' x) x := fun x =>
    ((hsx (hu.differentiable (by norm_num)) x).const_mul _).fun_add
      (hsx (h2.differentiable two_ne_zero) x)
  have hw2 : ∀ x, HasDerivAt w' (w'' x) x := fun x =>
    ((hsx (h1.differentiable (by norm_num)) x).const_mul _).fun_add
      (hsx (h3.differentiable one_ne_zero) x)
  have hc : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → Continuous fun x => g (t, x) := fun hg =>
    hg.comp (Continuous.prodMk_right t)
  have q0 : Function.Periodic (fun x => f (t, x)) L := hper t
  have q1 := periodic_of_hasDerivAt (hsx (hu.differentiable (by norm_num))) q0
  have q2 := periodic_of_hasDerivAt (hsx (h1.differentiable (by norm_num))) q1
  have q3 := periodic_of_hasDerivAt (hsx (h2.differentiable two_ne_zero)) q2
  have p0 : Function.Periodic (fun x => fstDeriv f (t, x)) L := fun x => by
    have h1 := ht t (x + L)
    have h2 : (fun s => f (s, x + L)) = fun s => f (s, x) := funext fun s => hper s x
    rw [h2] at h1
    exact h1.unique (ht t x)
  have p1 := periodic_of_hasDerivAt (hsx (g0.differentiable (by norm_num))) p0
  have per : ∀ {g : ℝ → ℝ}, Function.Periodic g L → g L = g 0 := fun hg => by
    simpa using hg 0
  have hibp := integral_mul_deriv_deriv_periodic (f := w) (f' := w') (f'' := w'')
    (g := fun x => fstDeriv f (t, x)) (L := L) hw1 hw2
    (hsx (g0.differentiable (by norm_num))) (hsx (g1.differentiable two_ne_zero))
    (by
      have := hc h2.continuous
      have := hc h4.continuous
      simp only [hw'']
      fun_prop)
    (hc g2.continuous)
    (by simp only [hw, per q0, per q2]) (by simp only [hw', per q1, per q3])
    (per p0) (per p1)
  have c0 := hc hfc
  have c2 := hc h2.continuous
  have c4 := hc h4.continuous
  have d0 := hc g0.continuous
  have d2 := hc g2.continuous
  have cw : Continuous w := by
    simp only [hw]
    fun_prop
  have cw'' : Continuous w'' := by
    simp only [hw'']
    fun_prop
  set A : ℝ → ℝ := fun x => (-(ε * f (t, x)) + f (t, x) ^ 3 + k₀ ^ 2 * w x)
    * fstDeriv f (t, x) with hA
  have cA : Continuous A := by
    simp only [hA]
    fun_prop
  have cB : Continuous fun x => w x * sndDeriv (sndDeriv (fstDeriv f)) (t, x) := by fun_prop
  have cE : Continuous fun x => w'' x * fstDeriv f (t, x) := by fun_prop
  have hsplit : ∫ x in (0 : ℝ)..L, ((-(ε * f (t, x)) + f (t, x) ^ 3) * fstDeriv f (t, x)
        + w x * (k₀ ^ 2 * fstDeriv f (t, x) + sndDeriv (sndDeriv (fstDeriv f)) (t, x))) = (∫ x in (0 : ℝ)..L, A x)
      + ∫ x in (0 : ℝ)..L, w x * sndDeriv (sndDeriv (fstDeriv f)) (t, x) := by
    rw [← intervalIntegral.integral_add (cA.intervalIntegrable _ _)
      (cB.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hA, hw]
    ring
  have hgoal : (fun x => (-(ε * f (t, x)) + f (t, x) ^ 3) * fstDeriv f (t, x)
      + (k₀ ^ 2 * f (t, x) + sndDeriv (sndDeriv f) (t, x))
        * (k₀ ^ 2 * fstDeriv f (t, x) + sndDeriv (sndDeriv (fstDeriv f)) (t, x)))
      = fun x => (-(ε * f (t, x)) + f (t, x) ^ 3) * fstDeriv f (t, x)
        + w x * (k₀ ^ 2 * fstDeriv f (t, x) + sndDeriv (sndDeriv (fstDeriv f)) (t, x)) := rfl
  rw [hgoal, hsplit, hibp, ← intervalIntegral.integral_add (cA.intervalIntegrable _ _)
    (cE.intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [hA, hw, hw'']
  linear_combination (fstDeriv f (t, x)) * heq x

/-- **The functional decreases at the rate `∫ (∂ₜu)²`** along solutions that are four times
continuously differentiable and periodic in `x` with the period `L`. -/
theorem IsSwiftHohenbergSolution.hasDerivAt_functional (h : IsSwiftHohenbergSolution ε k₀ u)
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L) (t : ℝ) :
    HasDerivAt (fun s => swiftHohenbergFunctional ε k₀ L (u s))
      (-∫ x in (0 : ℝ)..L, deriv (fun s => u s x) t ^ 2) t := by
  set f := Function.uncurry u with hf
  have h1 : ContDiff ℝ 3 (sndDeriv f) := contDiff_sndDeriv hu
  have h2 : ContDiff ℝ 2 (sndDeriv (sndDeriv f)) := contDiff_sndDeriv h1
  have g0 : ContDiff ℝ 3 (fstDeriv f) := contDiff_fstDeriv hu
  have g2 : ContDiff ℝ 1 (sndDeriv (sndDeriv (fstDeriv f))) :=
    contDiff_sndDeriv (contDiff_sndDeriv g0)
  -- the derivatives with respect to `x` as partial derivatives
  have e2 : ∀ s x, iteratedDeriv 2 (u s) x = sndDeriv (sndDeriv f) (s, x) := fun s x =>
    congrFun (iteratedDeriv_slice (n := 2) (hu.of_le (by norm_num)) s) x
  have e4 : ∀ s x, iteratedDeriv 4 (u s) x
      = sndDeriv (sndDeriv (sndDeriv (sndDeriv f))) (s, x) := fun s x =>
    congrFun (iteratedDeriv_slice (n := 4) hu s) x
  have ht : ∀ s x, HasDerivAt (fun s => u s x) (fstDeriv f (s, x)) s := fun s x =>
    hasDerivAt_fstDeriv (p := (s, x)) (hu.differentiable (by norm_num) _)
  have hcomm : fstDeriv (sndDeriv (sndDeriv f)) = sndDeriv (sndDeriv (fstDeriv f)) := by
    rw [fstDeriv_sndDeriv_comm (h1.of_le (by norm_num)),
      fstDeriv_sndDeriv_comm (hu.of_le (by norm_num))]
  have htt : ∀ s x, HasDerivAt (fun s => sndDeriv (sndDeriv f) (s, x))
      (sndDeriv (sndDeriv (fstDeriv f)) (s, x)) s := fun s x => by
    rw [← hcomm]
    exact hasDerivAt_fstDeriv (p := (s, x)) (h2.differentiable two_ne_zero _)
  set F : ℝ → ℝ → ℝ := fun s x => -(ε / 2) * f (s, x) ^ 2 + f (s, x) ^ 4 / 4
    + (k₀ ^ 2 * f (s, x) + sndDeriv (sndDeriv f) (s, x)) ^ 2 / 2 with hF
  set F' : ℝ → ℝ → ℝ := fun s x => (-(ε * f (s, x)) + f (s, x) ^ 3) * fstDeriv f (s, x)
    + (k₀ ^ 2 * f (s, x) + sndDeriv (sndDeriv f) (s, x))
      * (k₀ ^ 2 * fstDeriv f (s, x) + sndDeriv (sndDeriv (fstDeriv f)) (s, x)) with hF'
  have hfc : Continuous f := hu.continuous
  have hFc : ∀ s, Continuous (F s) := fun s => by
    have c2 := h2.continuous
    simp only [hF]
    fun_prop
  have hF'c : Continuous (Function.uncurry F') := by
    have c2 := h2.continuous
    have d0 := g0.continuous
    have d2 := g2.continuous
    have : Function.uncurry F' = fun p => (-(ε * f p) + f p ^ 3) * fstDeriv f p
        + (k₀ ^ 2 * f p + sndDeriv (sndDeriv f) p)
          * (k₀ ^ 2 * fstDeriv f p + sndDeriv (sndDeriv (fstDeriv f)) p) := rfl
    rw [this]
    fun_prop
  have hFd : ∀ s x, HasDerivAt (fun s => F s x) (F' s x) s := fun s x => by
    have a : HasDerivAt (fun s => f (s, x)) (fstDeriv f (s, x)) s := ht s x
    refine ((((a.fun_pow 2).const_mul (-(ε / 2))).fun_add ((a.fun_pow 4).div_const 4)).fun_add
      ((((a.const_mul (k₀ ^ 2)).fun_add (htt s x)).fun_pow 2).div_const 2)).congr_deriv ?_
    simp only [hF']
    push_cast
    ring
  have hfun : (fun s => swiftHohenbergFunctional ε k₀ L (u s))
      = fun s => ∫ x in (0 : ℝ)..L, F s x := funext fun s => by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hF, e2]
    simp only [hf, Function.uncurry_apply_pair]
  rw [hfun]
  refine (hasDerivAt_intervalIntegral_of_continuous hFc hF'c hFd t).congr_deriv ?_
  have hd : ∀ x, deriv (fun s => u s x) t = fstDeriv f (t, x) := fun x => (ht t x).deriv
  simp only [hF', hd]
  refine integral_variation hu hper t fun x => ?_
  rw [← e2, ← e4]
  exact (ht t x).unique (h t x)

/-- **The functional does not increase** along periodic solutions. -/
theorem IsSwiftHohenbergSolution.antitone_functional (h : IsSwiftHohenbergSolution ε k₀ u)
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hL : 0 ≤ L) : Antitone fun t => swiftHohenbergFunctional ε k₀ L (u t) :=
  antitone_of_hasDerivAt_nonpos (fun t => h.hasDerivAt_functional hu hper t) fun _ =>
    neg_nonpos.mpr (intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _)

/-! ### Linear instability -/

/-- The mode `e^{σt} cos kx` solves the equation linearized around `u = 0` exactly if
`σ = ε - (k₀² - k²)²`. -/
theorem linearSwiftHohenberg_mode_iff :
    (∀ t x, HasDerivAt (fun s => exp (σ * s) * cos (k * x))
      (ε * (exp (σ * t) * cos (k * x))
        - (k₀ ^ 4 * (exp (σ * t) * cos (k * x))
          + 2 * k₀ ^ 2 * iteratedDeriv 2 (fun y => exp (σ * t) * cos (k * y)) x
          + iteratedDeriv 4 (fun y => exp (σ * t) * cos (k * y)) x)) t)
      ↔ σ = ε - (k₀ ^ 2 - k ^ 2) ^ 2 := by
  have hc : ∀ x, HasDerivAt (fun y => cos (k * y)) (-k * sin (k * x)) x := fun x => by
    refine (((hasDerivAt_id x).const_mul k).cos).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hs : ∀ x, HasDerivAt (fun y => sin (k * y)) (k * cos (k * x)) x := fun x => by
    refine (((hasDerivAt_id x).const_mul k).sin).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have h2 : ∀ a : ℝ, iteratedDeriv 2 (fun y => a * cos (k * y))
      = fun y => -k ^ 2 * a * cos (k * y) := fun a => by
    have e1 : deriv (fun y => a * cos (k * y)) = fun y => -(a * k) * sin (k * y) :=
      funext fun y => by
        rw [((hc y).const_mul a).deriv]
        ring
    have e2 : deriv (fun y => -(a * k) * sin (k * y)) = fun y => -k ^ 2 * a * cos (k * y) :=
      funext fun y => by
        rw [((hs y).const_mul _).deriv]
        ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
  have h4 : ∀ a : ℝ, iteratedDeriv 4 (fun y => a * cos (k * y))
      = fun y => k ^ 4 * a * cos (k * y) := fun a => by
    have : iteratedDeriv 4 (fun y => a * cos (k * y))
        = iteratedDeriv 2 (iteratedDeriv 2 fun y => a * cos (k * y)) := by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [this, h2, h2]
    funext y
    ring
  have hd : ∀ t x, HasDerivAt (fun s => exp (σ * s) * cos (k * x))
      (σ * (exp (σ * t) * cos (k * x))) t := fun t x => by
    refine ((((hasDerivAt_id t).const_mul σ).exp).mul_const _).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hr : ∀ t x : ℝ, ε * (exp (σ * t) * cos (k * x))
      - (k₀ ^ 4 * (exp (σ * t) * cos (k * x))
        + 2 * k₀ ^ 2 * iteratedDeriv 2 (fun y => exp (σ * t) * cos (k * y)) x
        + iteratedDeriv 4 (fun y => exp (σ * t) * cos (k * y)) x)
      = (ε - (k₀ ^ 2 - k ^ 2) ^ 2) * (exp (σ * t) * cos (k * x)) := fun t x => by
    rw [h2, h4]
    ring
  simp only [hr]
  constructor
  · intro h
    have := (hd 0 0).unique (h 0 0)
    simpa using this
  · intro h t x
    rw [← h]
    exact hd t x

/-- **The state `u = 0` is linearly unstable exactly if `ε > 0`**; the largest growth rate `ε`
belongs to the wave number `k₀`. -/
theorem exists_growing_mode_iff : (∃ k : ℝ, 0 < ε - (k₀ ^ 2 - k ^ 2) ^ 2) ↔ 0 < ε := by
  refine ⟨fun ⟨k, h⟩ => ?_, fun h => ⟨k₀, ?_⟩⟩
  · linarith [sq_nonneg (k₀ ^ 2 - k ^ 2)]
  · rwa [sub_self, zero_pow two_ne_zero, sub_zero]

end PhysicsMath.StatisticalMechanics.SelfOrganization
