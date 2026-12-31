module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Equation
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Patterns.SwiftHohenberg

/-!
# The equation of Newell, Whitehead and Segel

Slightly above the onset of the Swift–Hohenberg equation `∂ₜu = εu - (1 + ∂ₓ²)²u - u³` the
pattern `e^{ix}` has an amplitude that varies slowly, `A(X, T)` with `X = √ε x`, `T = εt`. The
function
`u = √ε (A e^{ix} + c.c.) - ε^{3/2} (A³ e^{3ix}/64 + c.c.)`
satisfies the equation up to terms of order `ε²`, uniformly in `x` and `t`, exactly if `A` obeys
`∂_T A = A + 4 ∂_X² A - 3 |A|² A`; for any other `A` the difference is of the order `ε^{3/2}`.

This is the **consistency** of the approximation: it does not say that solutions of the two
equations stay close to each other (proved by Collet and Eckmann, not covered here).

## Physical assumptions
None; the Swift–Hohenberg equation is a model that describes the system (an input). The amplitude
`A` is smooth and bounded with its derivatives; the existence of solutions is a hypothesis.

## Main definitions
- `IsNewellWhiteheadSegelSolution`, `shAnsatz`, `amplitudeDefect`

## Main results
- `isNewellWhiteheadSegelSolution_iff_ginzburgLandau`: a change of scale gives the equation of
  Ginzburg and Landau
- `isNewellWhiteheadSegelSolution_roll_iff`: the rolls `R e^{iqX}`, `3R² = 1 - 4q²`
- `shAnsatz_residual_expansion`: the difference of the two sides of the Swift–Hohenberg equation
  is `ε^{3/2} 2 Re(defect e^{ix}) + O(ε²)`
- `shAnsatz_residual_le`: it is `O(ε²)` for solutions of the amplitude equation
- `tendsto_linear_growth_band`: the band of patterns of the amplitude equation is the band of
  growing modes of the Swift–Hohenberg equation to leading order

## Not covered
The closeness of solutions of the two equations over long times; more space dimensions.

## References
- A. C. Newell, J. A. Whitehead, *Finite bandwidth, finite amplitude convection*,
  J. Fluid Mech. **38**, 279 (1969), doi 10.1017/S0022112069000176
- L. A. Segel, *Distant side-walls cause slow amplitude modulation of cellular convection*,
  J. Fluid Mech. **38**, 203 (1969), doi 10.1017/S0022112069000127
- P. Collet, J.-P. Eckmann, *The time dependent amplitude equation for the Swift-Hohenberg
  problem*, Commun. Math. Phys. **132**, 139 (1990), doi 10.1007/BF02278004
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {A At : ℝ → ℝ → ℂ} {ε t x M q R : ℝ}

/-- `A(T, X)` solves the **equation of Newell, Whitehead and Segel**
`∂_T A = A + 4 ∂_X² A - 3 |A|² A`. -/
structure IsNewellWhiteheadSegelSolution (A : ℝ → ℝ → ℂ) : Prop where
  /-- `A` is twice continuously differentiable in space. -/
  contDiff_x : ∀ T, ContDiff ℝ 2 (A T)
  /-- The equation. -/
  equation : ∀ T X, HasDerivAt (fun s => A s X)
    (A T X + 4 * iteratedDeriv 2 (A T) X - 3 * normSq (A T X) * A T X) T

/-- The difference `∂_T A - A - 4 ∂_X² A + 3 |A|² A`, with `At` the derivative in `T`. -/
noncomputable def amplitudeDefect (A At : ℝ → ℝ → ℂ) (T X : ℝ) : ℂ :=
  At T X - A T X - 4 * iteratedDeriv 2 (A T) X + 3 * normSq (A T X) * A T X

/-- The approximation `√ε (A e^{ix} + c.c.) - ε^{3/2} (A³ e^{3ix}/64 + c.c.)`, with `A` taken at
the slow time `εt` and the large length `√ε x`. -/
noncomputable def shAnsatz (ε : ℝ) (A : ℝ → ℝ → ℂ) (t x : ℝ) : ℝ :=
  2 * ((√ε : ℂ) * A (ε * t) (√ε * x) * exp (I * x)
    - (√ε : ℂ) ^ 3 * A (ε * t) (√ε * x) ^ 3 * exp (3 * I * x) / 64).re

/-! ### Change of scale and rolls -/

/-- **A change of scale** turns the equation of Newell, Whitehead and Segel into that of Ginzburg
and Landau. -/
theorem isNewellWhiteheadSegelSolution_iff_ginzburgLandau :
    IsNewellWhiteheadSegelSolution A
      ↔ IsGinzburgLandauSolution 0 0 (fun t x => (√3 : ℝ) * A t (2 * x)) := by
  have r : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have r2 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have scale : ∀ T, ContDiff ℝ 2 (A T) → ∀ X : ℝ,
      iteratedDeriv 2 (fun x => (√3 : ℝ) * A T (2 * x)) X
        = (√3 : ℝ) * (4 * iteratedDeriv 2 (A T) (2 * X)) := by
    intro T h X
    rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_smul h (2 : ℝ)) X]
    norm_num [real_smul]
  have rhs : ∀ T, ContDiff ℝ 2 (A T) → ∀ X : ℝ,
      (√3 : ℝ) * A T (2 * X)
          + (1 + I * (0 : ℝ)) * iteratedDeriv 2 (fun x => (√3 : ℝ) * A T (2 * x)) X
          - (1 + I * (0 : ℝ)) * normSq ((√3 : ℝ) * A T (2 * X)) * ((√3 : ℝ) * A T (2 * X))
        = (√3 : ℝ) * (A T (2 * X) + 4 * iteratedDeriv 2 (A T) (2 * X)
          - 3 * normSq (A T (2 * X)) * A T (2 * X)) := by
    intro T h X
    rw [scale T h, map_mul, normSq_ofReal,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    push_cast
    ring
  constructor
  · intro h
    refine ⟨fun T => contDiff_const.mul ((h.contDiff_x T).comp
      (contDiff_const.mul contDiff_id)), fun T X => ?_⟩
    rw [rhs T (h.contDiff_x T)]
    exact (h.equation T (2 * X)).const_mul _
  · intro h
    have c : ∀ T, ContDiff ℝ 2 (A T) := fun T => by
      have e : A T = fun y => ((√3 : ℝ) : ℂ)⁻¹ * ((√3 : ℝ) * A T (2 * (y / 2))) :=
        funext fun y => by rw [inv_mul_cancel_left₀ r, mul_div_cancel₀ y two_ne_zero]
      rw [e]
      exact contDiff_const.mul ((h.contDiff_x T).comp (contDiff_id.div_const 2))
    refine ⟨c, fun T X => ?_⟩
    have h1 := (h.equation T (X / 2)).const_mul ((√3 : ℝ) : ℂ)⁻¹
    rw [rhs T (c T), mul_div_cancel₀ X two_ne_zero, inv_mul_cancel_left₀ r] at h1
    simpa only [inv_mul_cancel_left₀ r] using h1

/-- **Rolls**: `R e^{iqX}` solves the equation exactly if `R = 0` or `3R² = 1 - 4q²`. In the
variables of the Swift–Hohenberg equation this is the wave number `k = 1 + √ε q`, so patterns
exist for `k` between `1 - √ε/2` and `1 + √ε/2`. -/
theorem isNewellWhiteheadSegelSolution_roll_iff :
    IsNewellWhiteheadSegelSolution (fun _ X => (R : ℂ) * exp (I * (q * X : ℝ)))
      ↔ R = 0 ∨ 3 * R ^ 2 = 1 - 4 * q ^ 2 := by
  have e : (fun t x : ℝ => ((√3 : ℝ) : ℂ) * ((R : ℂ) * exp (I * (q * (2 * x) : ℝ))))
      = fun _ x => ((√3 * R : ℝ) : ℂ) * exp (I * ((2 * q) * x : ℝ)) := by
    funext t x
    rw [show q * (2 * x) = 2 * q * x by ring, ofReal_mul (√3) R]
    ring
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [isNewellWhiteheadSegelSolution_iff_ginzburgLandau, e,
    isGinzburgLandauSolution_realPlaneWave_iff, mul_eq_zero, or_iff_right h3, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), mul_pow]
  norm_num

/-- **The two bands agree to leading order**: at the wave number `k = 1 + √ε q/2`, which
corresponds to the wave number `q` of the rescaled equation of Ginzburg and Landau, the growth
rate `ε - (1 - k²)²` of the linear Swift–Hohenberg mode, divided by `ε`, tends to `1 - q²`. -/
theorem tendsto_linear_growth_band (q : ℝ) :
    Tendsto (fun ε => (ε - (1 ^ 2 - (1 + √ε * q / 2) ^ 2) ^ 2) / ε) (𝓝[>] 0)
      (𝓝 (1 - q ^ 2)) := by
  have lim : Tendsto (fun ε => 1 - q ^ 2 * (1 + √ε * q / 4) ^ 2) (𝓝[>] 0)
      (𝓝 (1 - q ^ 2)) := by
    have c : Continuous fun ε => 1 - q ^ 2 * (1 + √ε * q / 4) ^ 2 := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have s := Real.sq_sqrt hε.le
  have s0 := (Real.sqrt_pos.2 hε).ne'
  generalize √ε = r at s s0 ⊢
  subst s
  field_simp
  ring

/-! ### Derivatives -/

/-- The derivative of order `n ≤ 4` of `f(sx) e^{imx}` in terms of the derivatives `fⱼ` of
`f`. -/
private noncomputable def modeDeriv (s m : ℝ) (f : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (n + 1), n.choose j * (I * m) ^ (n - j) * (s : ℂ) ^ j * f j (s * x))
    * exp (I * m * x)

private theorem modeDeriv_two (s m : ℝ) (f : ℕ → ℝ → ℂ) (x : ℝ) :
    modeDeriv s m f 2 x = ((I * m) ^ 2 * f 0 (s * x) + 2 * (I * m) * s * f 1 (s * x)
      + s ^ 2 * f 2 (s * x)) * exp (I * m * x) := by
  simp [modeDeriv, Finset.sum_range_succ, Nat.choose]

private theorem modeDeriv_four (s m : ℝ) (f : ℕ → ℝ → ℂ) (x : ℝ) :
    modeDeriv s m f 4 x = ((I * m) ^ 4 * f 0 (s * x) + 4 * (I * m) ^ 3 * s * f 1 (s * x)
      + 6 * (I * m) ^ 2 * s ^ 2 * f 2 (s * x) + 4 * (I * m) * s ^ 3 * f 3 (s * x)
      + s ^ 4 * f 4 (s * x)) * exp (I * m * x) := by
  simp [modeDeriv, Finset.sum_range_succ, Nat.choose]

private theorem hasDerivAt_modeDeriv {s m : ℝ} {f : ℕ → ℝ → ℂ}
    (hf : ∀ j < 4, ∀ y, HasDerivAt (f j) (f (j + 1) y) y) {n : ℕ} (hn : n < 4) (x : ℝ) :
    HasDerivAt (modeDeriv s m f n) (modeDeriv s m f (n + 1) x) x := by
  have c : ∀ j < 4, HasDerivAt (fun x => f j (s * x)) ((s : ℂ) * f (j + 1) (s * x)) x := by
    intro j hj
    have u : HasDerivAt (fun x => s * x) s x := by simpa using (hasDerivAt_id x).const_mul s
    have := (hf j hj (s * x)).scomp x u
    rwa [real_smul] at this
  have e : HasDerivAt (fun x : ℝ => exp (I * m * x)) (exp (I * m * x) * (I * m)) x := by
    have := ((hasDerivAt_id x).ofReal_comp.const_mul (I * m)).cexp
    simpa using this
  have d := (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j hj => (c j (by
    have := Finset.mem_range.1 hj
    omega)).const_mul ((n.choose j : ℂ) * (I * m) ^ (n - j) * (s : ℂ) ^ j)).fun_mul e
  refine d.congr_deriv ?_
  interval_cases n <;>
    simp [modeDeriv, Finset.sum_range_succ, Nat.choose] <;> ring

private theorem iteratedDeriv_two_re {h : ℕ → ℝ → ℂ}
    (hh : ∀ j < 4, ∀ y, HasDerivAt (h j) (h (j + 1) y) y) :
    iteratedDeriv 2 (fun y => 2 * (h 0 y).re) = (fun y => 2 * (h 2 y).re) ∧
      iteratedDeriv 4 (fun y => 2 * (h 0 y).re) = fun y => 2 * (h 4 y).re := by
  have d : ∀ j < 4, deriv (fun y => 2 * (h j y).re) = fun y => 2 * (h (j + 1) y).re :=
    fun j hj => funext fun y => by
      have := (reCLM.hasFDerivAt.comp_hasDerivAt y (hh j hj y)).const_mul 2
      exact this.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [d 0 (by norm_num), d 1 (by norm_num), d 2 (by norm_num), d 3 (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- The derivatives of the third power of a function. -/
private noncomputable def cubeDeriv (a : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, y => a 0 y ^ 3
  | 1, y => 3 * a 0 y ^ 2 * a 1 y
  | 2, y => 6 * a 0 y * a 1 y ^ 2 + 3 * a 0 y ^ 2 * a 2 y
  | 3, y => 6 * a 1 y ^ 3 + 18 * a 0 y * a 1 y * a 2 y + 3 * a 0 y ^ 2 * a 3 y
  | _, y => 36 * a 1 y ^ 2 * a 2 y + 18 * a 0 y * a 2 y ^ 2 + 24 * a 0 y * a 1 y * a 3 y
      + 3 * a 0 y ^ 2 * a 4 y

private theorem hasDerivAt_cubeDeriv {a : ℕ → ℝ → ℂ}
    (ha : ∀ j < 4, ∀ y, HasDerivAt (a j) (a (j + 1) y) y) :
    ∀ j < 4, ∀ y, HasDerivAt (cubeDeriv a j) (cubeDeriv a (j + 1) y) y := by
  intro j hj y
  have d0 := ha 0 (by norm_num) y
  have d1 := ha 1 (by norm_num) y
  have d2 := ha 2 (by norm_num) y
  have d3 := ha 3 (by norm_num) y
  interval_cases j <;> simp only [cubeDeriv, zero_add, Nat.reduceAdd]
  · refine (d0.fun_pow 3).congr_deriv ?_
    push_cast
    ring
  · refine (((d0.fun_pow 2).const_mul 3).fun_mul d1).congr_deriv ?_
    push_cast
    ring
  · refine (((d0.const_mul 6).fun_mul (d1.fun_pow 2)).fun_add
      (((d0.fun_pow 2).const_mul 3).fun_mul d2)).congr_deriv ?_
    push_cast
    ring
  · refine ((((d1.fun_pow 3).const_mul 6).fun_add
      (((d0.const_mul 18).fun_mul d1).fun_mul d2)).fun_add
      (((d0.fun_pow 2).const_mul 3).fun_mul d3)).congr_deriv ?_
    push_cast
    ring

private theorem norm_cubeDeriv_le {a : ℕ → ℝ → ℂ} {y : ℝ} (hM : 0 ≤ M)
    (ha : ∀ j ≤ 4, ‖a j y‖ ≤ M) :
    ‖cubeDeriv a 1 y‖ ≤ 3 * M ^ 3 ∧ ‖cubeDeriv a 2 y‖ ≤ 9 * M ^ 3 ∧
      ‖cubeDeriv a 3 y‖ ≤ 27 * M ^ 3 ∧ ‖cubeDeriv a 4 y‖ ≤ 81 * M ^ 3 := by
  have h0 := ha 0 (by norm_num)
  have h1 := ha 1 (by norm_num)
  have h2 := ha 2 (by norm_num)
  have h3 := ha 3 (by norm_num)
  have h4 := ha 4 le_rfl
  have mono : ∀ (n : ℕ) (p q r : ℂ), ‖p‖ ≤ M → ‖q‖ ≤ M → ‖r‖ ≤ M →
      ‖(n : ℂ) * p * q * r‖ ≤ n * M ^ 3 := by
    intro n p q r hp hq hr
    rw [norm_mul, norm_mul, norm_mul, norm_natCast]
    calc (n : ℝ) * ‖p‖ * ‖q‖ * ‖r‖ ≤ n * M * M * M := by gcongr
      _ = n * M ^ 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : cubeDeriv a 1 y = (3 : ℕ) * a 0 y * a 0 y * a 1 y := by
      simp only [cubeDeriv, Nat.cast_ofNat]
      ring
    rw [e]
    exact_mod_cast mono 3 _ _ _ h0 h0 h1
  · have e : cubeDeriv a 2 y
        = (6 : ℕ) * a 0 y * a 1 y * a 1 y + (3 : ℕ) * a 0 y * a 0 y * a 2 y := by
      simp only [cubeDeriv, Nat.cast_ofNat]
      ring
    rw [e]
    refine (norm_add_le _ _).trans
      ((add_le_add (mono 6 _ _ _ h0 h1 h1) (mono 3 _ _ _ h0 h0 h2)).trans_eq ?_)
    push_cast
    ring
  · have e : cubeDeriv a 3 y = (6 : ℕ) * a 1 y * a 1 y * a 1 y
        + (18 : ℕ) * a 0 y * a 1 y * a 2 y + (3 : ℕ) * a 0 y * a 0 y * a 3 y := by
      simp only [cubeDeriv, Nat.cast_ofNat]
      ring
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add (mono 6 _ _ _ h1 h1 h1)
      (mono 18 _ _ _ h0 h1 h2)) (mono 3 _ _ _ h0 h0 h3)).trans_eq ?_)
    push_cast
    ring
  · have e : cubeDeriv a 4 y = (36 : ℕ) * a 1 y * a 1 y * a 2 y
        + (18 : ℕ) * a 0 y * a 2 y * a 2 y + (24 : ℕ) * a 0 y * a 1 y * a 3 y
        + (3 : ℕ) * a 0 y * a 0 y * a 4 y := by
      simp only [cubeDeriv, Nat.cast_ofNat]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add₃_le) _).trans
      ((add_le_add (add_le_add (add_le_add (mono 36 _ _ _ h1 h1 h2) (mono 18 _ _ _ h0 h2 h2))
      (mono 24 _ _ _ h0 h1 h3)) (mono 3 _ _ _ h0 h0 h4)).trans_eq ?_))
    push_cast
    ring

/-! ### The residual -/

private theorem abs_two_re_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) : |2 * z.re| ≤ 2 * r := by
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left ((abs_re_le_norm z).trans h) zero_le_two

/-- The terms of order `ε²` and higher, divided by `ε²`, with `s = √ε`; `a`, `a₁`, …, `b` are the
values of `A`, of its derivatives in `X` and of `∂_T A`, and `e = e^{ix}`. -/
private noncomputable def remainder (s : ℝ) (e : ℂ) (a : ℕ → ℂ) (g : ℕ → ℂ) (b : ℂ) : ℝ :=
  let α := 2 * (a 0 * e).re
  let β := 2 * (g 0 * e ^ 3 / 64).re
  2 * ((4 * I * a 3 + s * a 4) * e
      - (-96 * I * g 1 - 52 * s * g 2 + 12 * I * s ^ 2 * g 3 + s ^ 3 * g 4) * e ^ 3 / 64
      - s * (3 * a 0 ^ 2 * b) * e ^ 3 / 64).re
    + s * β - 3 * s * α ^ 2 * β + 3 * s ^ 3 * α * β ^ 2 - s ^ 5 * β ^ 3

private theorem abs_remainder_le {s : ℝ} {e b : ℂ} {a g : ℕ → ℂ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (he : ‖e‖ = 1) (hM : 0 ≤ M) (ha : ∀ j ≤ 4, ‖a j‖ ≤ M) (hg0 : ‖g 0‖ ≤ M ^ 3)
    (hg1 : ‖g 1‖ ≤ 3 * M ^ 3) (hg2 : ‖g 2‖ ≤ 9 * M ^ 3) (hg3 : ‖g 3‖ ≤ 27 * M ^ 3)
    (hg4 : ‖g 4‖ ≤ 81 * M ^ 3) (hb : ‖b‖ ≤ M) :
    |remainder s e a g b| ≤ 10 * M + 40 * M ^ 3 + M ^ 5 + M ^ 7 + M ^ 9 := by
  have ns : ‖(s : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg hs]
  have bound : ∀ {c z : ℂ} {p r : ℝ}, ‖c‖ ≤ p → ‖z‖ ≤ r → ‖c * z‖ ≤ p * r := by
    intro c z p r h1 h2
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have pow : ∀ n : ℕ, ‖(s : ℂ) ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ns
  have e1 : ‖e ^ 3‖ = 1 := by rw [norm_pow, he, one_pow]
  have h1 : ‖(4 * I * a 3 + s * a 4) * e‖ ≤ 5 * M := by
    rw [norm_mul, he, mul_one]
    have t1 : ‖4 * I * a 3‖ ≤ 4 * M := bound (by norm_num) (ha 3 (by norm_num))
    have t2 : ‖(s : ℂ) * a 4‖ ≤ 1 * M := bound ns (ha 4 le_rfl)
    linarith [norm_add_le (4 * I * a 3) (s * a 4)]
  have h2 : ‖(-96 * I * g 1 - 52 * s * g 2 + 12 * I * s ^ 2 * g 3 + s ^ 3 * g 4) * e ^ 3 / 64‖
      ≤ 1161 * M ^ 3 / 64 := by
    rw [norm_div, norm_mul, e1, mul_one, RCLike.norm_ofNat]
    gcongr
    have t1 : ‖-96 * I * g 1‖ ≤ 96 * (3 * M ^ 3) := bound (by norm_num) hg1
    have t2 : ‖52 * (s : ℂ) * g 2‖ ≤ 52 * 1 * (9 * M ^ 3) :=
      bound (bound (by norm_num) ns) hg2
    have t3 : ‖12 * I * (s : ℂ) ^ 2 * g 3‖ ≤ 12 * 1 * (27 * M ^ 3) :=
      bound (bound (by norm_num) (pow 2)) hg3
    have t4 : ‖(s : ℂ) ^ 3 * g 4‖ ≤ 1 * (81 * M ^ 3) := bound (pow 3) hg4
    have := norm_add_le (-96 * I * g 1 - 52 * s * g 2 + 12 * I * s ^ 2 * g 3) (s ^ 3 * g 4)
    have := norm_add_le (-96 * I * g 1 - 52 * s * g 2) (12 * I * s ^ 2 * g 3)
    have := norm_sub_le (-96 * I * g 1) (52 * s * g 2)
    linarith
  have h3 : ‖(s : ℂ) * (3 * a 0 ^ 2 * b) * e ^ 3 / 64‖ ≤ 3 * M ^ 3 / 64 := by
    rw [norm_div, norm_mul, e1, mul_one, RCLike.norm_ofNat]
    gcongr
    have t1 : ‖3 * a 0 ^ 2 * b‖ ≤ 3 * M ^ 2 * M := bound (bound (by norm_num)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha 0 (by norm_num)) 2)) hb
    exact (bound ns t1).trans_eq (by ring)
  set α := 2 * (a 0 * e).re with hα
  set β := 2 * (g 0 * e ^ 3 / 64).re with hβ
  have hα' : |α| ≤ 2 * M := abs_two_re_le (by
    rw [norm_mul, he, mul_one]
    exact ha 0 (by norm_num))
  have hβ' : |β| ≤ 2 * (M ^ 3 / 64) := abs_two_re_le (by
    rw [norm_div, norm_mul, e1, mul_one, RCLike.norm_ofNat]
    gcongr)
  have main := abs_two_re_le (z := (4 * I * a 3 + s * a 4) * e
      - (-96 * I * g 1 - 52 * s * g 2 + 12 * I * s ^ 2 * g 3 + s ^ 3 * g 4) * e ^ 3 / 64
      - s * (3 * a 0 ^ 2 * b) * e ^ 3 / 64) (r := 5 * M + 1161 * M ^ 3 / 64 + 3 * M ^ 3 / 64)
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3))
  have small : ∀ (n : ℕ) {y r : ℝ}, |y| ≤ r → |s ^ n * y| ≤ r := by
    intro n y r h
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs1)).trans h
  have t1 : |s ^ 1 * β| ≤ 2 * (M ^ 3 / 64) := small 1 hβ'
  have t2 : |s ^ 1 * (3 * α ^ 2 * β)| ≤ 3 * (2 * M) ^ 2 * (2 * (M ^ 3 / 64)) := small 1 (by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    gcongr)
  have t3 : |s ^ 3 * (3 * α * β ^ 2)| ≤ 3 * (2 * M) * (2 * (M ^ 3 / 64)) ^ 2 := small 3 (by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    gcongr)
  have t4 : |s ^ 5 * β ^ 3| ≤ (2 * (M ^ 3 / 64)) ^ 3 := small 5 (by
    rw [abs_pow]
    gcongr)
  have p3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  have p5 : 0 ≤ M ^ 5 := pow_nonneg hM 5
  have p7 : 0 ≤ M ^ 7 := pow_nonneg hM 7
  have p9 : 0 ≤ M ^ 9 := pow_nonneg hM 9
  simp only [remainder, ← hα, ← hβ]
  rw [abs_le] at main t1 t2 t3 t4 ⊢
  constructor <;>
    linarith [main.1, main.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-- **Consistency of the amplitude equation**: for every bound `M` there is a constant `C` such
that for all `ε ∈ (0, 1]` and all smooth `A` whose derivatives in `X` up to the order four and
whose derivative in `T` are bounded by `M`, the difference of the two sides of the Swift–Hohenberg
equation for the approximation is `ε^{3/2} 2 Re(defect e^{ix})` up to at most `C ε²`, where the
defect is `∂_T A - A - 4 ∂_X² A + 3 |A|² A` at `(εt, √ε x)`. -/
theorem shAnsatz_residual_expansion (hM : 0 ≤ M) : ∃ C, ∀ A At : ℝ → ℝ → ℂ,
    (∀ T, ContDiff ℝ 4 (A T)) → (∀ T X, ∀ j ≤ 4, ‖iteratedDeriv j (A T) X‖ ≤ M) →
    (∀ T X, HasDerivAt (fun T => A T X) (At T X) T) → (∀ T X, ‖At T X‖ ≤ M) →
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t x, ∃ d, HasDerivAt (fun τ => shAnsatz ε A τ x) d t ∧
      |d - (ε * shAnsatz ε A t x - (shAnsatz ε A t x
            + 2 * iteratedDeriv 2 (shAnsatz ε A t) x + iteratedDeriv 4 (shAnsatz ε A t) x)
          - shAnsatz ε A t x ^ 3)
        - √ε ^ 3 * (2 * (amplitudeDefect A At (ε * t) (√ε * x) * exp (I * x)).re)|
      ≤ C * ε ^ 2 := by
  refine ⟨10 * M + 40 * M ^ 3 + M ^ 5 + M ^ 7 + M ^ 9,
    fun A At hA hb ht hAt ε hε t x => ?_⟩
  set s := √ε with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := Real.sqrt_le_one.2 hε.2
  have s2 : ε = s ^ 2 := (Real.sq_sqrt hε.1.le).symm
  set T := ε * t with hT
  set a : ℕ → ℝ → ℂ := fun j => iteratedDeriv j (A T) with ha
  have da : ∀ j < 4, ∀ y, HasDerivAt (a j) (a (j + 1) y) y := by
    intro j hj y
    have := ((hA T).differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt
    simpa only [ha, iteratedDeriv_succ] using this
  have dg := hasDerivAt_cubeDeriv da
  -- the derivatives in space
  set h : ℕ → ℝ → ℂ := fun n y => (s : ℂ) * modeDeriv s 1 a n y
    - (s : ℂ) ^ 3 / 64 * modeDeriv s 3 (cubeDeriv a) n y with hh
  have dh : ∀ n < 4, ∀ y, HasDerivAt (h n) (h (n + 1) y) y := fun n hn y =>
    ((hasDerivAt_modeDeriv da hn y).const_mul _).fun_sub
      ((hasDerivAt_modeDeriv dg hn y).const_mul _)
  have e1 : ∀ y : ℝ, exp (I * (1 : ℝ) * y) = exp (I * y) := fun y => by rw [ofReal_one, mul_one]
  have e3 : ∀ y : ℝ, exp (I * (3 : ℝ) * y) = exp (I * y) ^ 3 := fun y => by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have u0 : shAnsatz ε A t = fun y => 2 * (h 0 y).re := by
    funext y
    have e3' : exp (3 * I * y) = exp (I * y) ^ 3 := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [shAnsatz, hh, modeDeriv, zero_add, Finset.sum_range_one, Nat.choose_self,
      Nat.cast_one, Nat.sub_self, pow_zero, one_mul, cubeDeriv, ha, iteratedDeriv_zero, e1, e3,
      e3', ← hs, ← hT]
    congr 2
    ring
  obtain ⟨d2, d4⟩ := iteratedDeriv_two_re dh
  -- the derivative in time
  set e := exp (I * x) with he
  set v := a 0 (s * x) with hv
  set b := At T (s * x) with hbdef
  have dA : HasDerivAt (fun τ => A (ε * τ) (s * x)) ((ε : ℂ) * b) t := by
    have u : HasDerivAt (fun τ => ε * τ) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    have := (ht T (s * x)).scomp t u
    rwa [real_smul] at this
  have du := (reCLM.hasFDerivAt.comp_hasDerivAt t (((dA.const_mul (s : ℂ)).mul_const e).fun_sub
    ((((dA.fun_pow 3).const_mul ((s : ℂ) ^ 3)).mul_const (exp (3 * I * x))).div_const
      64))).const_mul 2
  refine ⟨_, du, ?_⟩
  have key := abs_remainder_le (M := M) (s := s) (e := e) (a := fun j => a j (s * x))
    (g := fun j => cubeDeriv a j (s * x)) (b := b) s0 s1
    (by rw [he, mul_comm, norm_exp_ofReal_mul_I]) hM
    (fun j hj => hb T (s * x) j hj)
    (by
      change ‖a 0 (s * x) ^ 3‖ ≤ M ^ 3
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb T (s * x) 0 (by norm_num)) 3)
    (norm_cubeDeriv_le hM fun j hj => hb T (s * x) j hj).1
    (norm_cubeDeriv_le hM fun j hj => hb T (s * x) j hj).2.1
    (norm_cubeDeriv_le hM fun j hj => hb T (s * x) j hj).2.2.1
    (norm_cubeDeriv_le hM fun j hj => hb T (s * x) j hj).2.2.2 (hAt T (s * x))
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left key (sq_nonneg ε)).trans_eq (mul_comm _ _))
  rw [← abs_of_nonneg (sq_nonneg ε), ← abs_mul]
  congr 1
  have e3' : exp (3 * I * x) = e ^ 3 := by
    rw [he, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have nsq : (normSq v : ℂ) = v * conj v := (mul_conj v).symm
  have ce : conj e * e = 1 := by
    rw [← normSq_eq_conj_mul_self, he, mul_comm, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    simp
  have cube : (2 * (v * e).re) ^ 3
      = 2 * (v ^ 3 * e ^ 3).re + 3 * normSq v * (2 * (v * e).re) := by
    apply ofReal_injective
    push_cast
    simp only [re_eq_add_conj, nsq, map_mul, map_pow]
    linear_combination 3 * v * conj v * (v * e + conj v * conj e) * ce
  have u1 : shAnsatz ε A t x
      = s * (2 * (v * e).re) - s ^ 3 * (2 * (v ^ 3 * e ^ 3 / 64).re) := by
    have : (s : ℂ) * v * e - (s : ℂ) ^ 3 * v ^ 3 * e ^ 3 / 64
        = (s : ℂ) * (v * e) - (s ^ 3 : ℝ) * (v ^ 3 * e ^ 3 / 64) := by
      push_cast
      ring
    have v' : A (ε * t) (√ε * x) = v := by
      simp only [hv, ha, iteratedDeriv_zero, ← hs, ← hT]
    rw [shAnsatz, v', ← hs, ← he, e3', this, sub_re, re_ofReal_mul, re_ofReal_mul]
    ring
  have hv' : A (ε * t) (s * x) = v := by simp only [hv, ha, iteratedDeriv_zero, ← hT]
  have q2 : iteratedDeriv 2 (shAnsatz ε A t) x = 2 * (h 2 x).re := by rw [u0, d2]
  have q4 : iteratedDeriv 4 (shAnsatz ε A t) x = 2 * (h 4 x).re := by rw [u0, d4]
  rw [q2, q4]
  simp only [u1]
  have hv0 : A T (s * x) = v := by simp only [hv, ha, iteratedDeriv_zero]
  have hv2 : iteratedDeriv 2 (A T) (s * x) = a 2 (s * x) := by simp only [ha]
  simp only [hh, modeDeriv_two, modeDeriv_four, remainder, amplitudeDefect, cubeDeriv, e1, e3,
    e3', reCLM_apply, ← he, ← hbdef, ← hT, hv2, hv0, ← hv, Nat.reduceSub]
  have expand : ∀ α β : ℝ, (s * α - s ^ 3 * β) ^ 3 = s ^ 3 * α ^ 3 - 3 * s ^ 5 * α ^ 2 * β
      + 3 * s ^ 7 * α * β ^ 2 - s ^ 9 * β ^ 3 := fun α β => by ring
  rw [expand, cube]
  rw [s2]
  apply ofReal_injective
  push_cast
  simp only [re_eq_add_conj, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat,
    map_one, conj_ofReal, conj_I]
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring

/-- **The approximation satisfies the Swift–Hohenberg equation up to `C ε²`** if `A` solves the
equation of Newell, Whitehead and Segel and its derivatives in `X` up to the order four are
bounded by `M`; `C` depends on `M` only. -/
theorem shAnsatz_residual_le (hM : 0 ≤ M) : ∃ C, ∀ A : ℝ → ℝ → ℂ,
    IsNewellWhiteheadSegelSolution A → (∀ T, ContDiff ℝ 4 (A T)) →
    (∀ T X, ∀ j ≤ 4, ‖iteratedDeriv j (A T) X‖ ≤ M) →
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t x, ∃ d, HasDerivAt (fun τ => shAnsatz ε A τ x) d t ∧
      |d - (ε * shAnsatz ε A t x - (shAnsatz ε A t x
            + 2 * iteratedDeriv 2 (shAnsatz ε A t) x + iteratedDeriv 4 (shAnsatz ε A t) x)
          - shAnsatz ε A t x ^ 3)| ≤ C * ε ^ 2 := by
  have p3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  obtain ⟨C, hC⟩ := shAnsatz_residual_expansion (M := 5 * M + 3 * M ^ 3) (by positivity)
  refine ⟨C, fun A h hA hb ε hε t x => ?_⟩
  set At : ℝ → ℝ → ℂ := fun T X =>
    A T X + 4 * iteratedDeriv 2 (A T) X - 3 * normSq (A T X) * A T X with hAt
  have bAt : ∀ T X, ‖At T X‖ ≤ 5 * M + 3 * M ^ 3 := by
    intro T X
    have h0 : ‖A T X‖ ≤ M := by simpa using hb T X 0 (by norm_num)
    have h2 := hb T X 2 (by norm_num)
    have t2 : ‖4 * iteratedDeriv 2 (A T) X‖ ≤ 4 * M := by
      rw [norm_mul, RCLike.norm_ofNat]
      gcongr
    have t3 : ‖3 * (normSq (A T X) : ℂ) * A T X‖ ≤ 3 * M ^ 3 := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat, norm_real,
        Real.norm_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq, mul_assoc, ← pow_succ]
      gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (A T X) (4 * iteratedDeriv 2 (A T) X)]
  obtain ⟨d, hd, hle⟩ := hC A At hA
    (fun T X j hj => (hb T X j hj).trans (by linarith)) h.equation bAt ε hε t x
  refine ⟨d, hd, ?_⟩
  have z : amplitudeDefect A At (ε * t) (√ε * x) = 0 := by
    simp only [amplitudeDefect, hAt]
    ring
  simpa only [z, zero_mul, zero_re, mul_zero, sub_zero] using hle

end PhysicsMath.StatisticalMechanics.SelfOrganization
