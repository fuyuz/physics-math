module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Supersymmetric quantum mechanics on the line

For a function `W`, the superpotential, let `A = d/dx + W` and `A† = -d/dx + W`. Then
`H₋ = A† A = -d² + W² - W'` and `H₊ = A A† = -d² + W² + W'`. The operator `A` maps solutions of
`H₋ ψ = E ψ` to solutions of `H₊ φ = E φ` and `A†` maps them back. A state of zero energy,
`A ψ = 0`, is `e^(-∫W)`; whether it is normalizable depends only on the signs of `W` far away.
Units are `ħ² / 2m = 1`.

## Physical assumptions
The time-independent Schrödinger equation with the potential `W² ∓ W'`, an input that describes the
system.

## Main definitions
- `lowerOp W ψ = ψ' + W ψ`, `raiseOp W ψ = -ψ' + W ψ`
- `SolvesMinus W E ψ`, `SolvesPlus W E ψ`
- `zeroMode W x = e^(-∫₀ˣ W)`

## Main results
- `raise_lowerOp`: `A† A ψ = E ψ` for a solution of `H₋ ψ = E ψ`
- `SolvesMinus.lowerOp`, `SolvesPlus.raiseOp`: the two spectra are related
- `integral_lowerOp_sq`: `‖A ψ‖² = E ‖ψ‖²`
- `solvesMinus_zeroMode`, `integrable_zeroMode_sq`: **unbroken supersymmetry** if `W → a > 0` at
  `+∞` and `W → b < 0` at `-∞`
- `eq_zero_of_solvesPlus`: for `a > 0` and `b ≠ 0`, `H₊` has no normalizable state of zero energy
- `eq_zero_of_same_sign`: if `W` has the same sign at both ends neither `H₊` nor `H₋` has one:
  supersymmetry is broken

## Not covered
The self-adjoint operators on the Hilbert space and the completeness of their spectra. Potentials
whose superpotential does not have limits.

## References
- E. Witten, *Dynamical breaking of supersymmetry*, Nucl. Phys. B **188**, 513 (1981),
  doi 10.1016/0550-3213(81)90006-7
- F. Cooper, A. Khare, U. Sukhatme, *Supersymmetry and quantum mechanics*, Phys. Rep. **251**, 267
  (1995), doi 10.1016/0370-1573(94)00080-M
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumMechanics.Supersymmetry

open MeasureTheory Filter Real Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ℝ → ℝ} {E : ℝ}

/-- `A ψ = ψ' + W ψ`. -/
def lowerOp (W : ℝ → ℝ) (ψ : ℝ → F) (x : ℝ) : F := deriv ψ x + W x • ψ x

/-- `A† ψ = -ψ' + W ψ`. -/
def raiseOp (W : ℝ → ℝ) (ψ : ℝ → F) (x : ℝ) : F := -deriv ψ x + W x • ψ x

/-- `ψ` solves `H₋ ψ = -ψ'' + (W² - W') ψ = E ψ`. -/
structure SolvesMinus (W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → F) : Prop where
  diff : Differentiable ℝ ψ
  diff_deriv : Differentiable ℝ (deriv ψ)
  eq : ∀ x, -deriv (deriv ψ) x + (W x ^ 2 - deriv W x) • ψ x = E • ψ x

/-- `ψ` solves `H₊ ψ = -ψ'' + (W² + W') ψ = E ψ`. -/
structure SolvesPlus (W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → F) : Prop where
  diff : Differentiable ℝ ψ
  diff_deriv : Differentiable ℝ (deriv ψ)
  eq : ∀ x, -deriv (deriv ψ) x + (W x ^ 2 + deriv W x) • ψ x = E • ψ x

/-- `H₊` of `W` is `H₋` of `-W`. -/
theorem solvesPlus_iff_solvesMinus_neg {ψ : ℝ → F} :
    SolvesPlus W E ψ ↔ SolvesMinus (-W) E ψ := by
  have e : ∀ x, (-W) x ^ 2 - deriv (-W) x = W x ^ 2 + deriv W x := fun x => by
    rw [deriv.neg, Pi.neg_apply, neg_sq, sub_neg_eq_add]
  exact ⟨fun h => ⟨h.diff, h.diff_deriv, fun x => e x ▸ h.eq x⟩,
    fun h => ⟨h.diff, h.diff_deriv, fun x => e x ▸ h.eq x⟩⟩

theorem raiseOp_eq_neg_lowerOp (W : ℝ → ℝ) (ψ : ℝ → F) :
    raiseOp W ψ = -lowerOp (-W) ψ := by
  funext x
  rw [raiseOp, Pi.neg_apply, lowerOp, Pi.neg_apply, neg_smul, neg_add, neg_neg]

namespace SolvesMinus

variable {ψ : ℝ → F}

private theorem second (h : SolvesMinus W E ψ) (x : ℝ) :
    deriv (deriv ψ) x = (W x ^ 2 - deriv W x - E) • ψ x := by
  have := h.eq x
  rw [neg_add_eq_iff_eq_add] at this
  rw [sub_smul (W x ^ 2 - deriv W x), this, add_sub_cancel_right]

/-- The derivative of `A ψ` is `(W² - E) ψ + W ψ'`. -/
theorem hasDerivAt_lowerOp (h : SolvesMinus W E ψ) (hW : Differentiable ℝ W) (x : ℝ) :
    HasDerivAt (Supersymmetry.lowerOp W ψ) ((W x ^ 2 - E) • ψ x + W x • deriv ψ x) x := by
  refine ((h.diff_deriv x).hasDerivAt.add
    ((hW x).hasDerivAt.smul (h.diff x).hasDerivAt)).congr_deriv ?_
  rw [h.second x, add_left_comm, add_comm (W x • deriv ψ x), ← add_smul]
  congr 2
  ring

/-- **`A†A ψ = E ψ`.** -/
theorem raise_lowerOp (h : SolvesMinus W E ψ) (hW : Differentiable ℝ W) :
    raiseOp W (Supersymmetry.lowerOp W ψ) = E • ψ := by
  funext x
  rw [raiseOp, (h.hasDerivAt_lowerOp hW x).deriv, Supersymmetry.lowerOp, Pi.smul_apply,
    smul_add, smul_smul, ← sq, sub_smul]
  abel

/-- **`A` maps solutions of `H₋ ψ = E ψ` to solutions of `H₊ φ = E φ`.** -/
theorem lowerOp (h : SolvesMinus W E ψ) (hW : Differentiable ℝ W) :
    SolvesPlus W E (Supersymmetry.lowerOp W ψ) := by
  have d1 := h.hasDerivAt_lowerOp hW
  have e1 : deriv (Supersymmetry.lowerOp W ψ)
      = fun x => (W x ^ 2 - E) • ψ x + W x • deriv ψ x := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (deriv (Supersymmetry.lowerOp W ψ))
      ((W x ^ 2 - E) • deriv ψ x + (2 * W x * deriv W x) • ψ x
        + (W x • deriv (deriv ψ) x + deriv W x • deriv ψ x)) x := fun x => by
    rw [e1]
    have a : HasDerivAt (fun x => W x ^ 2 - E) (2 * W x * deriv W x) x := by
      refine (((hW x).hasDerivAt.pow 2).sub_const E).congr_deriv ?_
      rw [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one]
    exact (a.smul (h.diff x).hasDerivAt).add ((hW x).hasDerivAt.smul (h.diff_deriv x).hasDerivAt)
  refine ⟨fun x => (d1 x).differentiableAt, fun x => (d2 x).differentiableAt, fun x => ?_⟩
  rw [(d2 x).deriv, h.second x, Supersymmetry.lowerOp]
  module

end SolvesMinus

/-- **`A†` maps solutions of `H₊ φ = E φ` back to solutions of `H₋ ψ = E ψ`.** -/
theorem SolvesPlus.raiseOp {φ : ℝ → F} (h : SolvesPlus W E φ) (hW : Differentiable ℝ W) :
    SolvesMinus W E (Supersymmetry.raiseOp W φ) := by
  have m := (solvesPlus_iff_solvesMinus_neg.1 h).lowerOp hW.neg
  rw [solvesPlus_iff_solvesMinus_neg, neg_neg] at m
  rw [raiseOp_eq_neg_lowerOp]
  have e1 : deriv (-Supersymmetry.lowerOp (-W) φ) = -deriv (Supersymmetry.lowerOp (-W) φ) :=
    funext fun x => deriv.neg
  refine ⟨m.diff.neg, e1 ▸ m.diff_deriv.neg, fun x => ?_⟩
  rw [e1, deriv.neg, Pi.neg_apply, neg_neg, smul_neg]
  have := congrArg Neg.neg (m.eq x)
  rw [neg_add, neg_neg] at this
  rw [smul_neg E]
  exact this

/-! ### Norms -/

/-- **`‖A ψ‖² = E ‖ψ‖²`** for a solution of `H₋ ψ = E ψ` with `ψ` and `A ψ` square integrable. -/
theorem integral_lowerOp_sq {ψ : ℝ → ℝ} (h : SolvesMinus W E ψ) (hW : Differentiable ℝ W)
    (h1 : MemLp ψ 2) (h2 : MemLp (lowerOp W ψ) 2) :
    ∫ x, lowerOp W ψ x ^ 2 = E * ∫ x, ψ x ^ 2 := by
  have d : ∀ x, HasDerivAt (fun x => ψ x * lowerOp W ψ x)
      (lowerOp W ψ x ^ 2 - E * ψ x ^ 2) x := fun x => by
    refine ((h.diff x).hasDerivAt.mul (h.hasDerivAt_lowerOp hW x)).congr_deriv ?_
    simp only [lowerOp, smul_eq_mul]
    ring
  have i := h2.integrable_sq.sub (h1.integrable_sq.const_mul E)
  have := integral_eq_zero_of_hasDerivAt_of_integrable d i (h1.integrable_mul h2)
  rw [integral_sub h2.integrable_sq (h1.integrable_sq.const_mul E), integral_const_mul,
    sub_eq_zero] at this
  exact this

/-! ### The state of zero energy -/

/-- `e^(-∫₀ˣ W)`, the solution of `A ψ = 0`. -/
def zeroMode (W : ℝ → ℝ) (x : ℝ) : ℝ := exp (-∫ t in (0 : ℝ)..x, W t)

theorem zeroMode_pos (W : ℝ → ℝ) (x : ℝ) : 0 < zeroMode W x := exp_pos _

theorem hasDerivAt_zeroMode (hW : Continuous W) (x : ℝ) :
    HasDerivAt (zeroMode W) (-W x * zeroMode W x) x :=
  (hW.integral_hasStrictDerivAt 0 x).hasDerivAt.neg.exp.congr_deriv (mul_comm _ _)

theorem lowerOp_zeroMode (hW : Continuous W) : lowerOp W (zeroMode W) = 0 := by
  funext x
  rw [lowerOp, (hasDerivAt_zeroMode hW x).deriv, smul_eq_mul, Pi.zero_apply]
  ring

theorem solvesMinus_zeroMode (hW : Differentiable ℝ W) : SolvesMinus W 0 (zeroMode W) := by
  have d1 := hasDerivAt_zeroMode hW.continuous
  have e1 : deriv (zeroMode W) = fun x => -W x * zeroMode W x := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (deriv (zeroMode W))
      ((W x ^ 2 - deriv W x) * zeroMode W x) x := fun x => by
    rw [e1]
    refine ((hW x).hasDerivAt.neg.mul (d1 x)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine ⟨fun x => (d1 x).differentiableAt, fun x => (d2 x).differentiableAt, fun x => ?_⟩
  rw [(d2 x).deriv, smul_eq_mul, smul_eq_mul]
  ring

/-- If `W → a > 0` at `+∞` then `e^(-∫W)` decays exponentially there. -/
private theorem eventually_zeroMode_le (hW : Continuous W) {a : ℝ} (ha : 0 < a)
    (h : Tendsto W atTop (𝓝 a)) :
    ∃ C N, ∀ x, N ≤ x → zeroMode W x ≤ C * exp (-(a / 2) * x) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_const_le (half_lt_self ha))
  refine ⟨zeroMode W N * exp (a / 2 * N), N, fun x hx => ?_⟩
  have split := intervalIntegral.integral_add_adjacent_intervals
    (hW.intervalIntegrable (μ := volume) 0 N) (hW.intervalIntegrable N x)
  have low : a / 2 * (x - N) ≤ ∫ t in N..x, W t := by
    have := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (μ := volume))
      (hW.intervalIntegrable N x) fun t ht => hN t ht.1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  rw [zeroMode, zeroMode, ← exp_add, ← exp_add, exp_le_exp, ← split]
  linear_combination low

private theorem integrableOn_Ioi_zeroMode_sq (hW : Continuous W) {a : ℝ} (ha : 0 < a)
    (h : Tendsto W atTop (𝓝 a)) : ∃ N, IntegrableOn (fun x => zeroMode W x ^ 2) (Ioi N) := by
  obtain ⟨C, N, hC⟩ := eventually_zeroMode_le hW ha h
  refine ⟨N, ((exp_neg_integrableOn_Ioi N ha).const_mul (C ^ 2)).mono'
    ((continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_zeroMode hW x).continuousAt).pow 2).aestronglyMeasurable ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have := pow_le_pow_left₀ (zeroMode_pos W x).le (hC x (le_of_lt hx)) 2
  rw [norm_of_nonneg (sq_nonneg _)]
  refine this.trans_eq ?_
  rw [mul_pow, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

private theorem tendsto_zeroMode_atTop (hW : Continuous W) {a : ℝ} (ha : 0 < a)
    (h : Tendsto W atTop (𝓝 a)) : Tendsto (zeroMode W) atTop (𝓝 0) := by
  obtain ⟨C, N, hC⟩ := eventually_zeroMode_le hW ha h
  have e : Tendsto (fun x => C * exp (-(a / 2) * x)) atTop (𝓝 (C * 0)) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos (half_pos ha)))).const_mul C
  rw [mul_zero] at e
  exact squeeze_zero' (Eventually.of_forall fun x => (zeroMode_pos W x).le)
    (eventually_atTop.2 ⟨N, hC⟩) e

/-- Reflection `x ↦ -x` turns `-W(-x)` into `W`. -/
private theorem zeroMode_reflect (W : ℝ → ℝ) (x : ℝ) :
    zeroMode (fun t => -W (-t)) x = zeroMode W (-x) := by
  rw [zeroMode, zeroMode, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
    neg_zero, intervalIntegral.integral_symm (-x), neg_neg]

/-- **Unbroken supersymmetry**: if `W → a > 0` at `+∞` and `W → b < 0` at `-∞`, the state of zero
energy of `H₋` is normalizable. -/
theorem integrable_zeroMode_sq (hW : Continuous W) {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (h1 : Tendsto W atTop (𝓝 a)) (h2 : Tendsto W atBot (𝓝 b)) :
    MemLp (zeroMode W) 2 := by
  have cont : Continuous (zeroMode W) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_zeroMode hW x).continuousAt
  rw [memLp_two_iff_integrable_sq cont.aestronglyMeasurable]
  obtain ⟨N, hN⟩ := integrableOn_Ioi_zeroMode_sq hW ha h1
  obtain ⟨M, hM⟩ := integrableOn_Ioi_zeroMode_sq (W := fun t => -W (-t)) (by fun_prop)
    (neg_pos.2 hb) (h2.comp tendsto_neg_atTop_atBot).neg
  have left : IntegrableOn (fun x => zeroMode W x ^ 2) (Iio (-M)) := by
    have := hM.comp_neg
    simp only [zeroMode_reflect, neg_neg, neg_Ioi] at this
    exact this
  have mid : IntegrableOn (fun x => zeroMode W x ^ 2) (Icc (-M) N) :=
    (cont.pow 2).continuousOn.integrableOn_Icc
  rw [← integrableOn_univ]
  refine ((left.union mid).union hN).mono_set fun x _ => ?_
  rcases lt_or_ge x (-M) with h | h
  · exact Or.inl (Or.inl h)
  rcases le_or_gt x N with h' | h'
  · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inr h'

/-! ### No state of zero energy for `H₊` -/

/-- A function that is square integrable near `+∞` cannot tend to `+∞` or `-∞` there. -/
private theorem not_integrableOn_of_one_le {φ : ℝ → ℝ} {N : ℝ}
    (h : ∀ᶠ x in atTop, 1 ≤ φ x ^ 2) : ¬IntegrableOn (fun x => φ x ^ 2) (Ioi N) := by
  intro hi
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi (max M N)) := by
    refine (hi.mono_set (Ioi_subset_Ioi (le_max_right _ _))).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_one]
    exact hM x ((le_max_left _ _).trans (le_of_lt hx))
  rw [integrableOn_const_iff] at this
  simp at this

/-- The quotient of a solution of `H₊ φ = 0` by the zero mode: `(φ e^(-∫W))' = -C e^(-2∫W)`. -/
private theorem exists_hasDerivAt_mul_zeroMode (hW : Differentiable ℝ W) {φ : ℝ → ℝ}
    (h : SolvesPlus W 0 φ) :
    ∃ C : ℝ, ∀ x, HasDerivAt (fun x => φ x * zeroMode W x) (-C * zeroMode W x ^ 2) x := by
  have d0 := hasDerivAt_zeroMode hW.continuous
  have hχ := h.raiseOp hW
  -- `A†φ` is annihilated by `A`
  have ann : lowerOp W (raiseOp W φ) = 0 := by
    have m := solvesPlus_iff_solvesMinus_neg.1 h
    have := m.raise_lowerOp hW.neg
    rw [zero_smul, raiseOp_eq_neg_lowerOp, neg_neg] at this
    have e : lowerOp W (raiseOp W φ) = -lowerOp W (lowerOp (-W) φ) := by
      funext x
      rw [raiseOp_eq_neg_lowerOp, Pi.neg_apply, lowerOp, lowerOp, deriv.neg, Pi.neg_apply,
        smul_neg, neg_add]
    rw [e, this]
  -- hence `A†φ = C e^(-∫W)`
  have const : ∀ x y, raiseOp W φ x * (zeroMode W x)⁻¹ = raiseOp W φ y * (zeroMode W y)⁻¹ := by
    have d : ∀ x, HasDerivAt (fun x => raiseOp W φ x * (zeroMode W x)⁻¹) 0 x := fun x => by
      have z := congrFun ann x
      rw [lowerOp, smul_eq_mul, Pi.zero_apply] at z
      refine ((hχ.diff x).hasDerivAt.mul
        ((d0 x).inv (zeroMode_pos W x).ne')).congr_deriv ?_
      have p := (zeroMode_pos W x).ne'
      rw [eq_neg_of_add_eq_zero_left z, Pi.inv_apply]
      field_simp
      ring
    exact is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) fun x => (d x).deriv
  refine ⟨raiseOp W φ 0 * (zeroMode W 0)⁻¹, fun x => ?_⟩
  refine ((h.diff x).hasDerivAt.mul (d0 x)).congr_deriv ?_
  have p := (zeroMode_pos W x).ne'
  rw [const 0 x, raiseOp, smul_eq_mul]
  field_simp
  ring

/-- If `W → a > 0` at `+∞` then `φ e^(-∫W) → 0` there for a square integrable solution. -/
private theorem tendsto_mul_zeroMode (hW : Continuous W) {a : ℝ} (ha : 0 < a)
    (h : Tendsto W atTop (𝓝 a)) {φ : ℝ → ℝ} (hφ : MemLp φ 2) {C : ℝ}
    (d : ∀ x, HasDerivAt (fun x => φ x * zeroMode W x) (-C * zeroMode W x ^ 2) x) :
    Tendsto (fun x => φ x * zeroMode W x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := integrableOn_Ioi_zeroMode_sq hW ha h
  have lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := N) (fun x _ => d x)
    (hN.const_mul (-C))
  set L := limUnder atTop (fun x => φ x * zeroMode W x)
  suffices L = 0 by rwa [this] at lim
  by_contra hL
  refine not_integrableOn_of_one_le (N := 0) ?_ hφ.integrable_sq.integrableOn
  have small := (tendsto_zeroMode_atTop hW ha h).eventually_le_const
    (half_pos (abs_pos.2 hL))
  have big := lim.abs.eventually_const_le (half_lt_self (abs_pos.2 hL))
  filter_upwards [small, big] with x h1 h2
  rw [abs_mul, abs_of_pos (zeroMode_pos W x)] at h2
  have : 1 ≤ |φ x| := by
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (half_pos (abs_pos.2 hL))
  rw [← sq_abs]
  exact one_le_pow₀ this

private theorem zeroMode_eq_mul_exp (hW : Continuous W) (x y : ℝ) :
    zeroMode W x = zeroMode W y * exp (∫ t in x..y, W t) := by
  rw [zeroMode, zeroMode, ← exp_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hW.intervalIntegrable (μ := volume) 0 x) (hW.intervalIntegrable x y)]
  congr 1
  ring

/-- If `W → b > 0` at `-∞`, a solution with `C ≠ 0` is not square integrable there. -/
private theorem eq_zero_of_tendsto_atBot_pos (hW : Differentiable ℝ W) {b : ℝ} (hb : 0 < b)
    (h : Tendsto W atBot (𝓝 b)) {φ : ℝ → ℝ} (hφ : MemLp φ 2) {C : ℝ}
    (d : ∀ x, HasDerivAt (fun x => φ x * zeroMode W x) (-C * zeroMode W x ^ 2) x) : C = 0 := by
  by_contra hC
  have pos := zeroMode_pos W
  have cW := hW.continuous
  obtain ⟨N, hN⟩ := eventually_atBot.1 ((h.eventually_const_le (half_lt_self hb)).and
    (h.eventually_le_const (lt_add_one b)))
  -- near `-∞` the zero mode becomes large
  have grow : ∀ x ≤ N, zeroMode W N * exp (b / 2 * (N - x)) ≤ zeroMode W x := fun x hx => by
    rw [zeroMode_eq_mul_exp cW x N]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pos N).le
    have := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (μ := volume))
      (cW.intervalIntegrable x N) fun t ht => (hN t ht.2).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have top : Tendsto (zeroMode W) atBot atTop := by
    refine tendsto_atTop_mono' atBot (eventually_atBot.2 ⟨N, grow⟩) ?_
    refine (tendsto_exp_atTop.comp ?_).const_mul_atTop (pos N)
    exact (tendsto_atTop_add_const_left atBot N tendsto_neg_atBot_atTop).const_mul_atTop
      (half_pos hb)
  obtain ⟨M, hM⟩ := eventually_atBot.1 ((top.eventually_ge_atTop 1).and (eventually_le_atBot N))
  set G := fun x => C * (φ x * zeroMode W x) with hG
  have dG : ∀ x, HasDerivAt G (-(C ^ 2 * zeroMode W x ^ 2)) x := fun x =>
    ((d x).const_mul C).congr_deriv (by ring)
  have anti : ∀ s : Set ℝ, Convex ℝ s → ∀ m : ℝ, (∀ x ∈ s, m ≤ zeroMode W x) → 0 ≤ m →
      AntitoneOn (fun x => G x + C ^ 2 * m ^ 2 * x) s := by
    intro s hs m hm hm0
    have D : ∀ x, HasDerivAt (fun x => G x + C ^ 2 * m ^ 2 * x)
        (-(C ^ 2 * zeroMode W x ^ 2) + C ^ 2 * m ^ 2) x := fun x => by
      exact ((dG x).add ((hasDerivAt_id x).const_mul (C ^ 2 * m ^ 2))).congr_deriv
        (by rw [mul_one])
    refine antitoneOn_of_hasDerivWithinAt_nonpos hs
      (fun x _ => (D x).continuousAt.continuousWithinAt)
      (fun x _ => (D x).hasDerivWithinAt) fun x hx => ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 (hm x (interior_subset hx)) 2)
      (sq_nonneg C)
    linarith
  -- hence `C φ e^(-∫W)` tends to `+∞` at `-∞`
  have C2 : 0 < C ^ 2 := by positivity
  have Gtop : ∀ᶠ x in atBot, 0 ≤ G x := by
    have lin : Tendsto (fun x => G M + C ^ 2 * M + C ^ 2 * -x) atBot atTop :=
      tendsto_atTop_add_const_left atBot _ (tendsto_neg_atBot_atTop.const_mul_atTop C2)
    filter_upwards [lin.eventually_ge_atTop 0, eventually_le_atBot M] with x h1 h2
    have := anti (Iic M) (convex_Iic M) 1 (fun y hy => (hM y hy).1) zero_le_one h2
      self_mem_Iic h2
    simp only [one_pow, mul_one] at this
    linarith
  have big : ∀ᶠ x in atBot, 1 ≤ φ x ^ 2 := by
    have shift : Tendsto (fun x : ℝ => x + 1) atBot atBot :=
      tendsto_atBot_add_const_right atBot 1 tendsto_id
    have large : ∀ᶠ x in atBot, exp (b + 1) / |C| ≤ zeroMode W (x + 1) :=
      (top.comp shift).eventually_ge_atTop _
    filter_upwards [large, shift.eventually Gtop, shift.eventually (eventually_le_atBot M)]
      with x h1 h2 h3
    have hxN : x + 1 ≤ N := (hM _ h3).2
    set m := zeroMode W (x + 1) with hm
    -- on `[x, x + 1]` the zero mode is at least `m`
    have low : ∀ t ∈ Icc x (x + 1), m ≤ zeroMode W t := fun t ht => by
      rw [zeroMode_eq_mul_exp cW t (x + 1)]
      refine le_mul_of_one_le_right (pos _).le (one_le_exp ?_)
      exact intervalIntegral.integral_nonneg ht.2 fun u hu =>
        (half_pos hb).le.trans (hN u (hu.2.trans hxN)).1
    have step := anti (Icc x (x + 1)) (convex_Icc _ _) m low (pos _).le
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    -- and at `x` it is at most `m e^(b+1)`
    have up : zeroMode W x ≤ m * exp (b + 1) := by
      rw [zeroMode_eq_mul_exp cW x (x + 1)]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pos _).le
      have := intervalIntegral.integral_mono_on (show x ≤ x + 1 by linarith)
        (cW.intervalIntegrable (μ := volume) x (x + 1)) intervalIntegrable_const
        fun t ht => (hN t (ht.2.trans hxN)).2
      rwa [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at this
    have h4 : C ^ 2 * m ^ 2 ≤ G x := by linear_combination step + h2
    have h5 : |C| * m ^ 2 ≤ |φ x| * zeroMode W x := by
      have h6 : G x ≤ |C| * (|φ x| * zeroMode W x) := by
        refine (le_abs_self _).trans_eq ?_
        simp only [hG, abs_mul, abs_of_pos (pos x)]
      rw [← sq_abs C, sq, mul_assoc] at h4
      exact le_of_mul_le_mul_left (h4.trans h6) (abs_pos.2 hC)
    have h7 : 1 ≤ |φ x| := by
      have h8 : exp (b + 1) ≤ |C| * m := by rwa [div_le_iff₀' (abs_pos.2 hC)] at h1
      have h9 : m * exp (b + 1) ≤ |φ x| * (m * exp (b + 1)) :=
        calc m * exp (b + 1) ≤ m * (|C| * m) := mul_le_mul_of_nonneg_left h8 (pos _).le
          _ = |C| * m ^ 2 := by ring
          _ ≤ |φ x| * zeroMode W x := h5
          _ ≤ |φ x| * (m * exp (b + 1)) := mul_le_mul_of_nonneg_left up (abs_nonneg _)
      exact le_of_mul_le_mul_right (by rwa [one_mul])
        (mul_pos (show 0 < m from pos _) (exp_pos _))
    rw [← sq_abs]
    exact one_le_pow₀ h7
  exact not_integrableOn_of_one_le (φ := fun x => φ (-x)) (N := 0)
    (tendsto_neg_atTop_atBot.eventually big) hφ.integrable_sq.comp_neg.integrableOn

/-- **`H₊` has no normalizable state of zero energy** if `W → a > 0` at `+∞` and `W → b ≠ 0` at
`-∞`. -/
theorem eq_zero_of_solvesPlus (hW : Differentiable ℝ W) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (h1 : Tendsto W atTop (𝓝 a)) (h2 : Tendsto W atBot (𝓝 b)) {φ : ℝ → ℝ}
    (h : SolvesPlus W 0 φ) (hφ : MemLp φ 2) : φ = 0 := by
  obtain ⟨C, d⟩ := exists_hasDerivAt_mul_zeroMode hW h
  have top := tendsto_mul_zeroMode hW.continuous ha h1 hφ d
  have C0 : C = 0 := by
    rcases hb.lt_or_gt with hb | hb
    swap
    · exact eq_zero_of_tendsto_atBot_pos hW hb h2 hφ d
    -- at `-∞` the same limit, by reflection
    have bot : Tendsto (fun x => φ x * zeroMode W x) atBot (𝓝 0) := by
      have := tendsto_mul_zeroMode (W := fun t => -W (-t)) (φ := fun x => φ (-x)) (C := -C)
        (by have := hW.continuous; fun_prop) (neg_pos.2 hb)
        (h2.comp tendsto_neg_atTop_atBot).neg
        (hφ.comp_measurePreserving (Measure.measurePreserving_neg volume)) (fun x => by
          simp only [zeroMode_reflect]
          exact ((d (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring))
      refine (this.comp tendsto_neg_atBot_atTop).congr fun x => ?_
      simp only [Function.comp_apply, zeroMode_reflect, neg_neg]
    by_contra hC
    have anti : StrictAnti fun x => C * (φ x * zeroMode W x) := by
      refine strictAnti_of_hasDerivAt_neg (fun x => (d x).const_mul C) fun x => ?_
      have : 0 < C ^ 2 * zeroMode W x ^ 2 := by
        have := zeroMode_pos W x
        positivity
      linear_combination this
    have le0 := anti.antitone.le_of_tendsto (by simpa using top.const_mul C) 0
    have ge0 := anti.antitone.ge_of_tendsto (by simpa using bot.const_mul C) 0
    have le1 := anti.antitone.le_of_tendsto (by simpa using top.const_mul C) 1
    have ge1 := anti.antitone.ge_of_tendsto (by simpa using bot.const_mul C) 1
    have := anti (zero_lt_one' ℝ)
    linarith
  have const : ∀ x y, φ x * zeroMode W x = φ y * zeroMode W y :=
    is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) fun x => by
      rw [(d x).deriv, C0, neg_zero, zero_mul]
  funext x
  have : φ x * zeroMode W x = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y => const x y) top
  exact (mul_eq_zero.1 this).resolve_right (zeroMode_pos W x).ne'

/-- **Broken supersymmetry**: if `W` has the same sign far to the left and far to the right,
neither `H₊` nor `H₋` has a normalizable state of zero energy. -/
theorem eq_zero_of_same_sign (hW : Differentiable ℝ W) {a b : ℝ} (hab : 0 < a * b)
    (h1 : Tendsto W atTop (𝓝 a)) (h2 : Tendsto W atBot (𝓝 b)) {φ : ℝ → ℝ} (hφ : MemLp φ 2)
    (h : SolvesPlus W 0 φ ∨ SolvesMinus W 0 φ) : φ = 0 := by
  have plus : ∀ (V : ℝ → ℝ) (a b : ℝ), Differentiable ℝ V → 0 < a → 0 < b →
      Tendsto V atTop (𝓝 a) → Tendsto V atBot (𝓝 b) → ∀ ψ : ℝ → ℝ, MemLp ψ 2 →
      SolvesPlus V 0 ψ → ψ = 0 := fun V a b hV ha hb h1 h2 ψ hψ h =>
    eq_zero_of_solvesPlus hV ha hb.ne' h1 h2 h hψ
  have both : ∀ (V : ℝ → ℝ) (a b : ℝ), Differentiable ℝ V → 0 < a * b →
      Tendsto V atTop (𝓝 a) → Tendsto V atBot (𝓝 b) → ∀ ψ : ℝ → ℝ, MemLp ψ 2 →
      SolvesPlus V 0 ψ → ψ = 0 := by
    intro V a b hV hab h1 h2 ψ hψ h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact plus V a b hV ha hb h1 h2 ψ hψ h
    -- negative signs: reflect
    have r : SolvesPlus (fun t => -V (-t)) 0 fun x => ψ (-x) := by
      have e1 : deriv (fun x => ψ (-x)) = fun x => -deriv ψ (-x) :=
        funext fun x => deriv_comp_neg ψ x
      have e2 : ∀ x, deriv (deriv fun x => ψ (-x)) x = deriv (deriv ψ) (-x) := fun x => by
        rw [e1, deriv.fun_neg, deriv_comp_neg, neg_neg]
      have e3 : ∀ x, deriv (fun t => -V (-t)) x = deriv V (-x) := fun x => by
        rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      refine ⟨h.diff.comp differentiable_neg, ?_, fun x => ?_⟩
      · rw [e1]
        exact (h.diff_deriv.comp differentiable_neg).neg
      · rw [e2, e3, neg_sq]
        exact h.eq (-x)
    have z := plus _ (-b) (-a) (hV.comp differentiable_neg).neg (neg_pos.2 hb) (neg_pos.2 ha)
      (h2.comp tendsto_neg_atTop_atBot).neg (h1.comp tendsto_neg_atBot_atTop).neg _
      (hψ.comp_measurePreserving (Measure.measurePreserving_neg volume)) r
    funext x
    simpa using congrFun z (-x)
  rcases h with h | h
  · exact both W a b hW hab h1 h2 φ hφ h
  · refine both (-W) (-a) (-b) hW.neg (by rwa [neg_mul_neg]) h1.neg h2.neg φ hφ ?_
    rw [solvesPlus_iff_solvesMinus_neg, neg_neg]
    exact h

end PhysicsMath.QuantumMechanics.Supersymmetry
