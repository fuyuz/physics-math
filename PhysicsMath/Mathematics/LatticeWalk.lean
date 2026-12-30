module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The walk on `ℤ^d` absorbed at the origin

The equation `dy_x/dt = d⁻¹ ∑_e (y_{x+e} - y_x)` for `x ≠ 0` (the sum over the `2d` neighbours),
`dy_0/dt = 0`, on bounded functions on `ℤ^d`. It is solved by the exponential of a bounded
operator; the solutions preserve order, and they are unique because information travels at a finite
speed: a solution that vanishes initially near a site stays small there. Pure analysis; no physical
assumption is used.

## Main definitions
- `latticeStep e`: the `2d` unit vectors
- `absorbedGen f x`: the right-hand side of the equation
- `absorbedSolution d t`: the solution with `y_x(0) = 1` for `x ≠ 0` and `y_0 = 0`

## Main results
- `abs_le_of_absorbed`: the finite speed of propagation
- `hasDerivAt_absorbedSolution`, `eq_absorbedSolution`: existence and uniqueness
- `absorbedSolution_nonneg`, `absorbedSolution_le_one`, `antitoneOn_absorbedSolution`
-/

@[expose] public section

open Finset Set Filter NormedSpace
open scoped Topology ENNReal Nat

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The unit vector `±e_i`. -/
def latticeStep (e : Fin d × Bool) : Fin d → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- The `ℓ¹` distance from the origin. -/
def latticeNorm (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

theorem latticeNorm_add_step_le (x : Fin d → ℤ) (e : Fin d × Bool) :
    latticeNorm (x + latticeStep e) ≤ latticeNorm x + 1 := by
  have h : latticeNorm (latticeStep e) = 1 := by
    unfold latticeNorm latticeStep
    rw [sum_eq_single e.1]
    · cases e.2 <;> simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [← h, latticeNorm, latticeNorm, latticeNorm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

/-- `d⁻¹ ∑_e (f(x+e) - f(x))` away from the origin, `0` at the origin. -/
noncomputable def absorbedGen (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if x = 0 then 0 else (d : ℝ)⁻¹ * ∑ e : Fin d × Bool, (f (x + latticeStep e) - f x)

theorem sum_const_steps [NeZero d] (c : ℝ) :
    (d : ℝ)⁻¹ * ∑ _e : Fin d × Bool, c = 2 * c := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

private theorem abs_absorbedGen_le [NeZero d] {f : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ} {a : ℝ}
    (ha : 0 ≤ a) (hx : |f x| ≤ a) (he : ∀ e, |f (x + latticeStep e)| ≤ a) :
    |absorbedGen f x| ≤ 4 * a := by
  unfold absorbedGen
  split_ifs
  · rw [abs_zero]
    positivity
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (g := fun _ => a + a) fun e _ => (abs_sub _ _).trans (add_le_add (he e) hx)))
    (inv_nonneg.2 (Nat.cast_nonneg d))).trans_eq ?_
  rw [sum_const_steps]
  ring

/-- **The finite speed of propagation**: a bounded solution in the ball `|x| < R` that vanishes
initially in the ball `|x| ≤ R` satisfies `|y_x(t)| ≤ M (4t)^n/n!` at the distance `n` from the
boundary. -/
theorem abs_le_of_absorbed [NeZero d] {y : ℝ → (Fin d → ℤ) → ℝ} {M T : ℝ} {R : ℕ}
    (h0 : ∀ x, latticeNorm x ≤ R → y 0 x = 0) (hM : ∀ s ∈ Icc 0 T, ∀ x, |y s x| ≤ M)
    (hd : ∀ s ∈ Icc 0 T, ∀ x, latticeNorm x < R →
      HasDerivWithinAt (fun u => y u x) (absorbedGen (y s) x) (Icc 0 T) s) (n : ℕ)
    {x : Fin d → ℤ} (hx : latticeNorm x + n ≤ R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |y s x| ≤ M * (4 * s) ^ n / n ! := by
  induction n generalizing x s with
  | zero => simpa using hM s hs x
  | succ n ih =>
    have hxR : latticeNorm x < R := by omega
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM s hs x)
    have hB : ∀ u : ℝ, HasDerivAt (fun u => M * (4 * u) ^ (n + 1) / (n + 1)!)
        (4 * (M * (4 * u) ^ n / n !)) u := fun u => by
      refine ((((hasDerivAt_id u).const_mul 4).pow (n + 1)).const_mul M
        |>.div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      simp only [id, mul_one]
      push_cast
      have h1 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun u => y u x) (f' := fun u => absorbedGen (y u) x)
      (fun u hu => (hd u hu x hxR).continuousWithinAt)
      (fun u hu => (hd u (Ico_subset_Icc_self hu) x hxR).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (B := fun u => M * (4 * u) ^ (n + 1) / (n + 1)!) (by simp [h0 x hxR.le]) hB
      (fun u hu => by
        have hu' := Ico_subset_Icc_self hu
        refine abs_absorbedGen_le (div_nonneg (mul_nonneg hM0 (pow_nonneg
          (by linarith [hu'.1]) _)) (Nat.cast_nonneg _)) (ih (by omega) hu') fun e => ?_
        exact ih (by have := latticeNorm_add_step_le x e; omega) hu')
    exact h hs

/-! ### The semigroup -/

/-- The bounded functions on `ℤ^d`. -/
abbrev BoundedOnLattice (d : ℕ) := lp (fun _ : Fin d → ℤ => ℝ) ∞

/-- The bounded function `f` with `|f| ≤ C`. -/
def boundedOnLattice (f : (Fin d → ℤ) → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C) : BoundedOnLattice d :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩

@[simp]
theorem boundedOnLattice_apply (f : (Fin d → ℤ) → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C)
    (x : Fin d → ℤ) : boundedOnLattice f C h x = f x := (rfl)

theorem abs_apply_le_norm (f : BoundedOnLattice d) (x : Fin d → ℤ) : |f x| ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f x

theorem abs_positiveLattice_le [NeZero d] (f : BoundedOnLattice d) (x : Fin d → ℤ) :
    |if x = 0 then 2 * f 0 else (d : ℝ)⁻¹ * ∑ e, f (x + latticeStep e)| ≤ 2 * ‖f‖ := by
  have hd := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) d)
  split_ifs
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f _) zero_le_two
  · rw [abs_mul, abs_of_nonneg hd, ← sum_const_steps (d := d)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun e _ => abs_apply_le_norm f _)) hd

/-- The operator `f ↦ d⁻¹ ∑_e f(· + e)` away from the origin, `2 f(0)` at the origin. -/
noncomputable def positiveLatticeOp (d : ℕ) [NeZero d] :
    BoundedOnLattice d →L[ℝ] BoundedOnLattice d :=
  LinearMap.mkContinuous
    { toFun := fun f => boundedOnLattice
        (fun x => if x = 0 then 2 * f 0 else (d : ℝ)⁻¹ * ∑ e, f (x + latticeStep e))
        (2 * ‖f‖) (abs_positiveLattice_le f)
      map_add' := fun f g => by
        refine lp.ext (funext fun x => ?_)
        simp only [boundedOnLattice_apply, FunLike.coe_add, Pi.add_apply]
        split_ifs
        · ring
        · rw [sum_add_distrib, mul_add]
      map_smul' := fun c f => by
        refine lp.ext (funext fun x => ?_)
        simp only [boundedOnLattice_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs
        · ring
        · rw [← mul_sum]; ring }
    2 fun f => lp.norm_le_of_forall_le (by positivity) fun x => abs_positiveLattice_le f x

variable [NeZero d]

theorem positiveLatticeOp_apply (f : BoundedOnLattice d) (x : Fin d → ℤ) :
    positiveLatticeOp d f x
      = if x = 0 then 2 * f 0 else (d : ℝ)⁻¹ * ∑ e, f (x + latticeStep e) := (rfl)

/-- The generator of the absorbed walk as a bounded operator. -/
noncomputable def absorbedOp (d : ℕ) [NeZero d] :
    (BoundedOnLattice d) →L[ℝ] (BoundedOnLattice d) :=
  positiveLatticeOp d - algebraMap ℝ _ 2

theorem absorbedOp_apply (f : BoundedOnLattice d) (x : Fin d → ℤ) :
    absorbedOp d f x = absorbedGen f x := by
  have h : absorbedOp d f x = positiveLatticeOp d f x - 2 * f x := (rfl)
  rw [h, positiveLatticeOp_apply, absorbedGen]
  split_ifs with hx
  · rw [hx, sub_self]
  · rw [sum_sub_distrib, mul_sub, sum_const_steps]

/-- The initial value `1` away from the origin and `0` at the origin. -/
noncomputable def offOrigin (d : ℕ) : BoundedOnLattice d :=
  boundedOnLattice (fun x => if x = 0 then 0 else 1) 1 fun x => by split_ifs <;> simp

/-- **The absorbed walk**: the solution of the equation with the initial value `offOrigin`. -/
noncomputable def absorbedSolution (d : ℕ) [NeZero d] (t : ℝ) : BoundedOnLattice d :=
  exp (t • absorbedOp d) (offOrigin d)

theorem absorbedSolution_time_zero (x : Fin d → ℤ) :
    absorbedSolution d 0 x = if x = 0 then 0 else 1 := by
  have h : (0 : ℝ) • absorbedOp d = 0 := by
    refine ContinuousLinearMap.ext fun f => ?_
    change (0 : ℝ) • absorbedOp d f = 0
    exact zero_smul ℝ _
  rw [absorbedSolution, h, exp_zero]
  rfl

private theorem hasDerivAt_exp_apply (f : BoundedOnLattice d) (x : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (fun t => exp (t • absorbedOp d) f x)
      (exp (t • absorbedOp d) (absorbedOp d f) x) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (absorbedOp d) t).clm_apply
    (hasDerivAt_const t f)
  rw [map_zero, add_zero, mul_apply_eq_comp] at h
  exact (lp.evalCLM ℝ (fun _ : Fin d → ℤ => ℝ) ∞ x).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_absorbedSolution (x : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (fun t => absorbedSolution d t x) (absorbedGen (absorbedSolution d t) x) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (absorbedOp d) t).clm_apply
    (hasDerivAt_const t (offOrigin d))
  rw [map_zero, add_zero, mul_apply_eq_comp] at h
  have h' := (lp.evalCLM ℝ (fun _ : Fin d → ℤ => ℝ) ∞ x).hasFDerivAt.comp_hasDerivAt t h
  rw [← absorbedOp_apply]
  exact h'

theorem absorbedSolution_origin (t : ℝ) : absorbedSolution d t 0 = 0 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t => absorbedSolution d t 0) 0 t := fun t => by
    simpa [absorbedGen] using hasDerivAt_absorbedSolution (d := d) 0 t
  rw [is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0,
    absorbedSolution_time_zero, ite_eq_left rfl]

/-- The semigroup preserves nonnegativity. -/
theorem exp_absorbedOp_nonneg {t : ℝ} (ht : 0 ≤ t) {f : BoundedOnLattice d} (hf : ∀ x, 0 ≤ f x)
    (x : Fin d → ℤ) : 0 ≤ exp (t • absorbedOp d) f x := by
  have hpow : ∀ n x, 0 ≤ ((t • positiveLatticeOp d) ^ n) f x := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, smul_apply, smul_apply, smul_eq_mul,
        positiveLatticeOp_apply]
      refine mul_nonneg ht ?_
      split_ifs
      · exact mul_nonneg zero_le_two (ih 0)
      · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (sum_nonneg fun e _ => ih _)
  have hQ : 0 ≤ exp (t • positiveLatticeOp d) f x := by
    have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • positiveLatticeOp d)).map
      ((lp.evalCLM ℝ (fun _ : Fin d → ℤ => ℝ) ∞ x).comp
        (ContinuousLinearMap.apply ℝ (BoundedOnLattice d) f)) (ContinuousLinearMap.continuous _)
    refine h.nonneg fun n => ?_
    change 0 ≤ (n ! : ℝ)⁻¹ * ((t • positiveLatticeOp d) ^ n) f x
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hpow n x)
  have hsplit : t • absorbedOp d
      = algebraMap ℝ _ (-(2 * t)) + t • positiveLatticeOp d := by
    rw [absorbedOp, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub,
      smul_smul, neg_smul, mul_comm t 2]
    abel
  let : NormedAlgebra ℚ (BoundedOnLattice d →L[ℝ] BoundedOnLattice d) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  rw [hsplit, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm,
    mul_apply_eq_comp]
  change 0 ≤ exp (-(2 * t)) * exp (t • positiveLatticeOp d) f x
  rw [← Real.exp_eq_exp_ℝ]
  exact mul_nonneg (Real.exp_pos _).le hQ

theorem absorbedSolution_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    0 ≤ absorbedSolution d t x :=
  exp_absorbedOp_nonneg ht (fun y => by
    rw [offOrigin, boundedOnLattice_apply]
    split_ifs <;> norm_num) x

/-- The solution does not increase. -/
theorem antitoneOn_absorbedSolution (x : Fin d → ℤ) :
    AntitoneOn (fun t => absorbedSolution d t x) (Ici 0) := by
  have hle : ∀ y, 0 ≤ (-(absorbedOp d (offOrigin d))) y := fun y => by
    rw [FunLike.coe_neg, Pi.neg_apply, absorbedOp_apply, neg_nonneg,
      absorbedGen]
    split_ifs with hy
    · exact le_rfl
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg d))
      (sum_nonpos fun e _ => sub_nonpos.2 ?_)
    simp only [offOrigin, boundedOnLattice_apply, ite_eq_right hy]
    split_ifs <;> norm_num
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hasDerivAt_exp_apply (offOrigin d) x t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_exp_apply (offOrigin d) x t).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [interior_Ici] at ht
  change deriv (fun t => exp (t • absorbedOp d) (offOrigin d) x) t ≤ 0
  rw [(hasDerivAt_exp_apply (offOrigin d) x t).deriv]
  have h := exp_absorbedOp_nonneg (le_of_lt ht) hle x
  rw [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_nonneg] at h
  exact h

theorem absorbedSolution_le_one {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    absorbedSolution d t x ≤ 1 := by
  refine (antitoneOn_absorbedSolution x self_mem_Ici ht ht).trans ?_
  change absorbedSolution d 0 x ≤ 1
  rw [absorbedSolution_time_zero]
  split_ifs <;> norm_num

/-- **Uniqueness**: every bounded solution with the initial value of `absorbedSolution` is equal to
it. -/
theorem eq_absorbedSolution {y : ℝ → (Fin d → ℤ) → ℝ} {M T : ℝ}
    (h0 : ∀ x, y 0 x = if x = 0 then 0 else 1) (hM : ∀ s ∈ Icc 0 T, ∀ x, |y s x| ≤ M)
    (hd : ∀ s ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun u => y u x) (absorbedGen (y s) x) (Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : Fin d → ℤ) : y s x = absorbedSolution d s x := by
  set z : ℝ → (Fin d → ℤ) → ℝ := fun u x => y u x - absorbedSolution d u x with hz
  have hzM : ∀ u ∈ Icc 0 T, ∀ x, |z u x| ≤ M + 1 := fun u hu x => by
    refine (abs_sub _ _).trans (add_le_add (hM u hu x) ?_)
    rw [abs_of_nonneg (absorbedSolution_nonneg hu.1 x)]
    exact absorbedSolution_le_one hu.1 x
  have hzd : ∀ u ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun u => z u x) (absorbedGen (z u) x) (Icc 0 T) u := fun u hu x => by
    refine ((hd u hu x).sub (hasDerivAt_absorbedSolution x u).hasDerivWithinAt).congr_deriv ?_
    unfold absorbedGen
    split_ifs
    · rw [sub_zero]
    rw [← mul_sub, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun e _ => by simp only [hz]; ring)
  have hbound : ∀ n : ℕ, |z s x| ≤ (M + 1) * ((4 * s) ^ n / n !) := fun n => by
    rw [mul_div_assoc']
    exact abs_le_of_absorbed (R := latticeNorm x + n)
      (fun x _ => by simp only [hz, h0, absorbedSolution_time_zero, sub_self]) hzM
      (fun u hu x _ => hzd u hu x) n le_rfl hs
  have h := ge_of_tendsto' ((FloorSemiring.tendsto_pow_div_factorial_atTop (4 * s)).const_mul
    (M + 1)) hbound
  rw [mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end PhysicsMath.Mathematics
