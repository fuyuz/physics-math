module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.DecayBound
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.RadialRetraction

/-!
# Flocking: the model of Cucker and Smale

Birds `i` with positions `x_i` and velocities `v_i` adjust their velocities to each other,
`x_i' = v_i`, `v_i' = (K/N) ∑_j ψ(‖x_j - x_i‖) (v_j - v_i)`, with a weight `ψ > 0` that decreases
with the distance. The mean velocity is conserved. With the spreads `X² = ∑ ‖x_i - x̄‖²` and
`W² = ∑ ‖v_i - v̄‖²` one has `X' ≤ W` and `W' ≤ -K ψ(√2 X) W`, so `W + K ∫₀^X ψ(√2 s) ds` does not
increase. Hence if `W(0) < K ∫_{X(0)}^∞ ψ(√2 s) ds`, the flock stays together and the velocities
become equal exponentially fast. If the integral diverges, as for `ψ(r) = (1 + r²)^(-β)` with
`β ≤ 1/2`, this happens from all initial data.

## Physical assumptions
The equations of motion above; `K` and `ψ` are inputs that describe the birds.

## Main definitions
- `IsCuckerSmale K ψ x v`: a solution for the times `t ≥ 0`
- `average y`, `spread y`

## Main results
- `IsCuckerSmale.average_velocity`: the mean velocity is conserved
- `IsCuckerSmale.spread_add_integral_le`: the Lyapunov inequality
- `IsCuckerSmale.flocking`: **the theorem of Cucker and Smale**
- `IsCuckerSmale.flocking_of_le_half`: unconditional flocking for `β ≤ 1/2`
- `exists_isCuckerSmale`: solutions exist for all times if `ψ` is Lipschitz

## Not covered
The limit of many birds; the case `β > 1/2` for more than two birds (see `TwoBirds.lean`); birds
that avoid collisions.

## References
- F. Cucker, S. Smale, *Emergent Behavior in Flocks*, IEEE Trans. Autom. Control **52**, 852 (2007)
- S.-Y. Ha, J.-G. Liu, *A simple proof of the Cucker-Smale flocking dynamics and mean-field limit*,
  Commun. Math. Sci. **7**, 297 (2009)
-/

@[expose] public section

open Finset Set Filter Real MeasureTheory PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

namespace PhysicsMath.StatisticalMechanics.Flocking

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : ℝ} {ψ : ℝ → ℝ} {x v : ℝ → ι → E}

/-- The acceleration of the bird `i` in the positions `X` with the velocities `V`. -/
noncomputable def alignment (K : ℝ) (ψ : ℝ → ℝ) (X V : ι → E) (i : ι) : E :=
  (K / Fintype.card ι) • ∑ j, ψ ‖X j - X i‖ • (V j - V i)

/-- **The equations of Cucker and Smale** for the times `t ≥ 0`. -/
structure IsCuckerSmale (K : ℝ) (ψ : ℝ → ℝ) (x v : ℝ → ι → E) : Prop where
  /-- The velocity is the derivative of the position. -/
  position : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => x s i) (v t i) (Ici 0) t
  /-- Every bird aligns with the others. -/
  velocity : ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => v s i) (alignment K ψ (x t) (v t) i) (Ici 0) t

/-- The mean of the vectors `y i`. -/
noncomputable def average (y : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, y i

/-- The spread of the vectors `y i` around their mean: the root of the sum of the squared
distances to it. -/
noncomputable def spread (y : ι → E) : ℝ := √(∑ i, ‖y i - average y‖ ^ 2)

theorem spread_nonneg (y : ι → E) : 0 ≤ spread y := sqrt_nonneg _

theorem sq_spread (y : ι → E) : spread y ^ 2 = ∑ i, ‖y i - average y‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_sub_average (y : ι → E) : ∑ i, (y i - average y) = 0 := by
  cases isEmpty_or_nonempty ι
  · simp
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, average, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ h, one_smul, sub_self]

/-- Two birds are at most `√2` times the spread apart. -/
theorem norm_sub_le_spread (y : ι → E) (i j : ι) : ‖y j - y i‖ ≤ √2 * spread y := by
  classical
  rcases eq_or_ne i j with rfl | h
  · rw [sub_self, norm_zero]
    exact mul_nonneg (sqrt_nonneg 2) (spread_nonneg y)
  have h2 : ‖y j - average y‖ ^ 2 + ‖y i - average y‖ ^ 2 ≤ spread y ^ 2 := by
    rw [sq_spread, ← sum_pair (f := fun k => ‖y k - average y‖ ^ 2) h.symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : ‖y j - y i‖ ≤ ‖y j - average y‖ + ‖y i - average y‖ := by
    have := norm_sub_le (y j - average y) (y i - average y)
    rwa [sub_sub_sub_cancel_right] at this
  refine h3.trans ?_
  have h4 : 0 ≤ √2 * spread y := mul_nonneg (sqrt_nonneg _) (spread_nonneg _)
  refine (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h4).1 ?_
  rw [mul_pow, sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (‖y j - average y‖ - ‖y i - average y‖)]

/-- The sum over all pairs of an antisymmetric quantity vanishes. -/
private theorem sum_sum_antisymm {M : Type*} [AddCommGroup M] [Module ℝ M] (F : ι → ι → M)
    (h : ∀ i j, F j i = -F i j) : ∑ i, ∑ j, F i j = 0 := by
  have h1 : ∑ i, ∑ j, F i j = -∑ i, ∑ j, F i j := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  have h2 : (2 : ℝ) • ∑ i, ∑ j, F i j = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem sum_alignment (K : ℝ) (ψ : ℝ → ℝ) (X V : ι → E) : ∑ i, alignment K ψ X V i = 0 := by
  unfold alignment
  rw [← smul_sum, sum_sum_antisymm, smul_zero]
  intro i j
  rw [norm_sub_rev, ← smul_neg, neg_sub]

/-- Testing the accelerations with the velocities relative to any common velocity gives the
dissipation. -/
private theorem sum_inner_alignment (K : ℝ) (ψ : ℝ → ℝ) (X V : ι → E) (c : E) :
    ∑ i, ⟪V i - c, alignment K ψ X V i⟫
      = -(K / Fintype.card ι / 2) * ∑ i, ∑ j, ψ ‖X j - X i‖ * ‖V j - V i‖ ^ 2 := by
  have h0 : ∑ i, ⟪c, alignment K ψ X V i⟫ = 0 := by
    rw [← inner_sum, sum_alignment, inner_zero_right]
  simp only [inner_sub_left, sum_sub_distrib, h0, sub_zero]
  have h1 : ∑ i, ⟪V i, alignment K ψ X V i⟫
      = K / Fintype.card ι * ∑ i, ∑ j, ψ ‖X j - X i‖ * ⟪V i, V j - V i⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [alignment, inner_smul_right, inner_sum]
  have h2 : ∑ i, ∑ j, (ψ ‖X j - X i‖ * ⟪V i, V j - V i⟫
      + ψ ‖X j - X i‖ * ‖V j - V i‖ ^ 2 / 2) = 0 := by
    refine sum_sum_antisymm (M := ℝ) _ fun i j => ?_
    rw [norm_sub_rev (X i), norm_sub_rev (V i), ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (V i) (V j)]
    ring
  simp only [sum_add_distrib, ← sum_div] at h2
  rw [h1, eq_neg_of_add_eq_zero_left h2]
  ring

/-- The sum of all squared differences is `2N` times the squared spread. -/
private theorem sum_sum_norm_sub_sq (V : ι → E) :
    ∑ i, ∑ j, ‖V j - V i‖ ^ 2 = 2 * Fintype.card ι * spread V ^ 2 := by
  have e : ∀ i j, ‖V j - V i‖ ^ 2 = ‖V j - average V‖ ^ 2 + ‖V i - average V‖ ^ 2
      - 2 * ⟪V j - average V, V i - average V⟫ := fun i j => by
    rw [← sub_sub_sub_cancel_right (V j) (V i) (average V), norm_sub_sq_real]
    ring
  have h0 : ∑ i, ∑ j, ⟪V j - average V, V i - average V⟫ = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_inner, sum_sub_average, inner_zero_left]
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ,
    nsmul_eq_mul, sq_spread]
  ring

namespace IsCuckerSmale

variable (h : IsCuckerSmale K ψ x v)
include h

/-- **The mean velocity is conserved.** -/
theorem average_velocity {t : ℝ} (ht : 0 ≤ t) : average (v t) = average (v 0) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => ∑ i, v u i) 0 (Ici 0) s := fun s hs => by
    rw [← sum_alignment K ψ (x s) (v s)]
    exact HasDerivWithinAt.fun_sum fun i _ => h.velocity s hs i
  have := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun u => ∑ i, v u i)
    (fun s hs => ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
  simp only [average, this]

private theorem hasDerivWithinAt_average_position {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => average (x s)) (average (v 0)) (Ici 0) t := by
  rw [← h.average_velocity ht]
  exact (HasDerivWithinAt.fun_sum fun i _ => h.position t ht i).const_smul _

/-- `W²` decreases at the rate of the dissipation. -/
theorem hasDerivWithinAt_sq_spread_velocity {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => spread (v s) ^ 2)
      (-(K / Fintype.card ι) * ∑ i, ∑ j, ψ ‖x t j - x t i‖ * ‖v t j - v t i‖ ^ 2)
      (Ici 0) t := by
  have hd : HasDerivWithinAt (fun s => ∑ i, ‖v s i - average (v 0)‖ ^ 2)
      (∑ i, 2 * ⟪v t i - average (v 0), alignment K ψ (x t) (v t) i⟫) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun i _ => ((h.velocity t ht i).sub_const _).norm_sq
  rw [← mul_sum, sum_inner_alignment] at hd
  refine (hd.congr_of_mem (fun s hs => ?_) ht).congr_deriv (by ring)
  rw [sq_spread, h.average_velocity hs]

private theorem hasDerivWithinAt_sq_spread_position {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => spread (x s) ^ 2)
      (∑ i, 2 * ⟪x t i - average (x t), v t i - average (v t)⟫) (Ici 0) t := by
  simp only [sq_spread, h.average_velocity ht]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    ((h.position t ht i).sub (h.hasDerivWithinAt_average_position ht)).norm_sq

omit h in
/-- `(W²)' ≤ -2Kψ(√2 X) W²`. -/
theorem dissipation_le (hK : 0 ≤ K) (hψ : AntitoneOn ψ (Ici 0)) (t : ℝ) :
    -(K / Fintype.card ι) * ∑ i, ∑ j, ψ ‖x t j - x t i‖ * ‖v t j - v t i‖ ^ 2
      ≤ -(2 * K * ψ (√2 * spread (x t))) * spread (v t) ^ 2 := by
  set m := ψ (√2 * spread (x t)) with hm
  cases isEmpty_or_nonempty ι
  · simp [spread]
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hle : m * ∑ i, ∑ j, ‖v t j - v t i‖ ^ 2
      ≤ ∑ i, ∑ j, ψ ‖x t j - x t i‖ * ‖v t j - v t i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hb := norm_sub_le_spread (x t) i j
    exact hψ (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 ((norm_nonneg _).trans hb)) hb
  rw [sum_sum_norm_sub_sq] at hle
  have := mul_le_mul_of_nonneg_left hle (div_nonneg hK hc.le)
  have e : K / Fintype.card ι * (m * (2 * Fintype.card ι * spread (v t) ^ 2))
      = 2 * K * m * spread (v t) ^ 2 := by
    field_simp
  rw [e] at this
  linarith

/-- The derivative of `√(W² + ε²) + K Ψ(√(X² + ε²)) - K ψ(0) ε t` is not positive. -/
private theorem exists_hasDerivWithinAt_regularized (hK : 0 ≤ K) (hψ0 : ∀ r, 0 ≤ ψ r)
    (hψ : AntitoneOn ψ (Ici 0)) {Ψ : ℝ → ℝ} (hΨd : ∀ r, HasDerivAt Ψ (ψ (√2 * r)) r) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    ∃ d ≤ 0, HasDerivWithinAt (fun u => √(spread (v u) ^ 2 + ε ^ 2)
      + K * Ψ (√(spread (x u) ^ 2 + ε ^ 2)) - K * ψ 0 * ε * u) d (Ici 0) s := by
  have pos : ∀ y : ℝ, 0 < y ^ 2 + ε ^ 2 := fun y =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)
  set W := spread (v s) with hW
  set X := spread (x s) with hX
  set We := √(W ^ 2 + ε ^ 2) with hWe
  set Xe := √(X ^ 2 + ε ^ 2) with hXe
  have dv := ((h.hasDerivWithinAt_sq_spread_velocity hs).add_const (ε ^ 2)).sqrt (pos _).ne'
  have dx := ((h.hasDerivWithinAt_sq_spread_position hs).add_const (ε ^ 2)).sqrt (pos _).ne'
  have dΨ := (hΨd Xe).comp_hasDerivWithinAt s dx
  refine ⟨_, ?_, (dv.add (dΨ.const_mul K)).sub
    (((hasDerivAt_id s).const_mul (K * ψ 0 * ε)).hasDerivWithinAt)⟩
  have hWe0 : 0 < We := sqrt_pos.2 (pos _)
  have hXe0 : 0 < Xe := sqrt_pos.2 (pos _)
  have hW0 : 0 ≤ W := spread_nonneg _
  have hX0 : 0 ≤ X := spread_nonneg _
  have hWWe : W ≤ We := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hXXe : X ≤ Xe := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hWe_le : We ≤ W + ε := by
    rw [hWe, sqrt_le_left (add_nonneg hW0 hε.le)]
    nlinarith [mul_nonneg hW0 hε.le]
  set m := ψ (√2 * X) with hm
  have hm0 : 0 ≤ m := hψ0 _
  have hmψ : m ≤ ψ 0 := hψ self_mem_Ici (mem_Ici.2 (mul_nonneg (sqrt_nonneg _) hX0))
    (mul_nonneg (sqrt_nonneg _) hX0)
  -- `W'_ε ≤ -K m W² / W_ε`
  have b1 : -(K / Fintype.card ι) * (∑ i, ∑ j, ψ ‖x s j - x s i‖ * ‖v s j - v s i‖ ^ 2)
      / (2 * We) ≤ -(K * m * (W ^ 2 / We)) := by
    rw [div_le_iff₀ (mul_pos two_pos hWe0)]
    refine (dissipation_le (x := x) (v := v) hK hψ s).trans_eq ?_
    rw [← hW, ← hX, ← hm]
    field_simp
  -- `X'_ε ≤ W X / X_ε`
  have b2 : (∑ i, 2 * ⟪x s i - average (x s), v s i - average (v s)⟫) / (2 * Xe)
      ≤ W * (X / Xe) := by
    rw [div_le_iff₀ (mul_pos two_pos hXe0)]
    have cs : ∑ i, ⟪x s i - average (x s), v s i - average (v s)⟫ ≤ X * W := by
      refine (sum_le_sum fun i _ => real_inner_le_norm _ _).trans ?_
      exact sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖x s i - average (x s)‖)
        (fun i => ‖v s i - average (v s)‖)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left cs zero_le_two).trans_eq ?_
    field_simp
  have b3 : ψ (√2 * Xe) ≤ m :=
    hψ (mem_Ici.2 (mul_nonneg (sqrt_nonneg _) hX0))
      (mem_Ici.2 (mul_nonneg (sqrt_nonneg _) hXe0.le))
      (mul_le_mul_of_nonneg_left hXXe (sqrt_nonneg _))
  have b4 : W - W ^ 2 / We ≤ ε := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hWe0]
    nlinarith [mul_le_mul_of_nonneg_left hWe_le hW0, mul_le_mul_of_nonneg_left hWWe hε.le]
  have b5 : W * (X / Xe) ≤ W :=
    mul_le_of_le_one_right hW0 ((div_le_one hXe0).2 hXXe)
  have b6 : ψ (√2 * Xe) * ((∑ i, 2 * ⟪x s i - average (x s), v s i - average (v s)⟫)
      / (2 * Xe)) ≤ m * W :=
    (mul_le_mul_of_nonneg_left (b2.trans b5) (hψ0 _)).trans
      (mul_le_mul_of_nonneg_right b3 hW0)
  have b7 : K * (m * (W - W ^ 2 / We)) ≤ K * (ψ 0 * ε) :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b4 hm0).trans
      (mul_le_mul_of_nonneg_right hmψ hε.le)) hK
  have b8 := mul_le_mul_of_nonneg_left b6 hK
  linarith

/-- **The Lyapunov inequality** `W(t) + K ∫₀^X(t) ψ(√2 s) ds ≤ W(0) + K ∫₀^X(0) ψ(√2 s) ds`. -/
theorem spread_add_integral_le (hK : 0 ≤ K) (hψc : Continuous ψ) (hψ0 : ∀ r, 0 ≤ ψ r)
    (hψ : AntitoneOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    spread (v t) + K * (∫ s in (0 : ℝ)..spread (x t), ψ (√2 * s))
      ≤ spread (v 0) + K * ∫ s in (0 : ℝ)..spread (x 0), ψ (√2 * s) := by
  set Ψ : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, ψ (√2 * s) with hΨ
  have hφ : Continuous fun s => ψ (√2 * s) := hψc.comp (continuous_const.mul continuous_id)
  have hΨd : ∀ r, HasDerivAt Ψ (ψ (√2 * r)) r := fun r =>
    (hφ.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun r => (hΨd r).continuousAt
  change spread (v t) + K * Ψ (spread (x t)) ≤ spread (v 0) + K * Ψ (spread (x 0))
  -- regularize the square roots, so that zeros of the spreads do no harm
  have key : ∀ ε : ℝ, 0 < ε →
      √(spread (v t) ^ 2 + ε ^ 2) + K * Ψ (√(spread (x t) ^ 2 + ε ^ 2))
        ≤ √(spread (v 0) ^ 2 + ε ^ 2) + K * Ψ (√(spread (x 0) ^ 2 + ε ^ 2))
          + K * ψ 0 * ε * t := by
    intro ε hε
    set L : ℝ → ℝ := fun s => √(spread (v s) ^ 2 + ε ^ 2)
      + K * Ψ (√(spread (x s) ^ 2 + ε ^ 2)) - K * ψ 0 * ε * s with hL
    have hd : ∀ s ∈ Ici (0 : ℝ), ∃ d ≤ 0, HasDerivWithinAt L d (Ici 0) s := fun s hs =>
      h.exists_hasDerivWithinAt_regularized hK hψ0 hψ hΨd hε hs
    have anti : AntitoneOn L (Ici 0) := by
      choose! d hd0 hd' using hd
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici 0)
        (fun s hs => (hd' s hs).continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
      · exact (hd' s (interior_subset hs)).mono interior_subset
      · exact hd0 s (interior_subset hs)
    have := anti self_mem_Ici ht ht
    simp only [hL, mul_zero, sub_zero] at this
    linarith
  -- now remove the regularization
  have lim : ∀ y : ℝ, 0 ≤ y → Tendsto (fun ε : ℝ => √(y ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 y) := by
    intro y hy
    have : Continuous fun ε : ℝ => √(y ^ 2 + ε ^ 2) := by fun_prop
    have := this.tendsto 0
    simp only [zero_pow two_ne_zero, add_zero, sqrt_sq hy] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lhs : Tendsto (fun ε => √(spread (v t) ^ 2 + ε ^ 2)
      + K * Ψ (√(spread (x t) ^ 2 + ε ^ 2))) (𝓝[>] 0)
      (𝓝 (spread (v t) + K * Ψ (spread (x t)))) :=
    (lim _ (spread_nonneg _)).add (((hΨc.tendsto _).comp (lim _ (spread_nonneg _))).const_mul K)
  have rhs : Tendsto (fun ε => √(spread (v 0) ^ 2 + ε ^ 2)
      + K * Ψ (√(spread (x 0) ^ 2 + ε ^ 2)) + K * ψ 0 * ε * t) (𝓝[>] 0)
      (𝓝 (spread (v 0) + K * Ψ (spread (x 0)) + K * ψ 0 * 0 * t)) :=
    ((lim _ (spread_nonneg _)).add (((hΨc.tendsto _).comp (lim _ (spread_nonneg _))).const_mul
      K)).add (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (K * ψ 0)).mul_const t)
  rw [mul_zero, zero_mul, add_zero] at rhs
  exact le_of_tendsto_of_tendsto lhs rhs (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

/-- **The theorem of Cucker and Smale.** If `W(0) < K ∫_{X(0)}^R ψ(√2 s) ds` for some `R`, that
is, if `W(0)` is smaller than `K ∫_{X(0)}^∞ ψ(√2 s) ds`, then the spread of the positions stays
below `R` and the spread of the velocities decays exponentially. -/
theorem flocking (hK : 0 ≤ K) (hψc : Continuous ψ) (hψ0 : ∀ r, 0 < ψ r)
    (hψ : AntitoneOn ψ (Ici 0)) {R : ℝ}
    (hR : spread (v 0) < K * ∫ s in spread (x 0)..R, ψ (√2 * s)) {t : ℝ} (ht : 0 ≤ t) :
    spread (x t) < R ∧ spread (v t) ≤ spread (v 0) * exp (-(K * ψ (√2 * R)) * t) := by
  have hφ : Continuous fun s => ψ (√2 * s) := hψc.comp (continuous_const.mul continuous_id)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => ψ (√2 * s)) volume a b := fun a b =>
    hφ.intervalIntegrable a b
  have bound : ∀ s, 0 ≤ s → spread (x s) < R := by
    intro s hs
    by_contra hc
    rw [not_lt] at hc
    have h1 := h.spread_add_integral_le hK hψc (fun r => (hψ0 r).le) hψ hs
    have h2 : ∫ u in spread (x 0)..R, ψ (√2 * u)
        ≤ ∫ u in spread (x 0)..spread (x s), ψ (√2 * u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (spread (x 0)) R)
        (hi R (spread (x s)))]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hc fun u _ => (hψ0 _).le)
    have h3 := intervalIntegral.integral_interval_sub_left (hi 0 (spread (x s)))
      (hi 0 (spread (x 0)))
    have h4 := mul_le_mul_of_nonneg_left h2 hK
    rw [← h3, mul_sub] at h4
    linarith [spread_nonneg (v s)]
  refine ⟨bound t ht, ?_⟩
  set c := K * ψ (√2 * R) with hc
  have hsq : spread (v t) ^ 2 ≤ spread (v 0) ^ 2 * exp (-(2 * c) * t) := by
    refine le_mul_exp_neg_of_hasDerivAt_Ioo (E := fun s => spread (v s) ^ 2) (c := 2 * c) (T := t)
      (fun s hs => ((h.hasDerivWithinAt_sq_spread_velocity hs.1).continuousWithinAt).mono
        Icc_subset_Ici_self)
      (fun s hs => (h.hasDerivWithinAt_sq_spread_velocity hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)) (fun s hs => ?_) (right_mem_Icc.2 ht)
    refine (dissipation_le (x := x) (v := v) hK hψ s).trans ?_
    have hle : ψ (√2 * R) ≤ ψ (√2 * spread (x s)) := by
      have hX := mul_nonneg (sqrt_nonneg 2) (spread_nonneg (x s))
      have hXR := mul_le_mul_of_nonneg_left (bound s hs.1.le).le (sqrt_nonneg 2)
      exact hψ (mem_Ici.2 hX) (mem_Ici.2 (hX.trans hXR)) hXR
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)
    rw [hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hK) zero_le_two
  refine (sq_le_sq₀ (spread_nonneg _) (mul_nonneg (spread_nonneg _) (exp_pos _).le)).1 ?_
  refine hsq.trans_eq ?_
  rw [mul_pow, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

end IsCuckerSmale

/-- The weight `ψ(r) = (1 + r²)^(-β)` of Cucker and Smale. -/
noncomputable def communicationWeight (β r : ℝ) : ℝ := (1 + r ^ 2) ^ (-β)

theorem communicationWeight_pos (β r : ℝ) : 0 < communicationWeight β r :=
  rpow_pos_of_pos (by positivity) _

theorem antitoneOn_communicationWeight {β : ℝ} (hβ : 0 ≤ β) :
    AntitoneOn (communicationWeight β) (Ici 0) := fun a ha b _ hab =>
  rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.2 hβ)

private theorem hasDerivAt_communicationWeight (β r : ℝ) :
    HasDerivAt (communicationWeight β) (2 * r * (-β) * (1 + r ^ 2) ^ (-β - 1)) r := by
  have h := ((hasDerivAt_pow 2 r).const_add 1).rpow_const (p := -β)
    (Or.inl (by positivity : (1 + r ^ 2 : ℝ) ≠ 0))
  unfold communicationWeight
  simpa using h

theorem continuous_communicationWeight (β : ℝ) : Continuous (communicationWeight β) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_communicationWeight β r).continuousAt

theorem lipschitzWith_communicationWeight {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith β.toNNReal (communicationWeight β) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun r => (hasDerivAt_communicationWeight β r).differentiableAt) fun r => ?_
  rw [(hasDerivAt_communicationWeight β r).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ hβ, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h2 : (1 + r ^ 2) ^ (-β - 1) ≤ (1 + r ^ 2) ^ (-1 : ℝ) :=
    rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 : |2 * r| * (1 + r ^ 2) ^ (-1 : ℝ) ≤ 1 := by
    rw [rpow_neg_one, ← div_eq_mul_inv, div_le_one (by positivity), abs_mul, abs_two]
    nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ,
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans h1) _)]
  calc |2 * r| * β * (1 + r ^ 2) ^ (-β - 1)
      = β * (|2 * r| * (1 + r ^ 2) ^ (-β - 1)) := by ring
    _ ≤ β * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h3) hβ
    _ = β := mul_one β

/-- **Unconditional flocking** for `β ≤ 1/2`: from all initial data the birds stay together and
their velocities become equal exponentially fast. -/
theorem IsCuckerSmale.flocking_of_le_half {β : ℝ}
    (h : IsCuckerSmale K (communicationWeight β) x v) (hK : 0 < K) (hβ : 0 ≤ β)
    (hβ' : β ≤ 1 / 2) :
    ∃ R c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t →
      spread (x t) < R ∧ spread (v t) ≤ spread (v 0) * exp (-c * t) := by
  set X := spread (x 0) with hX
  have hX0 : 0 ≤ X := spread_nonneg _
  -- the integral of the weight diverges at least like a logarithm
  obtain ⟨R, hR⟩ : ∃ R, spread (v 0) < K * ∫ s in X..R, communicationWeight β (√2 * s) := by
    set M := 2 * (spread (v 0) + 1) / K with hM
    have hM0 : 0 ≤ M := by
      have := spread_nonneg (v 0)
      positivity
    set R := (1 + X) * exp M - 1 with hR
    have hXR : X ≤ R := by
      have := mul_le_mul_of_nonneg_left (one_le_exp hM0) (show 0 ≤ 1 + X by linarith)
      linarith
    refine ⟨R, ?_⟩
    have hle : ∀ s ∈ Icc X R, 1 / 2 * (1 + s)⁻¹ ≤ communicationWeight β (√2 * s) := by
      intro s hs
      have hs0 : 0 ≤ s := hX0.trans hs.1
      have h1 : (1 : ℝ) ≤ 1 + (√2 * s) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      refine le_trans ?_ (rpow_le_rpow_of_exponent_le h1 (neg_le_neg hβ'))
      rw [rpow_neg (zero_le_one.trans h1), ← sqrt_eq_rpow, one_div, ← mul_inv]
      refine inv_anti₀ (sqrt_pos.2 (zero_lt_one.trans_le h1)) ?_
      rw [sqrt_le_left (by linarith), mul_pow, sq_sqrt zero_le_two]
      nlinarith
    have hint : ∫ s in X..R, 1 / 2 * (1 + s)⁻¹ = 1 / 2 * M := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun s : ℝ => s⁻¹),
        integral_inv_of_pos (by linarith) (by linarith), hR, add_sub_cancel,
        mul_div_cancel_left₀ _ (by linarith : (1 + X) ≠ 0), log_exp]
    have hcw : Continuous fun s => communicationWeight β (√2 * s) :=
      (continuous_communicationWeight β).comp (continuous_const.mul continuous_id)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hXR
      (ContinuousOn.intervalIntegrable (u := fun s : ℝ => 1 / 2 * (1 + s)⁻¹) (by
        rw [uIcc_of_le hXR]
        exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀
          fun s hs => (show (0 : ℝ) < 1 + s by linarith [hs.1]).ne')))
      (hcw.intervalIntegrable _ _) hle
    rw [hint] at hmono
    have := mul_le_mul_of_nonneg_left hmono hK.le
    have e : K * (1 / 2 * M) = spread (v 0) + 1 := by
      rw [hM]
      field_simp
    linarith
  exact ⟨R, K * communicationWeight β (√2 * R), mul_pos hK (communicationWeight_pos _ _),
    fun t ht => h.flocking hK.le (continuous_communicationWeight β) (communicationWeight_pos β)
      (antitoneOn_communicationWeight hβ) hR ht⟩

/-! ### Existence -/

/-- The radial retraction is a monotone map. -/
private theorem inner_sub_radialRetraction_nonneg {R : ℝ} (hR : 0 < R) (a b : E) :
    0 ≤ ⟪a - b, radialRetraction R a - radialRetraction R b⟫ := by
  set f : ℝ → ℝ := fun s => R / max R s with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => div_nonneg hR.le (le_max_of_le_left hR.le)
  have hsf : ∀ s, f s * s = min s R * (R / R) := fun s => by
    rw [div_self hR.ne', mul_one, hf]
    rcases le_total s R with h | h
    · simp only [max_eq_left h, min_eq_left h, div_self hR.ne', one_mul]
    · have : s ≠ 0 := (hR.trans_le h).ne'
      simp only [max_eq_right h, min_eq_right h, div_mul_cancel₀ _ this]
  have mono : 0 ≤ (‖a‖ - ‖b‖) * (f ‖a‖ * ‖a‖ - f ‖b‖ * ‖b‖) := by
    rw [hsf, hsf, div_self hR.ne', mul_one, mul_one]
    rcases le_total ‖a‖ ‖b‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (min_le_min_right R h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (min_le_min_right R h))
  have cs := mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (add_nonneg (hf0 ‖a‖) (hf0 ‖b‖))
  have e : ⟪a - b, radialRetraction R a - radialRetraction R b⟫
      = f ‖a‖ * ‖a‖ ^ 2 + f ‖b‖ * ‖b‖ ^ 2 - (f ‖a‖ + f ‖b‖) * ⟪a, b⟫ := by
    simp only [radialRetraction, inner_sub_left, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm a b, hf]
    ring
  rw [e]
  nlinarith

/-- A product of two bounded Lipschitz functions is Lipschitz. -/
private theorem lipschitzWith_smul_of_bounded {α F : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : α → ℝ} {g : α → F} {Lf Lg Cf Cg : NNReal}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hfb : ∀ a, ‖f a‖ ≤ Cf)
    (hgb : ∀ a, ‖g a‖ ≤ Cg) : LipschitzWith (Cf * Lg + Lf * Cg) fun a => f a • g a := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have e : f a • g a - f b • g b = f a • (g a - g b) + (f a - f b) • g b := by
    rw [smul_sub, sub_smul]
    abel
  have h1 := hf.dist_le_mul a b
  have h2 := hg.dist_le_mul a b
  rw [dist_eq_norm] at h1 h2
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul (hfb a) h2 (norm_nonneg _) Cf.coe_nonneg)
    (mul_le_mul h1 (hgb b) (norm_nonneg _) (mul_nonneg Lf.coe_nonneg dist_nonneg))).trans_eq ?_
  push_cast
  ring

/-- The equations with the velocities cut off at the radius `R` have a globally Lipschitz
right-hand side. -/
private theorem exists_lipschitzWith_cutoffField (K : ℝ) {L C : NNReal} (hψ : LipschitzWith L ψ)
    (hψ0 : ∀ r, 0 ≤ ψ r) (hψC : ∀ r, ψ r ≤ C) {R : ℝ} (hR0 : 0 < R) :
    ∃ M, LipschitzWith M fun z : (ι → E) × (ι → E) =>
      (fun i => radialRetraction R (z.2 i),
        fun i => alignment K ψ z.1 (fun j => radialRetraction R (z.2 j)) i) := by
  set ret : E → E := radialRetraction R with hret
  set G : (ι → E) × (ι → E) → (ι → E) × (ι → E) := fun z =>
    (fun i => ret (z.2 i), fun i => alignment K ψ z.1 (fun j => ret (z.2 j)) i) with hG
  change ∃ M, LipschitzWith M G
  have hsnd : ∀ i, LipschitzWith 1 fun z : (ι → E) × (ι → E) => z.2 i := fun i => by
    simpa [Function.comp_def] using (LipschitzWith.eval i).comp (LipschitzWith.prod_snd
      (α := ι → E) (β := ι → E))
  have hfst : ∀ i, LipschitzWith 1 fun z : (ι → E) × (ι → E) => z.1 i := fun i => by
    simpa [Function.comp_def] using (LipschitzWith.eval i).comp (LipschitzWith.prod_fst
      (α := ι → E) (β := ι → E))
  have hretv : ∀ i, LipschitzWith 2 fun z : (ι → E) × (ι → E) => ret (z.2 i) := fun i => by
    simpa [Function.comp_def, hret] using (lipschitzWith_radialRetraction hR0).comp (hsnd i)
  have h1 : LipschitzWith 2 fun z : (ι → E) × (ι → E) => fun i => ret (z.2 i) :=
    LipschitzWith.of_dist_le_mul fun a b =>
      (dist_pi_le_iff (by positivity)).2 fun i => (hretv i).dist_le_mul a b
  have h2 : ∀ i j : ι, ∃ M, LipschitzWith M fun z : (ι → E) × (ι → E) =>
      ψ ‖z.1 j - z.1 i‖ • (ret (z.2 j) - ret (z.2 i)) := fun i j => by
    refine ⟨_, lipschitzWith_smul_of_bounded (Cf := C) (Cg := 2 * R.toNNReal)
      (hψ.comp ((hfst j).sub (hfst i)).norm) ((hretv j).sub (hretv i))
      (fun z => ?_) fun z => ?_⟩
    · rw [Real.norm_of_nonneg (hψ0 _)]
      exact hψC _
    · push_cast
      rw [Real.coe_toNNReal _ hR0.le, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_radialRetraction_le hR0 _)
        (norm_radialRetraction_le hR0 _))
  choose Mij hMij using h2
  have h3 : ∀ i, LipschitzWith (‖K / Fintype.card ι‖₊ * ∑ j, Mij i j)
      fun z : (ι → E) × (ι → E) => alignment K ψ z.1 (fun j => ret (z.2 j)) i := fun i => by
    have hs : LipschitzWith (∑ j, Mij i j) fun z : (ι → E) × (ι → E) =>
        ∑ j, ψ ‖z.1 j - z.1 i‖ • (ret (z.2 j) - ret (z.2 i)) := by
      classical
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [sum_insert ha]
        exact (hMij i a).add ih
    exact (lipschitzWith_smul (K / Fintype.card ι : ℝ)).comp hs
  refine ⟨max 2 (univ.sup fun i => ‖K / Fintype.card ι‖₊ * ∑ j, Mij i j),
    h1.prodMk (LipschitzWith.of_dist_le_mul fun a b => ?_)⟩
  refine (dist_pi_le_iff (by positivity)).2 fun i => ((h3 i).dist_le_mul a b).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact_mod_cast le_sup (f := fun i => ‖K / Fintype.card ι‖₊ * ∑ j, Mij i j) (mem_univ i)

/-- **The solution exists for all times** `t ≥ 0`, from any initial positions and velocities, if
the weight is Lipschitz, nonnegative and bounded. -/
theorem exists_isCuckerSmale [CompleteSpace E] (hK : 0 ≤ K) {L C : NNReal}
    (hψ : LipschitzWith L ψ) (hψ0 : ∀ r, 0 ≤ ψ r) (hψC : ∀ r, ψ r ≤ C) (x₀ v₀ : ι → E) :
    ∃ x v : ℝ → ι → E, x 0 = x₀ ∧ v 0 = v₀ ∧ IsCuckerSmale K ψ x v := by
  set R := √(∑ i, ‖v₀ i‖ ^ 2) + 1 with hR
  have hR0 : 0 < R := add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos
  set ret : E → E := radialRetraction R with hret
  -- the field with the velocities cut off at `R` is globally Lipschitz
  set G : (ι → E) × (ι → E) → (ι → E) × (ι → E) := fun z =>
    (fun i => ret (z.2 i), fun i => alignment K ψ z.1 (fun j => ret (z.2 j)) i) with hG
  obtain ⟨M, hM⟩ : ∃ M, LipschitzWith M G :=
    exists_lipschitzWith_cutoffField K hψ hψ0 hψC hR0
  obtain ⟨Z, -, hZ0, hZ⟩ := exists_isTame_flow (P := (ι → E) × (ι → E)) (b := fun _ => G)
    (hM.continuous.comp continuous_snd) fun _ => hM
  set z : ℝ → (ι → E) × (ι → E) := fun t => Z t (x₀, v₀) with hz
  have hzd : ∀ t, HasDerivAt z (G (z t)) t := fun t => hZ (x₀, v₀) t
  have hz0 : z 0 = (x₀, v₀) := hZ0 _
  have hx : ∀ t i, HasDerivAt (fun s => (z s).1 i) (ret ((z t).2 i)) t := fun t i =>
    hasDerivAt_pi.1 (hzd t).fst i
  have hv : ∀ t i, HasDerivAt (fun s => (z s).2 i)
      (alignment K ψ (z t).1 (fun j => ret ((z t).2 j)) i) t := fun t i =>
    hasDerivAt_pi.1 (hzd t).snd i
  -- the sum of the squared velocities does not increase, so the cut-off never acts
  have hen : ∀ t, HasDerivAt (fun s => ∑ i, ‖(z s).2 i‖ ^ 2)
      (∑ i, 2 * ⟪(z t).2 i, alignment K ψ (z t).1 (fun j => ret ((z t).2 j)) i⟫) t := fun t =>
    HasDerivAt.fun_sum fun i _ => (hv t i).norm_sq
  have hneg : ∀ (X V : ι → E),
      ∑ i, 2 * ⟪V i, alignment K ψ X (fun j => ret (V j)) i⟫ ≤ 0 := by
    intro X V
    set c := K / Fintype.card ι with hc
    have hc0 : 0 ≤ c := div_nonneg hK (Nat.cast_nonneg _)
    have h1 : ∑ i, ⟪V i, alignment K ψ X (fun j => ret (V j)) i⟫
        = c * ∑ i, ∑ j, ψ ‖X j - X i‖ * ⟪V i, ret (V j) - ret (V i)⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [alignment, inner_smul_right, inner_sum, hc]
    have h2 : ∑ i, ∑ j, (ψ ‖X j - X i‖ * ⟪V i, ret (V j) - ret (V i)⟫
        + ψ ‖X j - X i‖ * ⟪V j - V i, ret (V j) - ret (V i)⟫ / 2) = 0 := by
      refine sum_sum_antisymm (M := ℝ) _ fun i j => ?_
      rw [norm_sub_rev (X i)]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h3 : 0 ≤ ∑ i, ∑ j, ψ ‖X j - X i‖ * ⟪V j - V i, ret (V j) - ret (V i)⟫ / 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg
        (mul_nonneg (hψ0 _) (inner_sub_radialRetraction_nonneg hR0 _ _)) zero_le_two
    simp only [sum_add_distrib] at h2
    rw [← mul_sum, h1]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith))
  have hbound : ∀ t, 0 ≤ t → ∀ i, ret ((z t).2 i) = (z t).2 i := by
    intro t ht i
    have anti := antitone_of_hasDerivAt_nonpos hen fun s => hneg _ _
    have h1 := anti ht
    simp only [hz0] at h1
    have h2 : ‖(z t).2 i‖ ^ 2 ≤ ∑ i, ‖v₀ i‖ ^ 2 :=
      (single_le_sum (f := fun i => ‖(z t).2 i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ i)).trans h1
    exact radialRetraction_of_norm_le hR0
      ((le_sqrt_of_sq_le h2).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨fun t => (z t).1, fun t => (z t).2, by simp [hz0], by simp [hz0],
    fun t ht i => ?_, fun t ht i => ?_⟩
  · exact hbound t ht i ▸ (hx t i).hasDerivWithinAt
  · have h := (hv t i).hasDerivWithinAt (s := Ici 0)
    simp only [hbound t ht] at h
    exact h

/-- With the weight of Cucker and Smale the solution exists for all times. -/
theorem exists_isCuckerSmale_communicationWeight [CompleteSpace E] (hK : 0 ≤ K) {β : ℝ}
    (hβ : 0 ≤ β) (x₀ v₀ : ι → E) :
    ∃ x v : ℝ → ι → E, x 0 = x₀ ∧ v 0 = v₀ ∧ IsCuckerSmale K (communicationWeight β) x v := by
  refine exists_isCuckerSmale hK (C := 1) (lipschitzWith_communicationWeight hβ)
    (fun r => (communicationWeight_pos _ _).le) (fun r => ?_) x₀ v₀
  exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (neg_nonpos.2 hβ)

end PhysicsMath.StatisticalMechanics.Flocking
