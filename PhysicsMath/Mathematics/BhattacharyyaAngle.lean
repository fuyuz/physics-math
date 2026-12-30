module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The angle between two distributions

For distributions `p`, `q` on a finite set the angle `α = arccos ∑ √(p q)` is the angle between the
unit vectors `√p` and `√q`. It obeys the triangle inequality, and the relative entropy is at least
`α²`. So along a chain of `n` steps the sum of the relative entropies is at least the square of the
angle between the ends divided by `n`. Pure analysis; no physical assumption is used.

## Main results
- `sq_bhattacharyyaAngle_le_sum_mul_log`
- `sq_bhattacharyyaAngle_le_mul_sum`
-/

@[expose] public section

open Set Finset Real

namespace PhysicsMath.Mathematics

variable {X : Type*} [Fintype X]

/-- The **angle** `arccos ∑ √(p q)` between two distributions. -/
noncomputable def bhattacharyyaAngle (p q : X → ℝ) : ℝ := arccos (∑ x, √(p x * q x))

/-- `cos a ≤ e^{-a²/2}` for `0 ≤ a < π/2`. -/
theorem sq_le_neg_two_mul_log_cos {a : ℝ} (h0 : 0 ≤ a) (h1 : a < π / 2) :
    a ^ 2 ≤ -2 * log (cos a) := by
  have hcos : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (div_pos pi_pos two_pos)).trans_le hx.1, hx.2⟩
  have hd : ∀ x ∈ Ico (0 : ℝ) (π / 2),
      HasDerivAt (fun y => log (cos y) + y ^ 2 / 2) (-tan x + x) x := by
    intro x hx
    refine (((hasDerivAt_cos x).log (hcos x hx).ne').add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
    rw [tan_eq_sin_div_cos, neg_div]
    push_cast
    ring
  have hanti : AntitoneOn (fun y => log (cos y) + y ^ 2 / 2) (Ico 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -tan x + x) (convex_Ico _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ico] at hx
    linarith [le_tan hx.1.le hx.2]
  have h := hanti ⟨le_rfl, div_pos pi_pos two_pos⟩ ⟨h0, h1⟩ h0
  simp only [cos_zero, log_one, zero_pow two_ne_zero, zero_div, add_zero] at h
  linarith

/-- The angle is the angle between the unit vectors `√p` and `√q`. -/
theorem bhattacharyyaAngle_eq_angle {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    bhattacharyyaAngle p q = InnerProductGeometry.angle (WithLp.toLp 2 fun x => √(p x))
      (WithLp.toLp 2 fun x => √(q x)) := by
  have hn : ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → ∑ x, r x = 1 →
      ‖(WithLp.toLp 2 fun x => √(r x) : EuclideanSpace ℝ X)‖ = 1 := fun r hr h1 => by
    rw [EuclideanSpace.norm_eq]
    simp only [norm_eq_abs, sq_abs, sq_sqrt (hr _), h1, sqrt_one]
  rw [InnerProductGeometry.angle, hn p hp hp1, hn q hq hq1, mul_one, div_one,
    EuclideanSpace.inner_toLp_toLp, star_trivial, bhattacharyyaAngle]
  refine congrArg arccos (sum_congr rfl fun x _ => ?_)
  rw [sqrt_mul (hp x), mul_comm]

/-- **The relative entropy is at least the square of the angle**, for positive distributions. -/
theorem sq_bhattacharyyaAngle_le_sum_mul_log {p q : X → ℝ} (hp : ∀ x, 0 < p x)
    (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    bhattacharyyaAngle p q ^ 2 ≤ ∑ x, p x * log (p x / q x) := by
  have hne : (univ : Finset X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hp1
  set F := ∑ x, √(p x * q x) with hF
  have hFpos : 0 < F := sum_pos (fun x _ => sqrt_pos.mpr (mul_pos (hp x) (hq x))) hne
  have hterm : ∀ x, p x * √(q x / p x) = √(p x * q x) := by
    intro x
    have h : p x * q x = p x ^ 2 * (q x / p x) := by
      have := (hp x).ne'
      field_simp
    rw [h, sqrt_mul (sq_nonneg _), sqrt_sq (hp x).le]
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := p)
    (p := fun x => √(q x / p x)) (fun x _ => (hp x).le) hp1
    fun x _ => sqrt_pos.mpr (div_pos (hq x) (hp x))
  simp only [smul_eq_mul, hterm, ← hF] at hjensen
  have hsum : ∑ x, p x * log (√(q x / p x)) = -(∑ x, p x * log (p x / q x)) / 2 := by
    rw [← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [log_sqrt (div_pos (hq x) (hp x)).le, ← inv_div (p x), log_inv]
    ring
  rw [hsum] at hjensen
  have hF1 : F ≤ 1 := by
    refine (sum_le_sum fun x _ => ?_).trans_eq (show ∑ x, (p x + q x) / 2 = 1 by
      rw [← sum_div, sum_add_distrib, hp1, hq1, one_add_one_eq_two, div_self two_ne_zero])
    rw [sqrt_mul (hp x).le]
    have h := two_mul_le_add_sq (√(p x)) (√(q x))
    rw [sq_sqrt (hp x).le, sq_sqrt (hq x).le] at h
    linear_combination h / 2
  have h := sq_le_neg_two_mul_log_cos (arccos_nonneg F) (arccos_lt_pi_div_two.mpr hFpos)
  rw [cos_arccos (by linarith) hF1] at h
  rw [bhattacharyyaAngle, ← hF]
  linarith

/-- **Along a chain of `n` steps** the relative entropies add up to at least the square of the
angle between the two ends, divided by `n`. -/
theorem sq_bhattacharyyaAngle_le_mul_sum {p : ℕ → X → ℝ} {n : ℕ} (hp : ∀ i ≤ n, ∀ x, 0 < p i x)
    (hp1 : ∀ i ≤ n, ∑ x, p i x = 1) :
    bhattacharyyaAngle (p 0) (p n) ^ 2
      ≤ n * ∑ i ∈ range n, ∑ x, p i x * log (p i x / p (i + 1) x) := by
  set u : ℕ → EuclideanSpace ℝ X := fun i => WithLp.toLp 2 fun x => √(p i x) with hu
  have hang : ∀ i ≤ n, ∀ j ≤ n,
      bhattacharyyaAngle (p i) (p j) = InnerProductGeometry.angle (u i) (u j) := fun i hi j hj =>
    bhattacharyyaAngle_eq_angle (fun x => (hp i hi x).le) (fun x => (hp j hj x).le) (hp1 i hi)
      (hp1 j hj)
  have htri : ∀ k ≤ n, InnerProductGeometry.angle (u 0) (u k)
      ≤ ∑ i ∈ range k, InnerProductGeometry.angle (u i) (u (i + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [range_zero, sum_empty, InnerProductGeometry.angle_self]
      intro h
      have h1 : ∀ x, √(p 0 x) = 0 := fun x => congrFun (congrArg WithLp.ofLp h) x
      have h2 := hp1 0 (Nat.zero_le n)
      rw [sum_eq_zero fun x _ => (sqrt_eq_zero (hp 0 (Nat.zero_le n) x).le).mp (h1 x)] at h2
      exact zero_ne_one h2
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      exact (InnerProductGeometry.angle_le_angle_add_angle _ (u k) _).trans
        (add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl)
  have h1 : bhattacharyyaAngle (p 0) (p n)
      ≤ ∑ i ∈ range n, InnerProductGeometry.angle (u i) (u (i + 1)) := by
    rw [hang 0 (Nat.zero_le n) n le_rfl]
    exact htri n le_rfl
  have h2 := sq_sum_le_card_mul_sum_sq (s := range n)
    (f := fun i => InnerProductGeometry.angle (u i) (u (i + 1)))
  rw [card_range] at h2
  refine (pow_le_pow_left₀ (arccos_nonneg _) h1 2).trans (h2.trans ?_)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg n)
  have hi' := mem_range.mp hi
  rw [← hang i hi'.le (i + 1) hi']
  exact sq_bhattacharyyaAngle_le_sum_mul_log (hp i hi'.le) (hp (i + 1) hi') (hp1 i hi'.le)
    (hp1 (i + 1) hi')

end PhysicsMath.Mathematics
