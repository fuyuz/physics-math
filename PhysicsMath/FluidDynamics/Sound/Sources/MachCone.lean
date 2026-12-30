module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card

/-!
# The cone of Mach

A source that has always moved with the constant velocity `v`, `|v| > c`. A signal sent at the time
`τ ≤ t` is at the time `t` on the sphere with the radius `c (t - τ)` around `τv`. The points that
some signal has reached form a cone behind the source with the half angle `α`, `sin α = c/|v|`.
Inside the cone a point is on two such spheres, on its surface on one, outside on none.

## Physical assumptions
- Signals travel with the constant speed `c` in a medium at rest (the rays of the linear wave
  equation; this file does not derive them from it).
- The source is a point that does not disturb the medium. A real body at this speed makes a shock,
  which the linear theory does not describe.

## Main definitions
- `emissionTimes c v x t`, `InMachCone c v y`

## Main results
- `ncard_emissionTimes_of_inside`, `ncard_emissionTimes_of_surface`,
  `emissionTimes_eq_empty_of_outside`
- `reached_iff_inMachCone`
- `inMachCone_iff_angle`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §82
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace PhysicsMath.FluidDynamics.Sound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The times of emission `τ ≤ t` of the signals that pass the point `x` at the time `t`. -/
def emissionTimes (c : ℝ) (v x : E) (t : ℝ) : Set ℝ :=
  {τ | τ ≤ t ∧ ‖x - τ • v‖ = c * (t - τ)}

/-- The closed **cone of Mach** in the coordinates `y = x - tv` relative to the source:
`y·v ≤ -√(v² - c²) |y|`. -/
def InMachCone (c : ℝ) (v y : E) : Prop := ⟪y, v⟫ ≤ -(√(‖v‖ ^ 2 - c ^ 2) * ‖y‖)

private theorem norm_sq_sub (c s : ℝ) (v y : E) :
    ‖y + s • v‖ ^ 2 - (c * s) ^ 2
      = (‖v‖ ^ 2 - c ^ 2) * s ^ 2 + 2 * ⟪y, v⟫ * s + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem sub_smul_eq (v x : E) (t τ : ℝ) : x - τ • v = (x - t • v) + (t - τ) • v := by
  rw [sub_smul]
  abel

variable {c t : ℝ} {v x : E}

private theorem mem_emissionTimes_iff (hc : 0 ≤ c) {τ : ℝ} :
    τ ∈ emissionTimes c v x t ↔ 0 ≤ t - τ ∧
      (‖v‖ ^ 2 - c ^ 2) * (t - τ) ^ 2 + 2 * ⟪x - t • v, v⟫ * (t - τ) + ‖x - t • v‖ ^ 2 = 0 := by
  rw [← norm_sq_sub, ← sub_smul_eq, sub_eq_zero, sub_nonneg]
  refine and_congr_right fun h => ?_
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (sub_nonneg.2 h))).symm

omit [InnerProductSpace ℝ E] in
private theorem gap (hc : 0 ≤ c) (hv : c < ‖v‖) : 0 < ‖v‖ ^ 2 - c ^ 2 :=
  sub_pos.2 (pow_lt_pow_left₀ hv hc two_ne_zero)

/-- **Inside the cone** a point is passed by two signals at once. -/
theorem ncard_emissionTimes_of_inside (hc : 0 ≤ c) (hv : c < ‖v‖)
    (h : ⟪x - t • v, v⟫ < -(√(‖v‖ ^ 2 - c ^ 2) * ‖x - t • v‖)) :
    (emissionTimes c v x t).ncard = 2 := by
  set y := x - t • v with hy
  set A := ‖v‖ ^ 2 - c ^ 2 with hA
  set b := ⟪y, v⟫ with hb
  have hA0 : 0 < A := gap hc hv
  have hab : 0 ≤ √A * ‖y‖ := by positivity
  have hb0 : b < 0 := h.trans_le (neg_nonpos.2 hab)
  set D := b ^ 2 - A * ‖y‖ ^ 2 with hD
  have hD0 : 0 < D := by
    have h1 := pow_lt_pow_left₀ (show √A * ‖y‖ < -b by linarith) hab two_ne_zero
    rw [mul_pow, sq_sqrt hA0.le, neg_sq] at h1
    exact sub_pos.2 h1
  have hsD : √D ^ 2 = D := sq_sqrt hD0.le
  have hsb : √D ≤ -b := by
    rw [← sqrt_sq (neg_nonneg.2 hb0.le), neg_sq]
    exact sqrt_le_sqrt (sub_le_self _ (by positivity))
  have hfac : ∀ s, A * s ^ 2 + 2 * b * s + ‖y‖ ^ 2
      = A * ((s - (-b + √D) / A) * (s - (-b - √D) / A)) := fun s => by
    field_simp
    rw [hD] at hsD ⊢
    linear_combination hsD
  have e : emissionTimes c v x t = {t - (-b + √D) / A, t - (-b - √D) / A} := by
    ext τ
    rw [mem_emissionTimes_iff hc, ← hy, ← hA, ← hb, hfac, Set.mem_insert_iff,
      Set.mem_singleton_iff, mul_eq_zero, or_iff_right hA0.ne', mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
    constructor
    · rintro ⟨-, h1 | h1⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨by rw [sub_sub_cancel]; exact div_nonneg (by linarith [sqrt_nonneg D]) hA0.le,
          Or.inl (sub_sub_cancel _ _)⟩
      · exact ⟨by rw [sub_sub_cancel]; exact div_nonneg (by linarith) hA0.le,
          Or.inr (sub_sub_cancel _ _)⟩
  rw [e, Set.ncard_pair]
  intro heq
  have h1 := sub_right_injective heq
  rw [div_left_inj₀ hA0.ne'] at h1
  linarith [sqrt_pos.2 hD0]

/-- **On the surface of the cone** a point is passed by one signal. -/
theorem ncard_emissionTimes_of_surface (hc : 0 ≤ c) (hv : c < ‖v‖)
    (h : ⟪x - t • v, v⟫ = -(√(‖v‖ ^ 2 - c ^ 2) * ‖x - t • v‖)) :
    (emissionTimes c v x t).ncard = 1 := by
  set y := x - t • v with hy
  set A := ‖v‖ ^ 2 - c ^ 2 with hA
  have hA0 : 0 < A := gap hc hv
  have hsA : √A ^ 2 = A := sq_sqrt hA0.le
  have hsA0 : 0 < √A := sqrt_pos.2 hA0
  have hfac : ∀ s, A * s ^ 2 + 2 * ⟪y, v⟫ * s + ‖y‖ ^ 2 = (√A * s - ‖y‖) ^ 2 := fun s => by
    rw [h]
    linear_combination (-(s ^ 2)) * hsA
  have e : emissionTimes c v x t = {t - ‖y‖ / √A} := by
    ext τ
    rw [mem_emissionTimes_iff hc, ← hy, ← hA, hfac, Set.mem_singleton_iff, sq_eq_zero_iff,
      sub_eq_zero]
    constructor
    · rintro ⟨-, h1⟩
      rw [← h1, mul_div_cancel_left₀ _ hsA0.ne', sub_sub_cancel]
    · rintro rfl
      rw [sub_sub_cancel]
      exact ⟨by positivity, mul_div_cancel₀ _ hsA0.ne'⟩
  rw [e, Set.ncard_singleton]

/-- A signal that has reached the point shows that it lies in the cone. -/
private theorem inMachCone_of_le (hc : 0 ≤ c) (hv : c < ‖v‖) {τ : ℝ} (hτ : τ ≤ t)
    (h : ‖x - τ • v‖ ≤ c * (t - τ)) : InMachCone c v (x - t • v) := by
  set y := x - t • v with hy
  set s := t - τ with hs
  set A := ‖v‖ ^ 2 - c ^ 2 with hA
  have hA0 : 0 < A := gap hc hv
  have hsA : √A ^ 2 = A := sq_sqrt hA0.le
  have hs0 : 0 ≤ s := sub_nonneg.2 hτ
  rw [sub_smul_eq v x t τ, ← hy, ← hs] at h
  have hq : A * s ^ 2 + 2 * ⟪y, v⟫ * s + ‖y‖ ^ 2 ≤ 0 := by
    rw [hA, ← norm_sq_sub]
    exact sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)
  change ⟪y, v⟫ ≤ -(√A * ‖y‖)
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0] at hq
    have hy0 : y = 0 := by
      have h1 : ‖y‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))
    simp [hy0]
  · have h1 : 2 * s * (⟪y, v⟫ + √A * ‖y‖) ≤ 0 := by
      have e : 2 * s * (⟪y, v⟫ + √A * ‖y‖)
          = (A * s ^ 2 + 2 * ⟪y, v⟫ * s + ‖y‖ ^ 2) - (√A * s - ‖y‖) ^ 2 := by
        linear_combination (s ^ 2) * hsA
      rw [e]
      linarith [sq_nonneg (√A * s - ‖y‖)]
    have h2 := nonpos_of_mul_nonpos_right h1 (by positivity)
    linarith

/-- **Outside the cone** no signal has arrived. -/
theorem emissionTimes_eq_empty_of_outside (hc : 0 ≤ c) (hv : c < ‖v‖)
    (h : ¬ InMachCone c v (x - t • v)) : emissionTimes c v x t = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hτ => h (inMachCone_of_le hc hv hτ.1 hτ.2.le)

/-- **The cone of Mach**: the point `x` has been reached by a signal up to the time `t` exactly if
it lies in the cone behind the source. -/
theorem reached_iff_inMachCone (hc : 0 ≤ c) (hv : c < ‖v‖) :
    (∃ τ ≤ t, ‖x - τ • v‖ ≤ c * (t - τ)) ↔ InMachCone c v (x - t • v) := by
  refine ⟨fun ⟨τ, hτ, h⟩ => inMachCone_of_le hc hv hτ h, fun h => ?_⟩
  have hne : (emissionTimes c v x t).ncard ≠ 0 := by
    rcases lt_or_eq_of_le (show ⟪x - t • v, v⟫ ≤ _ from h) with h1 | h1
    · rw [ncard_emissionTimes_of_inside hc hv h1]
      exact two_ne_zero
    · rw [ncard_emissionTimes_of_surface hc hv h1]
      exact one_ne_zero
  obtain ⟨τ, hτ⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨τ, hτ.1, hτ.2.le⟩

/-- The half angle `α` of the cone obeys `sin α = c/|v|`: `y` lies in the cone if its angle with
the direction `-v` is at most `α`, that is `cos α |y| |v| ≤ y·(-v)`. -/
theorem inMachCone_iff_angle (hc : 0 ≤ c) (hv : c < ‖v‖) (y : E) :
    InMachCone c v y ↔ cos (arcsin (c / ‖v‖)) * (‖y‖ * ‖v‖) ≤ ⟪y, -v⟫ := by
  have hV : 0 < ‖v‖ := hc.trans_lt hv
  have e : cos (arcsin (c / ‖v‖)) * ‖v‖ = √(‖v‖ ^ 2 - c ^ 2) := by
    rw [cos_arcsin]
    nth_rewrite 2 [← sqrt_sq hV.le]
    rw [← sqrt_mul' _ (sq_nonneg _)]
    congr 1
    field_simp
  rw [InMachCone, inner_neg_right, ← e, le_neg,
    show cos (arcsin (c / ‖v‖)) * ‖v‖ * ‖y‖ = cos (arcsin (c / ‖v‖)) * (‖y‖ * ‖v‖) by ring]

end PhysicsMath.FluidDynamics.Sound
