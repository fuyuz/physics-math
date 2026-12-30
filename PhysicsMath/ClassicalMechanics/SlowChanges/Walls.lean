module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A ball between two walls which approach each other

One wall rests at `0`, the other one is at `L(t) = L₀ - ut`. A ball starts at the resting wall with
the speed `v₀` and is reflected elastically by both walls. The motion can be written down exactly;
the product of speed and distance is constant up to an error of the order of `u`, and the force on
a wall obeys the law `F L³ = const` of the adiabatic compression of a gas in one dimension.

## Physical assumptions
The ball is a point which moves freely between the walls. The collisions are elastic and take no
time: at the resting wall the velocity changes its sign, at the wall which moves with `-u` the
velocity relative to it does, `v ↦ -v - 2u`. The walls are not slowed down (they are heavy).

## Main definitions
- `IsBouncingMotion`: the times of the collisions and the speeds
- `wallForce`: the mean force on the resting wall over one cycle

## Main results
- `IsBouncingMotion.speed_eq`, `departure_eq`, `hit_eq`: **the exact motion**
- `isBouncingMotion_explicit`: it exists
- `IsBouncingMotion.tendsto_departure`: the collisions accumulate at the time `L₀/u` at which the
  walls meet
- `IsBouncingMotion.distance_mul_speed`: `L v = L₀ v₀` exactly when the ball leaves the resting wall
- `IsBouncingMotion.abs_mul_sub_le`: at all times `|v(t) L(t) - v₀ L₀| ≤ 2 u L₀`
- `IsBouncingMotion.force_mul_cube_mem`: `F L³` lies between `m (v₀L₀)²` and
  `m (v₀L₀)² (1 + 2u/v₀)²`
-/

@[expose] public section

open Set Filter Topology

namespace PhysicsMath.ClassicalMechanics.SlowChanges

/-- The collisions of the ball: it leaves the resting wall at the time `a n` with the speed `s n`,
hits the moving wall at the time `b n`, and is back at the time `a (n+1)`. Between these times it
moves freely; its position is `s n (t - a n)` and then `s (n+1) (a (n+1) - t)`. -/
structure IsBouncingMotion (L₀ u v₀ : ℝ) (a b s : ℕ → ℝ) : Prop where
  /-- The ball starts at the time `0`. -/
  departure_zero : a 0 = 0
  /-- It starts with the speed `v₀`. -/
  speed_zero : s 0 = v₀
  /-- The way out takes a positive time. -/
  departure_lt_hit : ∀ n, a n < b n
  /-- The way out ends on the moving wall. -/
  way_out : ∀ n, s n * (b n - a n) = L₀ - u * b n
  /-- The way back takes a positive time. -/
  hit_lt_return : ∀ n, b n < a (n + 1)
  /-- The way back ends on the resting wall. -/
  way_back : ∀ n, s (n + 1) * (a (n + 1) - b n) = L₀ - u * b n
  /-- Elastic reflection at the moving wall. -/
  reflect : ∀ n, s (n + 1) = s n + 2 * u

variable {L₀ u v₀ : ℝ} {a b s : ℕ → ℝ}

/-- **The exact motion**: the explicit times and speeds are a motion of the ball. -/
theorem isBouncingMotion_explicit (hL : 0 < L₀) (hu : 0 < u) (hv : 0 < v₀) :
    IsBouncingMotion L₀ u v₀ (fun n => 2 * n * L₀ / (v₀ + 2 * n * u))
      (fun n => (2 * n + 1) * L₀ / (v₀ + (2 * n + 1) * u)) (fun n => v₀ + 2 * n * u) := by
  have d : ∀ x : ℝ, 0 ≤ x → 0 < v₀ + x * u := fun x hx => by positivity
  have pos : ∀ n : ℕ, 0 < v₀ + 2 * n * u ∧ 0 < v₀ + (2 * n + 1) * u ∧
      0 < v₀ + 2 * (n + 1) * u := fun n =>
    ⟨d _ (by positivity), d _ (by positivity), d _ (by positivity)⟩
  have e1 : ∀ n : ℕ, (2 * n + 1) * L₀ / (v₀ + (2 * n + 1) * u) - 2 * n * L₀ / (v₀ + 2 * n * u)
      = L₀ * v₀ / ((v₀ + (2 * n + 1) * u) * (v₀ + 2 * n * u)) := fun n => by
    have h1 := (pos n).1.ne'
    have h2 := (pos n).2.1.ne'
    field_simp
    ring
  have e2 : ∀ n : ℕ, 2 * (n + 1) * L₀ / (v₀ + 2 * (n + 1) * u)
      - (2 * n + 1) * L₀ / (v₀ + (2 * n + 1) * u)
      = L₀ * v₀ / ((v₀ + 2 * (n + 1) * u) * (v₀ + (2 * n + 1) * u)) := fun n => by
    have h1 := (pos n).2.2.ne'
    have h2 := (pos n).2.1.ne'
    field_simp
    ring
  have e3 : ∀ n : ℕ, L₀ - u * ((2 * n + 1) * L₀ / (v₀ + (2 * n + 1) * u))
      = L₀ * v₀ / (v₀ + (2 * n + 1) * u) := fun n => by
    have := (pos n).2.1.ne'
    field_simp
    ring
  refine ⟨by simp, by simp, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine sub_pos.1 ?_
    rw [e1]
    exact div_pos (mul_pos hL hv) (mul_pos (pos n).2.1 (pos n).1)
  · have h1 := (pos n).1.ne'
    have h2 := (pos n).2.1.ne'
    rw [e1, e3]
    field_simp
  · refine sub_pos.1 ?_
    rw [Nat.cast_add_one, e2]
    exact div_pos (mul_pos hL hv) (mul_pos (pos n).2.2 (pos n).2.1)
  · have h1 := (pos n).2.2.ne'
    have h2 := (pos n).2.1.ne'
    rw [Nat.cast_add_one, e2, e3]
    field_simp
  · push_cast
    ring

namespace IsBouncingMotion

theorem speed_eq (h : IsBouncingMotion L₀ u v₀ a b s) (n : ℕ) : s n = v₀ + 2 * n * u := by
  induction n with
  | zero => simp [h.speed_zero]
  | succ n ih =>
    rw [h.reflect, ih]
    push_cast
    ring

private theorem speed_pos (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u) (hv : 0 < v₀) (n : ℕ) :
    0 < s n := by
  rw [h.speed_eq]
  positivity

/-- **Distance times speed** is the same at every departure from the resting wall. -/
theorem distance_mul_speed (h : IsBouncingMotion L₀ u v₀ a b s) (n : ℕ) :
    (L₀ - u * a n) * s n = L₀ * v₀ := by
  induction n with
  | zero => simp [h.departure_zero, h.speed_zero]
  | succ n ih =>
    have o := h.way_out n
    have r := h.way_back n
    have e := h.reflect n
    have key : (L₀ - u * a (n + 1)) * s (n + 1) = (L₀ - u * a n) * s n := by
      linear_combination (-u) * r - u * o + (L₀ - u * b n) * e
    rw [key, ih]

theorem departure_eq (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u) (hv : 0 < v₀) (n : ℕ) :
    a n = 2 * n * L₀ / (v₀ + 2 * n * u) := by
  have hs := h.speed_pos hu hv n
  have k := h.distance_mul_speed n
  rw [h.speed_eq] at k hs
  rw [eq_div_iff hs.ne']
  refine mul_left_cancel₀ hu.ne' ?_
  linear_combination -k

theorem hit_eq (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u) (hv : 0 < v₀) (n : ℕ) :
    b n = (2 * n + 1) * L₀ / (v₀ + (2 * n + 1) * u) := by
  have d : (0 : ℝ) < v₀ + (2 * n + 1) * u := by positivity
  have o := h.way_out n
  rw [h.speed_eq, h.departure_eq hu hv] at o
  rw [eq_div_iff d.ne']
  field_simp at o
  linear_combination o

/-- The collisions accumulate at the time `L₀/u`: every earlier time lies on one of the ways. -/
theorem tendsto_departure (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u) (hv : 0 < v₀) :
    Tendsto a atTop (𝓝 (L₀ / u)) := by
  have d : Tendsto (fun n : ℕ => v₀ + 2 * n * u) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const hu)
  have t := (tendsto_const_nhds (x := L₀ / u)).sub
    (d.inv_tendsto_atTop.const_mul (L₀ * v₀ / u))
  rw [mul_zero, sub_zero] at t
  refine t.congr fun n => ?_
  have dn : (0 : ℝ) < v₀ + 2 * n * u := by positivity
  rw [h.departure_eq hu hv, Pi.inv_apply]
  have := hu.ne'
  have := dn.ne'
  field_simp
  ring

private theorem distance_return (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u) (hv : 0 < v₀)
    (n : ℕ) : L₀ - u * a (n + 1) = L₀ * v₀ / s (n + 1) := by
  rw [eq_div_iff (h.speed_pos hu hv _).ne', h.distance_mul_speed]

private theorem distance_departure (h : IsBouncingMotion L₀ u v₀ a b s) (hu : 0 < u)
    (hv : 0 < v₀) (n : ℕ) : L₀ - u * a n = L₀ * v₀ / s n := by
  rw [eq_div_iff (h.speed_pos hu hv _).ne', h.distance_mul_speed]

/-- **The adiabatic invariant**: at every time of the `n`-th cycle the speed (`s n` on the way out,
`s (n+1)` on the way back) times the distance of the walls is `L₀v₀` up to `2uL₀`. -/
theorem abs_mul_sub_le (h : IsBouncingMotion L₀ u v₀ a b s) (hL : 0 < L₀) (hu : 0 < u)
    (hv : 0 < v₀) {n : ℕ} {t v : ℝ}
    (ht : t ∈ Icc (a n) (b n) ∧ v = s n ∨ t ∈ Icc (b n) (a (n + 1)) ∧ v = s (n + 1)) :
    |v * (L₀ - u * t) - v₀ * L₀| ≤ 2 * u * L₀ := by
  have s0 := h.speed_pos hu hv n
  have s1 := h.speed_pos hu hv (n + 1)
  have vs : v₀ ≤ s n := by
    rw [h.speed_eq]
    exact le_add_of_nonneg_right (by positivity)
  have e := h.reflect n
  have ab := h.departure_lt_hit n
  have ba := h.hit_lt_return n
  have range : t ∈ Icc (a n) (a (n + 1)) ∧ v ∈ Icc (s n) (s (n + 1)) := by
    rcases ht with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨⟨ht.1, ht.2.trans ba.le⟩, le_rfl, by linarith⟩
    · exact ⟨⟨ab.le.trans ht.1, ht.2⟩, by linarith, le_rfl⟩
  obtain ⟨⟨t1, t2⟩, v1, v2⟩ := range
  have l1 : L₀ * v₀ / s (n + 1) ≤ L₀ - u * t := by
    rw [← h.distance_return hu hv]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left t2 hu.le) _
  have l2 : L₀ - u * t ≤ L₀ * v₀ / s n := by
    rw [← h.distance_departure hu hv]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left t1 hu.le) _
  have l0 : 0 ≤ L₀ - u * t := le_trans (by positivity) l1
  have low : s n * (L₀ * v₀ / s (n + 1)) ≤ v * (L₀ - u * t) :=
    mul_le_mul v1 l1 (by positivity) (s0.le.trans v1)
  have high : v * (L₀ - u * t) ≤ s (n + 1) * (L₀ * v₀ / s n) := mul_le_mul v2 l2 l0 s1.le
  have low' : v₀ * L₀ - 2 * u * L₀ ≤ s n * (L₀ * v₀ / s (n + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ s1, e]
    nlinarith [mul_pos (mul_pos hu hL) s0, mul_pos (mul_pos hu hu) hL]
  have high' : s (n + 1) * (L₀ * v₀ / s n) ≤ v₀ * L₀ + 2 * u * L₀ := by
    rw [mul_div_assoc', div_le_iff₀ s0, e]
    nlinarith [mul_le_mul_of_nonneg_left vs (mul_pos hu hL).le]
  rw [abs_le]
  constructor <;> linarith

end IsBouncingMotion

/-- The mean force on the resting wall during the `n`-th cycle: the momentum `2 m s` which the
ball gives to it at the end of the cycle, divided by the duration of the cycle. -/
noncomputable def wallForce (mass : ℝ) (a s : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * mass * s (n + 1) / (a (n + 1) - a n)

/-- **The pressure law**: with the distance `L = L₀ - u a n` of the walls at the beginning of the
cycle, `F L³` lies between `m (v₀L₀)²` and `m (v₀L₀)² (1 + 2u/v₀)²`: for a slow wall this is the law
`p V³ = const` of the adiabatic compression of a gas with one degree of freedom. -/
theorem IsBouncingMotion.force_mul_cube_mem (h : IsBouncingMotion L₀ u v₀ a b s) (hL : 0 < L₀)
    (hu : 0 < u) (hv : 0 < v₀) {mass : ℝ} (hm : 0 ≤ mass) (n : ℕ) :
    wallForce mass a s n * (L₀ - u * a n) ^ 3 ∈
      Icc (mass * (v₀ * L₀) ^ 2) (mass * (v₀ * L₀) ^ 2 * (1 + 2 * u / v₀) ^ 2) := by
  have d0 : (0 : ℝ) < v₀ + 2 * n * u := by positivity
  have d1 : (0 : ℝ) < v₀ + 2 * (n + 1) * u := by positivity
  have key : wallForce mass a s n * (L₀ - u * a n) ^ 3
      = mass * (v₀ * L₀) ^ 2 * (1 + 2 * u / (v₀ + 2 * n * u)) ^ 2 := by
    have e : a (n + 1) - a n = 2 * L₀ * v₀ / ((v₀ + 2 * (n + 1) * u) * (v₀ + 2 * n * u)) := by
      rw [h.departure_eq hu hv, h.departure_eq hu hv, Nat.cast_add_one]
      have := d0.ne'
      have := d1.ne'
      field_simp
      ring
    have l : L₀ - u * a n = L₀ * v₀ / (v₀ + 2 * n * u) := by
      rw [h.departure_eq hu hv]
      have := d0.ne'
      field_simp
      ring
    rw [wallForce, e, l, h.speed_eq, Nat.cast_add_one]
    have := d0.ne'
    have := d1.ne'
    have := hv.ne'
    have := hL.ne'
    field_simp
    ring
  have nn : 0 ≤ mass * (v₀ * L₀) ^ 2 := mul_nonneg hm (sq_nonneg _)
  rw [key]
  have q0 : 0 ≤ 2 * u / (v₀ + 2 * n * u) := by positivity
  have q1 : 2 * u / (v₀ + 2 * n * u) ≤ 2 * u / v₀ :=
    div_le_div_of_nonneg_left (by positivity) hv (le_add_of_nonneg_right (by positivity))
  refine ⟨le_mul_of_one_le_right nn (one_le_pow₀ (le_add_of_nonneg_right q0)), ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one q0) (add_le_add_right q1 1) 2) nn

end PhysicsMath.ClassicalMechanics.SlowChanges
