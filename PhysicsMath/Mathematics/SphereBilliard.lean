module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRight
public import PhysicsMath.Mathematics.SphereThree

/-!
# The billiard outside a ball

The explicit motion `(r, u) ↦ billiard ε t (r, u)` of a point that moves with a constant velocity
outside the ball of radius `ε` around the origin and is reflected at its surface. Pure
mathematics; no physical assumption is used.

## Main definitions
- `Hits ε r u`, `hitTime ε r u`, `hitNormal ε r u`: whether, when and where the ray `r + s u`
  reaches the sphere
- `billiard ε t p`, `billiardIn ε t p`: position and velocity at the time `t`, and the velocity
  with which the point arrives
- `Admissible ε p`: the start is outside the ball, and not moving inwards if it is on the sphere

## Main results
- `billiard_dotProduct_self_ge`: the point never enters the ball
- `billiard_after`, `billiard_before`: free flight on both sides of every time
- `billiard_jump`: the velocity changes along the normal, and only on the sphere
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {ε t s : ℝ} {r u : Space3} {p : Space3 × Space3}

/-- The ray `r + s u`, `s ≥ 0`, reaches the sphere of radius `ε` while approaching it. -/
def Hits (ε : ℝ) (r u : Space3) : Prop :=
  r ⬝ᵥ u < 0 ∧ (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2) ≤ (r ⬝ᵥ u) ^ 2

/-- The first time at which `|r + s u| = ε`, if `Hits ε r u`. -/
noncomputable def hitTime (ε : ℝ) (r u : Space3) : ℝ :=
  (-(r ⬝ᵥ u) - √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2))) / (u ⬝ᵥ u)

/-- The outward unit normal of the sphere at the point that is hit. -/
noncomputable def hitNormal (ε : ℝ) (r u : Space3) : Space3 :=
  ε⁻¹ • (r + hitTime ε r u • u)

open Classical in
/-- Position and velocity at the time `t` of the point that starts at `p.1` with the velocity `p.2`
and is reflected at the sphere of radius `ε`. -/
noncomputable def billiard (ε t : ℝ) (p : Space3 × Space3) : Space3 × Space3 :=
  if Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 ≤ t then
    (p.1 + hitTime ε p.1 p.2 • p.2
        + (t - hitTime ε p.1 p.2) • reflect (hitNormal ε p.1 p.2) p.2,
      reflect (hitNormal ε p.1 p.2) p.2)
  else (p.1 + t • p.2, p.2)

open Classical in
/-- The velocity with which the point arrives at the time `t`. -/
noncomputable def billiardIn (ε t : ℝ) (p : Space3 × Space3) : Space3 :=
  if Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 < t then reflect (hitNormal ε p.1 p.2) p.2 else p.2

/-- The start is outside the open ball, and a point on the sphere does not move inwards. -/
def Admissible (ε : ℝ) (p : Space3 × Space3) : Prop :=
  ε ^ 2 ≤ p.1 ⬝ᵥ p.1 ∧ (p.1 ⬝ᵥ p.1 = ε ^ 2 → 0 ≤ p.1 ⬝ᵥ p.2)

theorem admissible_of_lt (h : ε ^ 2 < p.1 ⬝ᵥ p.1) : Admissible ε p :=
  ⟨h.le, fun h' => absurd h' h.ne'⟩

theorem dotProduct_self_nonneg_three (x : Space3) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dotProduct_self_eq_zero_three {x : Space3} : x ⬝ᵥ x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero

theorem dotProduct_self_add_smul (x y : Space3) (s : ℝ) :
    (x + s • y) ⬝ᵥ (x + s • y) = x ⬝ᵥ x + 2 * s * (x ⬝ᵥ y) + s ^ 2 * (y ⬝ᵥ y) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x]
  ring

theorem Hits.speed_pos (h : Hits ε r u) : 0 < u ⬝ᵥ u := by
  refine (dotProduct_self_nonneg_three u).lt_of_ne fun h0 => ?_
  rw [eq_comm, dotProduct_self_eq_zero_three] at h0
  have := h.1
  rw [h0, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem Hits.sq_sqrt_eq (h : Hits ε r u) :
    √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2)) ^ 2
      = (r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2) :=
  Real.sq_sqrt (by linarith [h.2])

theorem Hits.speed_mul_hitTime (h : Hits ε r u) :
    (u ⬝ᵥ u) * hitTime ε r u
      = -(r ⬝ᵥ u) - √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2)) := by
  rw [hitTime, mul_div_cancel₀ _ h.speed_pos.ne']

theorem Hits.hitTime_pos (h : Hits ε r u) (hA : Admissible ε (r, u)) : 0 < hitTime ε r u := by
  have hc : 0 < r ⬝ᵥ r - ε ^ 2 := by
    refine sub_pos.2 (hA.1.lt_of_ne fun h' => ?_)
    exact absurd (hA.2 h'.symm) (not_le.2 h.1)
  have h1 : √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2)) < -(r ⬝ᵥ u) := by
    rw [Real.sqrt_lt' (neg_pos.2 h.1), neg_sq]
    exact sub_lt_self _ (mul_pos h.speed_pos hc)
  exact div_pos (sub_pos.2 h1) h.speed_pos

/-- At the hit time the point is on the sphere. -/
theorem Hits.dotProduct_self_hitTime (h : Hits ε r u) :
    (r + hitTime ε r u • u) ⬝ᵥ (r + hitTime ε r u • u) = ε ^ 2 := by
  rw [dotProduct_self_add_smul]
  have h1 := h.speed_mul_hitTime
  have h2 := h.sq_sqrt_eq
  have h3 := h.speed_pos.ne'
  refine mul_left_cancel₀ h3 ?_
  linear_combination ((u ⬝ᵥ u) * hitTime ε r u + (r ⬝ᵥ u)
    - √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2))) * h1 + h2

theorem Hits.smul_hitNormal (hε : ε ≠ 0) : ε • hitNormal ε r u = r + hitTime ε r u • u := by
  rw [hitNormal, smul_inv_smul₀ hε]

theorem Hits.hitNormal_unit (h : Hits ε r u) (hε : ε ≠ 0) :
    hitNormal ε r u ⬝ᵥ hitNormal ε r u = 1 := by
  rw [hitNormal, smul_dotProduct, dotProduct_smul, h.dotProduct_self_hitTime, smul_eq_mul,
    smul_eq_mul]
  field_simp

/-- The point arrives towards the sphere. -/
theorem Hits.dotProduct_hitNormal_nonpos (h : Hits ε r u) (hε : 0 < ε) :
    u ⬝ᵥ hitNormal ε r u ≤ 0 := by
  rw [hitNormal, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u r]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.le) ?_
  have h1 := h.speed_mul_hitTime
  have h2 := Real.sqrt_nonneg ((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2))
  linarith [mul_comm (u ⬝ᵥ u) (hitTime ε r u)]

/-- Before the hit time the point is strictly outside. -/
theorem Hits.lt_dotProduct_self (h : Hits ε r u) (hs : s < hitTime ε r u) :
    ε ^ 2 < (r + s • u) ⬝ᵥ (r + s • u) := by
  rw [dotProduct_self_add_smul]
  have ha := h.speed_pos
  have h1 := h.speed_mul_hitTime
  have h2 := h.sq_sqrt_eq
  have hq := Real.sqrt_nonneg ((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2))
  set q := √((r ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2))
  have h3 : 0 < (u ⬝ᵥ u) * (hitTime ε r u - s) := mul_pos ha (sub_pos.2 hs)
  have h4 : 0 < -(u ⬝ᵥ u) * s - r ⬝ᵥ u - q := by linear_combination h3 + h1
  have h5 : 0 < -(u ⬝ᵥ u) * s - r ⬝ᵥ u + q := by linarith
  have h6 := mul_pos h4 h5
  refine lt_of_mul_lt_mul_left ?_ ha.le
  linear_combination h6 - h2

/-- A ray that does not hit stays outside. -/
theorem le_dotProduct_self_of_not_hits (h : ¬Hits ε r u) (hr : ε ^ 2 ≤ r ⬝ᵥ r) (hs : 0 ≤ s) :
    ε ^ 2 ≤ (r + s • u) ⬝ᵥ (r + s • u) := by
  rw [dotProduct_self_add_smul]
  have ha := dotProduct_self_nonneg_three u
  by_cases hb : r ⬝ᵥ u < 0
  · have h1 : (r ⬝ᵥ u) ^ 2 < (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2) := not_le.1 fun h' => h ⟨hb, h'⟩
    have h2 : 0 < u ⬝ᵥ u := by
      refine ha.lt_of_ne fun h0 => ?_
      rw [← h0, zero_mul] at h1
      exact absurd h1 (not_lt.2 (sq_nonneg _))
    refine le_of_mul_le_mul_left ?_ h2
    linear_combination h1.le + sq_nonneg ((u ⬝ᵥ u) * s + r ⬝ᵥ u)
  · have := mul_nonneg hs (not_lt.1 hb)
    linear_combination hr + 2 * this + mul_nonneg (sq_nonneg s) ha

/-! ## The motion -/

theorem billiard_of_hits (h : Hits ε p.1 p.2) (ht : hitTime ε p.1 p.2 ≤ t) :
    billiard ε t p = (p.1 + hitTime ε p.1 p.2 • p.2
        + (t - hitTime ε p.1 p.2) • reflect (hitNormal ε p.1 p.2) p.2,
      reflect (hitNormal ε p.1 p.2) p.2) := by
  rw [billiard, ite_eq_left ⟨h, ht⟩]

theorem billiard_of_free (h : Hits ε p.1 p.2 → t < hitTime ε p.1 p.2) :
    billiard ε t p = (p.1 + t • p.2, p.2) := by
  rw [billiard, ite_eq_right fun h' => absurd (h h'.1) (not_lt.2 h'.2)]

theorem billiard_zero (hA : Admissible ε p) : billiard ε 0 p = p := by
  rw [billiard_of_free fun h => h.hitTime_pos hA]
  simp

open Classical in
/-- A formula for the position that shows its continuity in time. -/
theorem billiard_fst_eq (ε t : ℝ) (p : Space3 × Space3) :
    (billiard ε t p).1 = p.1 + t • p.2 + (if Hits ε p.1 p.2 then
      max (t - hitTime ε p.1 p.2) 0
        • (reflect (hitNormal ε p.1 p.2) p.2 - p.2) else 0) := by
  by_cases h : Hits ε p.1 p.2
  · rw [ite_eq_left h]
    by_cases ht : hitTime ε p.1 p.2 ≤ t
    · rw [billiard_of_hits h ht, max_eq_left (sub_nonneg.2 ht)]
      module
    · rw [billiard_of_free fun _ => not_le.1 ht, max_eq_right (by linarith [not_le.1 ht])]
      simp
  · rw [ite_eq_right h, billiard_of_free fun h' => absurd h' h, add_zero]

theorem continuous_billiard_fst (ε : ℝ) (p : Space3 × Space3) :
    Continuous fun t => (billiard ε t p).1 := by
  simp only [billiard_fst_eq]
  split <;> fun_prop

/-- The point never enters the ball. -/
theorem billiard_dotProduct_self_ge (hε : 0 < ε) (hA : Admissible ε p) (ht : 0 ≤ t) :
    ε ^ 2 ≤ (billiard ε t p).1 ⬝ᵥ (billiard ε t p).1 := by
  by_cases h : Hits ε p.1 p.2
  swap
  · rw [billiard_of_free fun h' => absurd h' h]
    exact le_dotProduct_self_of_not_hits h hA.1 ht
  by_cases hτ : hitTime ε p.1 p.2 ≤ t
  swap
  · rw [billiard_of_free fun _ => not_le.1 hτ]
    exact (h.lt_dotProduct_self (not_le.1 hτ)).le
  rw [billiard_of_hits h hτ]
  simp only
  rw [dotProduct_self_add_smul, h.dotProduct_self_hitTime, ← Hits.smul_hitNormal hε.ne',
    smul_dotProduct, smul_eq_mul, dotProduct_comm (hitNormal ε p.1 p.2) (reflect _ _),
    reflect_dotProduct (h.hitNormal_unit hε.ne')]
  have h1 := h.dotProduct_hitNormal_nonpos hε
  have h2 : 0 ≤ t - hitTime ε p.1 p.2 := sub_nonneg.2 hτ
  have h3 := mul_nonneg (mul_nonneg h2 hε.le) (neg_nonneg.2 h1)
  have h4 := mul_nonneg (sq_nonneg (t - hitTime ε p.1 p.2))
    (dotProduct_self_nonneg_three (reflect (hitNormal ε p.1 p.2) p.2))
  linear_combination 2 * h3 + h4

/-- After every time `t ≥ 0` the point moves freely for a while. -/
theorem billiard_after (ε t : ℝ) (p : Space3 × Space3) :
    ∀ᶠ s in 𝓝[≥] t, (billiard ε s p).2 = (billiard ε t p).2
      ∧ (billiard ε s p).1 = (billiard ε t p).1 + (s - t) • (billiard ε t p).2 := by
  by_cases h : Hits ε p.1 p.2 ∧ t < hitTime ε p.1 p.2
  · refine mem_of_superset (Ico_mem_nhdsGE h.2) fun s hs => ?_
    show _ ∧ _
    rw [billiard_of_free (t := s) fun _ => hs.2, billiard_of_free fun _ => h.2]
    exact ⟨rfl, by module⟩
  · refine eventually_mem_nhdsWithin.mono fun s (hs : t ≤ s) => ?_
    by_cases h' : Hits ε p.1 p.2
    · have hτ : hitTime ε p.1 p.2 ≤ t := not_lt.1 fun h'' => h ⟨h', h''⟩
      rw [billiard_of_hits h' hτ, billiard_of_hits h' (hτ.trans hs)]
      exact ⟨rfl, by module⟩
    · rw [billiard_of_free (t := s) fun h'' => absurd h'' h',
        billiard_of_free fun h'' => absurd h'' h']
      exact ⟨rfl, by module⟩

/-- Before every time `t` the point moves freely for a while, with the velocity `billiardIn`. -/
theorem billiard_before (ε t : ℝ) (p : Space3 × Space3) :
    ∀ᶠ s in 𝓝[<] t, (billiard ε s p).2 = billiardIn ε t p
      ∧ (billiard ε s p).1 = (billiard ε t p).1 + (s - t) • billiardIn ε t p := by
  by_cases h : Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 < t
  · refine mem_of_superset (Ioo_mem_nhdsLT h.2) fun s hs => ?_
    show _ ∧ _
    rw [billiardIn, ite_eq_left h, billiard_of_hits h.1 hs.1.le, billiard_of_hits h.1 h.2.le]
    exact ⟨rfl, by module⟩
  · refine eventually_mem_nhdsWithin.mono fun s (hs : s < t) => ?_
    rw [billiardIn, ite_eq_right h]
    have hfree : Hits ε p.1 p.2 → s < hitTime ε p.1 p.2 := fun h' =>
      hs.trans_le (not_lt.1 fun h'' => h ⟨h', h''⟩)
    rw [billiard_of_free hfree]
    refine ⟨rfl, ?_⟩
    have hpos : (billiard ε t p).1 = p.1 + t • p.2 := by
      rw [billiard_fst_eq]
      split
      · rename_i h'
        rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun h'' => h ⟨h', h''⟩)), zero_smul, add_zero]
      · rw [add_zero]
    rw [hpos]
    module

theorem billiard_speed (hε : ε ≠ 0) (t : ℝ) (p : Space3 × Space3) :
    (billiard ε t p).2 ⬝ᵥ (billiard ε t p).2 = p.2 ⬝ᵥ p.2 := by
  rw [billiard]
  split
  · rename_i h
    simp only [← radiusSq_eq_dotProduct_self]
    exact radiusSq_reflect (h.1.hitNormal_unit hε) _
  · rfl

theorem billiardIn_speed (hε : ε ≠ 0) (t : ℝ) (p : Space3 × Space3) :
    billiardIn ε t p ⬝ᵥ billiardIn ε t p = p.2 ⬝ᵥ p.2 := by
  rw [billiardIn]
  split
  · rename_i h
    simp only [← radiusSq_eq_dotProduct_self]
    exact radiusSq_reflect (h.1.hitNormal_unit hε) _
  · rfl

/-- **The velocity changes only on the sphere, along the normal.** -/
theorem billiard_jump (hε : ε ≠ 0) (t : ℝ) (p : Space3 × Space3) :
    (billiard ε t p).2 = billiardIn ε t p ∨
      ((billiard ε t p).1 ⬝ᵥ (billiard ε t p).1 = ε ^ 2 ∧
        ∃ κ : ℝ, (billiard ε t p).2 - billiardIn ε t p = κ • (billiard ε t p).1) := by
  by_cases h : Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 = t
  swap
  · left
    by_cases h' : Hits ε p.1 p.2
    · have hne : hitTime ε p.1 p.2 ≠ t := fun h'' => h ⟨h', h''⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [billiard_of_hits h' hlt.le, billiardIn, ite_eq_left ⟨h', hlt⟩]
      · rw [billiard_of_free fun _ => hgt, billiardIn,
          ite_eq_right fun h'' => absurd h''.2 (not_lt.2 hgt.le)]
    · rw [billiard_of_free fun h'' => absurd h'' h', billiardIn, ite_eq_right fun h'' => h' h''.1]
  obtain ⟨h, rfl⟩ := h
  right
  rw [billiard_of_hits h le_rfl, billiardIn, ite_eq_right fun h' => lt_irrefl _ h'.2]
  simp only [sub_self, zero_smul, add_zero]
  refine ⟨h.dotProduct_self_hitTime,
    -(2 * (p.2 ⬝ᵥ hitNormal ε p.1 p.2)) * ε⁻¹, ?_⟩
  rw [reflect, ← Hits.smul_hitNormal hε, smul_smul, mul_assoc, inv_mul_cancel₀ hε, mul_one,
    neg_smul]
  abel

/-- From a start strictly outside, the sphere is reached only at the hit time. -/
theorem billiard_contact (hε : 0 < ε) (hr : ε ^ 2 < p.1 ⬝ᵥ p.1) (ht : 0 ≤ t)
    (h : (billiard ε t p).1 ⬝ᵥ (billiard ε t p).1 = ε ^ 2) :
    Hits ε p.1 p.2 ∧ t = hitTime ε p.1 p.2 := by
  by_cases hh : Hits ε p.1 p.2
  swap
  · exfalso
    rw [billiard_of_free fun h' => absurd h' hh] at h
    simp only at h
    by_cases hb : 0 ≤ p.1 ⬝ᵥ p.2
    · rw [dotProduct_self_add_smul] at h
      have h1 := mul_nonneg ht hb
      have h2 := mul_nonneg (sq_nonneg t) (dotProduct_self_nonneg_three p.2)
      linarith
    · have h1 : (p.1 ⬝ᵥ p.2) ^ 2 < (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1 - ε ^ 2) :=
        not_le.1 fun h' => hh ⟨not_le.1 hb, h'⟩
      rw [dotProduct_self_add_smul] at h
      have h2 := sq_nonneg ((p.2 ⬝ᵥ p.2) * t + p.1 ⬝ᵥ p.2)
      have h3 : (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1 + 2 * t * (p.1 ⬝ᵥ p.2) + t ^ 2 * (p.2 ⬝ᵥ p.2))
          = (p.2 ⬝ᵥ p.2) * ε ^ 2 := by rw [h]
      linarith
  refine ⟨hh, ?_⟩
  rcases lt_trichotomy t (hitTime ε p.1 p.2) with hlt | heq | hgt
  · rw [billiard_of_free fun _ => hlt] at h
    exact absurd h (hh.lt_dotProduct_self hlt).ne'
  · exact heq
  · rw [billiard_of_hits hh hgt.le] at h
    simp only at h
    rw [dotProduct_self_add_smul, hh.dotProduct_self_hitTime, ← Hits.smul_hitNormal hε.ne',
      smul_dotProduct, smul_eq_mul, dotProduct_comm (hitNormal ε p.1 p.2) (reflect _ _),
      reflect_dotProduct (hh.hitNormal_unit hε.ne')] at h
    have h1 := hh.dotProduct_hitNormal_nonpos hε
    have h2 : 0 < t - hitTime ε p.1 p.2 := sub_pos.2 hgt
    have h3 := mul_nonneg (mul_nonneg h2.le hε.le) (neg_nonneg.2 h1)
    have h4 : 0 < (t - hitTime ε p.1 p.2) ^ 2
        * (reflect (hitNormal ε p.1 p.2) p.2 ⬝ᵥ reflect (hitNormal ε p.1 p.2) p.2) := by
      refine mul_pos (pow_pos h2 2) ?_
      simp only [← radiusSq_eq_dotProduct_self]
      rw [radiusSq_reflect (hh.hitNormal_unit hε.ne'), radiusSq_eq_dotProduct_self]
      exact hh.speed_pos
    linarith

/-- On the sphere the point does not move inwards afterwards. -/
theorem billiard_leaves (hε : 0 < ε) (hA : Admissible ε p) (ht : 0 ≤ t)
    (hc : (billiard ε t p).1 ⬝ᵥ (billiard ε t p).1 = ε ^ 2) :
    0 ≤ (billiard ε t p).1 ⬝ᵥ (billiard ε t p).2 := by
  by_contra hneg
  rw [not_le] at hneg
  set d := (billiard ε t p).1 with hd
  set u := (billiard ε t p).2 with hu
  have ha : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg_three u
  have h1 : ∀ᶠ s in 𝓝[≥] t, (s - t) * (u ⬝ᵥ u) < -(d ⬝ᵥ u) := by
    have h2 : Tendsto (fun s => (s - t) * (u ⬝ᵥ u)) (𝓝 t) (𝓝 0) := by
      have := (by fun_prop : Continuous fun s => (s - t) * (u ⬝ᵥ u)).tendsto t
      rwa [sub_self, zero_mul] at this
    exact (h2.eventually_lt_const (neg_pos.2 hneg)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := ((((billiard_after ε t p).and h1).filter_mono
    (nhdsWithin_mono t Ioi_subset_Ici_self)).and
    (eventually_mem_nhdsWithin (s := Ioi t))).exists
  have hst : 0 < s - t := sub_pos.2 hs
  have hge := billiard_dotProduct_self_ge (t := s) hε hA (ht.trans (le_of_lt (show t < s from hs)))
  rw [hs1.2, ← hd, ← hu, dotProduct_self_add_smul, hc] at hge
  have h3 := mul_lt_mul_of_pos_left hs2 hst
  have h4 := mul_neg_of_pos_of_neg hst hneg
  nlinarith

/-! ## Symmetry under the point reflection -/

theorem hits_neg : Hits ε (-r) (-u) ↔ Hits ε r u := by
  simp [Hits, neg_dotProduct, dotProduct_neg]

theorem hitTime_neg : hitTime ε (-r) (-u) = hitTime ε r u := by
  simp [hitTime, neg_dotProduct, dotProduct_neg]

theorem reflect_hitNormal_neg :
    reflect (hitNormal ε (-r) (-u)) (-u) = -reflect (hitNormal ε r u) u := by
  have h : hitNormal ε (-r) (-u) = -hitNormal ε r u := by
    rw [hitNormal, hitNormal, hitTime_neg, smul_neg, ← neg_add, smul_neg]
  rw [h, reflect, reflect, neg_dotProduct_neg, smul_neg]
  abel

theorem billiard_neg (ε t : ℝ) (p : Space3 × Space3) : billiard ε t (-p) = -billiard ε t p := by
  have hc : Hits ε (-p).1 (-p).2 ∧ hitTime ε (-p).1 (-p).2 ≤ t
      ↔ Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 ≤ t := by
    rw [Prod.fst_neg, Prod.snd_neg, hits_neg, hitTime_neg]
  by_cases h : Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 ≤ t
  · rw [billiard_of_hits h.1 h.2, billiard_of_hits (hc.2 h).1 (hc.2 h).2]
    simp only [Prod.fst_neg, Prod.snd_neg, hitTime_neg, reflect_hitNormal_neg]
    exact Prod.ext (by simp only [Prod.fst_neg]; module) rfl
  · have h1 : Hits ε p.1 p.2 → t < hitTime ε p.1 p.2 := fun h' => not_le.1 fun h'' => h ⟨h', h''⟩
    have h2 : Hits ε (-p).1 (-p).2 → t < hitTime ε (-p).1 (-p).2 := fun h' =>
      not_le.1 fun h'' => h (hc.1 ⟨h', h''⟩)
    rw [billiard_of_free h1, billiard_of_free h2]
    exact Prod.ext (by simp only [Prod.fst_neg, Prod.snd_neg]; module) rfl

theorem billiardIn_neg (ε t : ℝ) (p : Space3 × Space3) :
    billiardIn ε t (-p) = -billiardIn ε t p := by
  have hc : Hits ε (-p).1 (-p).2 ∧ hitTime ε (-p).1 (-p).2 < t
      ↔ Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 < t := by
    rw [Prod.fst_neg, Prod.snd_neg, hits_neg, hitTime_neg]
  unfold billiardIn
  by_cases h : Hits ε p.1 p.2 ∧ hitTime ε p.1 p.2 < t
  · rw [ite_eq_left h, ite_eq_left (hc.2 h)]
    simp only [Prod.fst_neg, Prod.snd_neg, reflect_hitNormal_neg]
  · rw [ite_eq_right h, ite_eq_right (mt hc.1 h), Prod.snd_neg]

/-! ## Measurability -/

theorem measurableSet_hits (ε : ℝ) : MeasurableSet {p : Space3 × Space3 | Hits ε p.1 p.2} := by
  have h1 : Continuous fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct; fun_prop
  have h2 : Continuous fun p : Space3 × Space3 => p.2 ⬝ᵥ p.2 := by
    unfold dotProduct; fun_prop
  have h3 : Continuous fun p : Space3 × Space3 => p.1 ⬝ᵥ p.1 := by
    unfold dotProduct; fun_prop
  exact (measurableSet_lt h1.measurable measurable_const).inter
    (measurableSet_le (h2.measurable.mul (h3.measurable.sub_const _))
      (h1.measurable.pow_const 2))

theorem measurable_hitTime (ε : ℝ) : Measurable fun p : Space3 × Space3 => hitTime ε p.1 p.2 := by
  unfold hitTime dotProduct
  fun_prop

theorem measurable_hitNormal (ε : ℝ) :
    Measurable fun p : Space3 × Space3 => hitNormal ε p.1 p.2 := by
  unfold hitNormal
  exact (measurable_fst.add ((measurable_hitTime ε).smul measurable_snd)).const_smul ε⁻¹

theorem measurable_billiard (ε t : ℝ) : Measurable (billiard ε t) := by
  have hτ := measurable_hitTime ε
  have hr : Measurable fun p : Space3 × Space3 => reflect (hitNormal ε p.1 p.2) p.2 :=
    measurable_reflect.comp ((measurable_hitNormal ε).prodMk measurable_snd)
  classical
  unfold billiard
  refine Measurable.ite ((measurableSet_hits ε).inter (measurableSet_le hτ measurable_const))
    (Measurable.prodMk ?_ hr) (by fun_prop)
  exact (measurable_fst.add (hτ.smul measurable_snd)).add ((measurable_const.sub hτ).smul hr)

end PhysicsMath.Mathematics
