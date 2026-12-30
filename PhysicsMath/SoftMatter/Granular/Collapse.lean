module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import PhysicsMath.Mathematics.PositiveRecurrence

/-!
# Inelastic collapse of three particles on a line

Three equal point particles move on a line and collide with the coefficient of restitution `e`.
Let `a` and `b` be the speeds with which the left and the right pair approach each other, and `g₁`,
`g₂` the two gaps. McNamara and Young: **for `e < 7 - 4√3` there are initial conditions with
infinitely many collisions in a finite time; for `e > 7 - 4√3` there is no motion with infinitely
many collisions.**

## Physical assumptions
The particles are points of equal mass on a line, they move freely between collisions, and in a
collision of two of them the momentum is conserved and their relative velocity is reversed and
multiplied by `e` (`collide1D`). These are inputs that describe the system. Collisions of all
three at once are not described by this law; a motion is a sequence of collisions of two
particles, each of which approach each other.

## Main definitions
- `collide1D e v₁ v₂`: the velocities after a collision
- `collideClosing e left w`: its action on the two closing speeds
- `ThreeBallMotion e`: a motion with infinitely many collisions

## Main results
- `closing_collide1D`
- `exists_collapse`: collapse for `0 < e < 7 - 4√3`
- `isEmpty_threeBallMotion`: finitely many collisions for `7 - 4√3 < e ≤ 1`

## Not covered
The boundary value `e = 7 - 4√3`; more than three particles; the perfectly inelastic case `e = 0`,
in which the particles stick together.

## References
- S. McNamara, W. R. Young, *Inelastic collapse and clumping in a one-dimensional granular
  medium*, Phys. Fluids A **4**, 496 (1992)
-/

@[expose] public section

open Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Granular

variable {e : ℝ}

/-- The velocities of two equal particles on a line after a collision with the coefficient of
restitution `e`. -/
noncomputable def collide1D (e v₁ v₂ : ℝ) : ℝ × ℝ :=
  (v₁ - (1 + e) / 2 * (v₁ - v₂), v₂ + (1 + e) / 2 * (v₁ - v₂))

/-- The momentum is conserved and the relative velocity is multiplied by `-e`. -/
theorem collide1D_spec (e v₁ v₂ : ℝ) :
    (collide1D e v₁ v₂).1 + (collide1D e v₁ v₂).2 = v₁ + v₂ ∧
      (collide1D e v₁ v₂).1 - (collide1D e v₁ v₂).2 = -e * (v₁ - v₂) := by
  constructor <;> simp only [collide1D] <;> ring

/-- The closing speeds `(a, b)` of the two pairs after a collision of the left pair
(`left = true`) or of the right pair. -/
noncomputable def collideClosing (e : ℝ) (left : Bool) (w : ℝ × ℝ) : ℝ × ℝ :=
  if left then (-e * w.1, w.2 + (1 + e) / 2 * w.1) else (w.1 + (1 + e) / 2 * w.2, -e * w.2)

/-- The action of a collision on the closing speeds follows from the velocities of three
particles. -/
theorem closing_collide1D (e v₁ v₂ v₃ : ℝ) :
    collideClosing e true (v₁ - v₂, v₂ - v₃)
        = ((collide1D e v₁ v₂).1 - (collide1D e v₁ v₂).2, (collide1D e v₁ v₂).2 - v₃) ∧
      collideClosing e false (v₁ - v₂, v₂ - v₃)
        = (v₁ - (collide1D e v₂ v₃).1, (collide1D e v₂ v₃).1 - (collide1D e v₂ v₃).2) := by
  constructor <;> simp only [collideClosing, collide1D, ite_true, Bool.false_eq_true, ite_false,
    Prod.mk.injEq] <;> constructor <;> ring

/-- A motion of three particles with infinitely many collisions. The `k`-th collision happens at
the time `time k`. -/
structure ThreeBallMotion (e : ℝ) where
  /-- The time of a collision. -/
  time : ℕ → ℝ
  /-- The two gaps at the time of a collision. -/
  gap : ℕ → ℝ × ℝ
  /-- The closing speeds just before a collision. -/
  vel : ℕ → ℝ × ℝ
  /-- Whether the left pair collides. -/
  left : ℕ → Bool
  /-- The colliding particles touch. -/
  touch : ∀ k, (if left k then (gap k).1 else (gap k).2) = 0
  /-- The particles do not pass through each other. -/
  gap_nonneg : ∀ k, 0 ≤ (gap k).1 ∧ 0 ≤ (gap k).2
  /-- The colliding particles approach each other. -/
  approach : ∀ k, 0 < if left k then (vel k).1 else (vel k).2
  /-- The law of collisions. -/
  collide : ∀ k, vel (k + 1) = collideClosing e (left k) (vel k)
  /-- Free flight between collisions: the gaps shrink with the closing speeds. -/
  flight : ∀ k, gap (k + 1) = gap k - (time (k + 1) - time k) • vel (k + 1)
  /-- The collisions happen one after the other. -/
  time_le : ∀ k, time k ≤ time (k + 1)

/-- Collisions of the two pairs alternate. -/
theorem ThreeBallMotion.left_succ (m : ThreeBallMotion e) (he : 0 ≤ e) (k : ℕ) :
    m.left (k + 1) = !m.left k := by
  have h0 := m.approach k
  have h1 := m.approach (k + 1)
  rw [m.collide k] at h1
  cases h : m.left k <;> cases h' : m.left (k + 1) <;>
    simp [h, h', collideClosing] at h0 h1 ⊢ <;> nlinarith [mul_nonneg he h0.le]

/-- **For `e > 7 - 4√3` there is no motion with infinitely many collisions.** -/
theorem isEmpty_threeBallMotion (h : 7 - 4 * √3 < e) (h1 : e ≤ 1) :
    IsEmpty (ThreeBallMotion e) := by
  refine ⟨fun m => ?_⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have he : 0 < e := by linarith
  have disc : ((1 + e) ^ 2 / 4 - 2 * e) ^ 2 < 4 * e ^ 2 := by
    have h5 : e ^ 2 - 14 * e + 1 < 0 := by
      have h6 : (e - (7 - 4 * √3)) * (e - (7 + 4 * √3)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith [Real.sqrt_nonneg 3])
      linear_combination h6 + 16 * h3
    nlinarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < (1 + e) ^ 2) h5]
  obtain ⟨k₀, hk₀⟩ : ∃ k, m.left k = true := by
    cases h0 : m.left 0
    · exact ⟨1, by rw [m.left_succ he.le, h0]; rfl⟩
    · exact ⟨0, h0⟩
  have even : ∀ j, m.left (k₀ + 2 * j) = true := by
    intro j
    induction j with
    | zero => exact hk₀
    | succ j ih =>
      rw [show k₀ + 2 * (j + 1) = k₀ + 2 * j + 1 + 1 by ring, m.left_succ he.le,
        m.left_succ he.le, ih]
      rfl
  have two : ∀ j, m.vel (k₀ + 2 * (j + 1))
      = collideClosing e false (collideClosing e true (m.vel (k₀ + 2 * j))) := by
    intro j
    rw [show k₀ + 2 * (j + 1) = k₀ + 2 * j + 1 + 1 by ring, m.collide, m.collide,
      m.left_succ he.le, even]
    rfl
  refine not_forall_pos_of_recurrence (x := fun j => (m.vel (k₀ + 2 * j)).1) disc (fun j => ?_)
    fun j => ?_
  · simp only [two (j + 1), two j, collideClosing, ite_true, Bool.false_eq_true, ite_false]
    ring
  · simpa [even j] using m.approach (k₀ + 2 * j)

/-- The motion built from an eigenvector of two successive collisions, with the eigenvalue
`l`. -/
private theorem exists_motion_of_root {l : ℝ} (he : 0 < e) (hl : e < l)
    (hroot : l ^ 2 - ((1 + e) ^ 2 / 4 - 2 * e) * l + e ^ 2 = 0)
    (hb : l < (1 + e) ^ 2 / 4 - e) :
    ∃ m : ThreeBallMotion e, StrictMono m.time ∧ ∃ T, Tendsto m.time atTop (𝓝 T) := by
  have hl0 : 0 < l := he.trans hl
  set β := (1 + e) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  set b := (l + e - β ^ 2) / β with hbdef
  set c := (l + e) / β with hcdef
  have hc : 0 < c := by positivity
  have hb0 : b < 0 := div_neg_of_neg_of_pos (by rw [hβ]; linear_combination hb) hβ0
  have hbc : b + β = c := by
    rw [hbdef, hcdef]
    field_simp
    ring
  have hbl : -b * l = e * c := by
    rw [hbdef, hcdef]
    field_simp
    rw [hβ]
    linear_combination -hroot
  have hrow : -e + β * c = l := by
    rw [hcdef]
    field_simp
    ring
  set ρ := (e / l) ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := pow_lt_one₀ (div_pos he hl0).le ((div_lt_one hl0).2 hl) two_ne_zero
  set q := e ^ 2 / l with hq
  have hq0 : 0 < q := by positivity
  have hqρ : q = ρ * l := by
    rw [hq, hρ]
    field_simp
  set τ := (1 + e / l) / c with hτ
  set S : ℕ → ℝ := fun j => τ * ∑ i ∈ Finset.range j, ρ ^ i with hS
  set time : ℕ → ℝ := fun k => S (k / 2) + if k % 2 = 0 then 0 else ρ ^ (k / 2) / c with htime
  set gap : ℕ → ℝ × ℝ := fun k =>
    if k % 2 = 0 then (0, q ^ (k / 2)) else (e * q ^ (k / 2) / c, 0) with hgap
  set vel : ℕ → ℝ × ℝ := fun k =>
    if k % 2 = 0 then (l ^ (k / 2), l ^ (k / 2) * b)
    else (l ^ (k / 2) * -e, l ^ (k / 2) * c) with hvel
  have ev : ∀ j, time (2 * j) = S j ∧ gap (2 * j) = (0, q ^ j)
      ∧ vel (2 * j) = (l ^ j, l ^ j * b) := fun j => by
    simp [htime, hgap, hvel]
  have od : ∀ j, time (2 * j + 1) = S j + ρ ^ j / c ∧ gap (2 * j + 1) = (e * q ^ j / c, 0)
      ∧ vel (2 * j + 1) = (l ^ j * -e, l ^ j * c) := fun j => by
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    simp [htime, hgap, hvel, h1, h2]
  have next : ∀ j, 2 * j + 1 + 1 = 2 * (j + 1) := fun j => by ring
  have Sstep : ∀ j, S (j + 1) = S j + ρ ^ j / c + ρ ^ j * (e / l) / c := fun j => by
    simp only [hS, Finset.sum_range_succ, hτ]
    ring
  have qρ : ∀ j : ℕ, q ^ j = ρ ^ j * l ^ j := fun j => by rw [hqρ, mul_pow]
  have mono : StrictMono time := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [(ev j).1, (od j).1]
      exact lt_add_of_pos_right _ (by positivity)
    · rw [(od j).1, next, (ev _).1, Sstep]
      exact lt_add_of_pos_right _ (by positivity)
  refine ⟨⟨time, gap, vel, fun k => decide (k % 2 = 0), fun k => ?_, fun k => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_, fun k => (mono (Nat.lt_succ_self k)).le⟩, mono, ?_⟩
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · simp [(ev j).2.1]
    · simp [(od j).2.1, Nat.add_mod]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [(ev j).2.1]
      exact ⟨le_rfl, by positivity⟩
    · rw [(od j).2.1]
      exact ⟨by positivity, le_rfl⟩
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · simp [(ev j).2.2, pow_pos hl0]
    · simp [(od j).2.2, Nat.add_mod, mul_pos (pow_pos hl0 j) hc]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h2 : decide (2 * j % 2 = 0) = true := by simp
      rw [(od j).2.2, (ev j).2.2, h2]
      simp only [collideClosing, ite_true, Prod.mk.injEq, ← hβ]
      exact ⟨by ring, by rw [← hbc]; ring⟩
    · have h2 : decide ((2 * j + 1) % 2 = 0) = false := by simp [Nat.add_mod]
      rw [next, (ev _).2.2, (od j).2.2, h2]
      simp only [collideClosing, Bool.false_eq_true, ite_false, Prod.mk.injEq, ← hβ, pow_succ]
      refine ⟨by linear_combination -(l ^ j) * hrow, by linear_combination -(l ^ j) * hbl⟩
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [(od j).2.1, (ev j).2.1, (od j).1, (ev j).1, (od j).2.2, add_sub_cancel_left]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq, qρ]
      have hcc : c / c = 1 := div_self hc.ne'
      exact ⟨by ring, by linear_combination (ρ ^ j * l ^ j) * hcc⟩
    · rw [next, (ev _).2.1, (od j).2.1, (ev _).1, (od j).1, (ev _).2.2, Sstep,
        add_sub_cancel_left]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq, pow_succ, qρ]
      have hel : e / l * l = e := div_mul_cancel₀ _ hl0.ne'
      have hqb : q = -e * b / c := by
        rw [hq, eq_div_iff hc.ne', div_mul_eq_mul_div, div_eq_iff hl0.ne']
        linear_combination (-e) * hbl
      refine ⟨by linear_combination (ρ ^ j * l ^ j / c) * hel, ?_⟩
      have hρl : ρ * l = -e * b / c := hqρ.symm.trans hqb
      linear_combination (ρ ^ j * l ^ j) * hρl + (ρ ^ j * l ^ j * b / c) * hel
  · have lim : Tendsto S atTop (𝓝 (τ * (1 - ρ)⁻¹)) :=
      (hasSum_geometric_of_lt_one hρ0.le hρ1).tendsto_sum_nat.const_mul τ
    have half : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
      Nat.tendsto_div_const_atTop two_ne_zero
    have rest : Tendsto (fun k : ℕ => if k % 2 = 0 then 0 else ρ ^ (k / 2) / c) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ρ ^ (k / 2) / c) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp half).div_const c
      refine squeeze_zero (fun k => ?_) (fun k => ?_) h0
      · split_ifs
        exacts [le_rfl, by positivity]
      · split_ifs
        exacts [by positivity, le_rfl]
    have := (lim.comp half).add rest
    rw [add_zero] at this
    exact ⟨_, this⟩

/-- **Inelastic collapse**: for `0 < e < 7 - 4√3` there are motions with infinitely many
collisions in a finite time. -/
theorem exists_collapse (he : 0 < e) (h : e < 7 - 4 * √3) :
    ∃ m : ThreeBallMotion e, StrictMono m.time ∧ ∃ T, Tendsto m.time atTop (𝓝 T) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : 3 / 2 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  set T := (1 + e) ^ 2 / 4 - 2 * e with hT
  have gt : 2 * e < T := by
    have h5 : 0 < (e - (7 - 4 * √3)) * (e - (7 + 4 * √3)) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h6 : 0 < e ^ 2 - 14 * e + 1 := by linear_combination h5 - 16 * h3
    rw [hT]
    linear_combination (1 / 4 : ℝ) * h6
  have disc : 0 < T ^ 2 - 4 * e ^ 2 := by nlinarith
  set s := √(T ^ 2 - 4 * e ^ 2) with hs
  have hs2 : s ^ 2 = T ^ 2 - 4 * e ^ 2 := Real.sq_sqrt disc.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsT : s ≤ T := by
    rw [hs, Real.sqrt_le_left (by linarith)]
    nlinarith
  refine exists_motion_of_root (l := (T + s) / 2) he (by linarith) ?_ (by linarith)
  rw [← hT]
  linear_combination (1 / 4 : ℝ) * hs2

end PhysicsMath.SoftMatter.Granular
