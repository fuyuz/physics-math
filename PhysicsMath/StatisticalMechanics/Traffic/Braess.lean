module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Braess' paradox in springs and strings

A weight `F` hangs from the ceiling. From the ceiling a spring of stiffness `k` leads down to a
point `A`; from a point `B` a second such spring leads down to the weight. A short string of length
`s` joins `A` and `B`. Two further strings of length `ℓ` are slack: one from the ceiling to `B`,
one from `A` to the weight. For `F/k ≤ ℓ - s < 3F/(2k)` **cutting the short string lifts the
weight**: the springs, which were in series, are then in parallel.

This is the mechanical version, due to Cohen and Horowitz, of Braess' paradox of traffic, in which
a new road makes every way longer in equilibrium.

## Physical assumptions
The equilibrium is the minimum of the energy under the constraints that no string is longer than
its length. The springs obey Hooke's law and their unstretched length is neglected.

## Main definitions
- `springEnergy k F z` for the depths `z = (a, b, w)` of `A`, `B` and the weight
- `IsJoined ℓ s z`, `IsCut ℓ z`: the constraints with and without the short string

## Main results
- `isMinOn_joined`, `eq_of_isMinOn_joined`: the equilibrium with the string, at depth `2F/k + s`
- `isMinOn_cut`, `eq_of_isMinOn_cut`: without it, at depth `ℓ + F/(2k)`
- `braess_springs`: **cutting the string lifts the weight**

## Not covered
The road network.

## References
- J. E. Cohen, P. Horowitz, *Paradoxical behaviour of mechanical and electrical networks*,
  Nature **352**, 699 (1991)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {k F ℓ s : ℝ}

/-- The energy of the two springs and the weight, for the depths `z = (a, b, w)` of the two points
and of the weight below the ceiling. -/
noncomputable def springEnergy (k F : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  k / 2 * z.1 ^ 2 + k / 2 * (z.2.2 - z.2.1) ^ 2 - F * z.2.2

/-- The positions that all three strings allow. -/
def IsJoined (ℓ s : ℝ) (z : ℝ × ℝ × ℝ) : Prop :=
  z.2.1 - z.1 ≤ s ∧ z.2.1 ≤ ℓ ∧ z.2.2 - z.1 ≤ ℓ

/-- The positions allowed when the short string is cut. -/
def IsCut (ℓ : ℝ) (z : ℝ × ℝ × ℝ) : Prop := z.2.1 ≤ ℓ ∧ z.2.2 - z.1 ≤ ℓ

/-- The equilibrium with the short string: the springs are in series. -/
noncomputable def joinedState (k F s : ℝ) : ℝ × ℝ × ℝ := (F / k, F / k + s, 2 * (F / k) + s)

/-- The equilibrium without it: the springs are in parallel. -/
noncomputable def cutState (k F ℓ : ℝ) : ℝ × ℝ × ℝ := (F / (2 * k), ℓ, ℓ + F / (2 * k))

/-- The long strings are slack in the joined state. -/
theorem isJoined_joinedState (h : F / k ≤ ℓ - s) : IsJoined ℓ s (joinedState k F s) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [joinedState] <;> linarith

theorem isCut_cutState : IsCut ℓ (cutState k F ℓ) :=
  ⟨le_rfl, (add_sub_cancel_right ℓ (F / (2 * k))).le⟩

/-- With the string the energy exceeds that of the joined state by at least the squares of the
deviations of the two extensions. -/
private theorem joined_bound (hk : k ≠ 0) (hF : 0 ≤ F) {z : ℝ × ℝ × ℝ} (hz : IsJoined ℓ s z) :
    springEnergy k F (joinedState k F s)
        + (k / 2 * (z.1 - F / k) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / k) ^ 2)
      ≤ springEnergy k F z := by
  have e : springEnergy k F z - (springEnergy k F (joinedState k F s)
      + (k / 2 * (z.1 - F / k) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / k) ^ 2))
      = F * (s - (z.2.1 - z.1)) := by
    simp only [springEnergy, joinedState]
    field_simp
    ring
  linarith [mul_nonneg hF (sub_nonneg.2 hz.1)]

private theorem cut_bound (hk : k ≠ 0) (hF : 0 ≤ F) {z : ℝ × ℝ × ℝ} (hz : IsCut ℓ z) :
    springEnergy k F (cutState k F ℓ)
        + (k / 2 * (z.1 - F / (2 * k)) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / (2 * k)) ^ 2)
      ≤ springEnergy k F z := by
  have e : springEnergy k F z - (springEnergy k F (cutState k F ℓ)
      + (k / 2 * (z.1 - F / (2 * k)) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / (2 * k)) ^ 2))
      = F / 2 * (ℓ - (z.2.2 - z.1)) + F / 2 * (ℓ - z.2.1) := by
    simp only [springEnergy, cutState]
    field_simp
    ring
  linarith [mul_nonneg (div_nonneg hF zero_le_two) (sub_nonneg.2 hz.1),
    mul_nonneg (div_nonneg hF zero_le_two) (sub_nonneg.2 hz.2)]

theorem isMinOn_joined (hk : 0 < k) (hF : 0 ≤ F) :
    IsMinOn (springEnergy k F) {z | IsJoined ℓ s z} (joinedState k F s) := fun z hz => by
  refine le_trans (le_add_of_nonneg_right ?_) (joined_bound hk.ne' hF hz)
  positivity

theorem isMinOn_cut (hk : 0 < k) (hF : 0 ≤ F) :
    IsMinOn (springEnergy k F) {z | IsCut ℓ z} (cutState k F ℓ) := fun z hz => by
  refine le_trans (le_add_of_nonneg_right ?_) (cut_bound hk.ne' hF hz)
  positivity

private theorem eq_of_sq_add_sq_le {a b c : ℝ} (hk : 0 < k)
    (h : k / 2 * (a - c) ^ 2 + k / 2 * (b - c) ^ 2 ≤ 0) : a = c ∧ b = c := by
  have hk2 : 0 < k / 2 := half_pos hk
  have h1 := mul_nonneg hk2.le (sq_nonneg (a - c))
  have h2 := mul_nonneg hk2.le (sq_nonneg (b - c))
  have z : ∀ x : ℝ, k / 2 * x ^ 2 = 0 → x = 0 := fun x hx =>
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hx).resolve_left hk2.ne')
  exact ⟨sub_eq_zero.1 (z _ (by linarith)), sub_eq_zero.1 (z _ (by linarith))⟩

/-- The joined state is the only equilibrium with the string. -/
theorem eq_of_isMinOn_joined (hk : 0 < k) (hF : 0 < F) (h : F / k ≤ ℓ - s) {z : ℝ × ℝ × ℝ}
    (hz : IsJoined ℓ s z) (hmin : IsMinOn (springEnergy k F) {z | IsJoined ℓ s z} z) :
    z = joinedState k F s := by
  have hle := hmin (isJoined_joinedState h)
  have hb := joined_bound hk.ne' hF.le hz
  obtain ⟨h1, h2⟩ := eq_of_sq_add_sq_le hk
    (show k / 2 * (z.1 - F / k) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / k) ^ 2 ≤ 0 by
      linarith [show springEnergy k F z ≤ springEnergy k F (joinedState k F s) from hle])
  -- the short string is taut
  have htaut : z.2.1 - z.1 = s := by
    have he : springEnergy k F z - springEnergy k F (joinedState k F s)
        = F * (s - (z.2.1 - z.1)) := by
      have hb' : z.2.2 = z.2.1 + F / k := by linarith
      simp only [springEnergy, joinedState, h1, hb']
      field_simp
      ring
    have : F * (s - (z.2.1 - z.1)) ≤ 0 := he ▸ sub_nonpos.2 hle
    linarith [hz.1, nonpos_of_mul_nonpos_right this hF]
  refine Prod.ext h1 (Prod.ext ?_ ?_) <;> simp only [joinedState] <;> linarith

/-- The parallel state is the only equilibrium without the string. -/
theorem eq_of_isMinOn_cut (hk : 0 < k) (hF : 0 < F) {z : ℝ × ℝ × ℝ} (hz : IsCut ℓ z)
    (hmin : IsMinOn (springEnergy k F) {z | IsCut ℓ z} z) : z = cutState k F ℓ := by
  have hle : springEnergy k F z ≤ springEnergy k F (cutState k F ℓ) := hmin isCut_cutState
  have hb := cut_bound hk.ne' hF.le hz
  obtain ⟨h1, h2⟩ := eq_of_sq_add_sq_le hk
    (show k / 2 * (z.1 - F / (2 * k)) ^ 2 + k / 2 * (z.2.2 - z.2.1 - F / (2 * k)) ^ 2 ≤ 0 by
      linarith)
  -- both long strings are taut
  have he : springEnergy k F z - springEnergy k F (cutState k F ℓ) = F * (ℓ - z.2.1) := by
    have hw : z.2.2 = z.2.1 + F / (2 * k) := by linarith
    simp only [springEnergy, cutState, h1, hw]
    field_simp
    ring
  have : F * (ℓ - z.2.1) ≤ 0 := he ▸ sub_nonpos.2 hle
  have h3 : z.2.1 = ℓ := le_antisymm hz.1 (by linarith [nonpos_of_mul_nonpos_right this hF])
  refine Prod.ext h1 (Prod.ext h3 ?_)
  simp only [cutState]
  linarith

/-- **Braess' paradox**: cutting the short string lifts the weight. -/
theorem braess_springs (hk : 0 < k) (h₁ : F / k ≤ ℓ - s) (h₂ : ℓ - s < 3 * F / (2 * k))
    {z z' : ℝ × ℝ × ℝ} (hz : IsJoined ℓ s z)
    (hmin : IsMinOn (springEnergy k F) {z | IsJoined ℓ s z} z) (hz' : IsCut ℓ z')
    (hmin' : IsMinOn (springEnergy k F) {z | IsCut ℓ z} z') : z'.2.2 < z.2.2 := by
  have e : 3 * F / (2 * k) = F / k + F / (2 * k) := by
    field_simp
    ring
  have e' : F / k = 2 * (F / (2 * k)) := by
    field_simp
  have hF : 0 < F := by
    have : 0 < F / (2 * k) := by linarith
    exact (div_pos_iff_of_pos_right (mul_pos two_pos hk)).1 this
  rw [eq_of_isMinOn_joined hk hF h₁ hz hmin, eq_of_isMinOn_cut hk hF hz' hmin']
  simp only [joinedState, cutState]
  linarith

end PhysicsMath.StatisticalMechanics.Traffic
