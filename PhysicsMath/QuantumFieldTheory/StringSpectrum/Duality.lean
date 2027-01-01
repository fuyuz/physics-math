module

public import PhysicsMath.QuantumFieldTheory.StringSpectrum.Levels
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Duality of the closed string on a circle

A closed string with one direction of space a circle of radius `R` has a momentum `n/R` around the
circle and can wind `w` times around it. With `p_L = n/R + wR/α'` and `p_R = n/R - wR/α'` the two
conditions on physical states are `m² = p_R² + 4(N - 1)/α' = p_L² + 4(Ñ - 1)/α'`, where `N`, `Ñ`
are the levels of the two sets of oscillators. **Sign convention:** `N` goes with `p_R` and `Ñ`
with `p_L`, so that `N - Ñ = n w`. The spectrum for `R` and for `α'/R` is the same.

## Physical assumptions
The mass conditions of the closed string in `26` dimensions with `24` transverse oscillators of each
kind, quoted as the definition of the model: they are not derived here from the action. No
experiment has confirmed that there are such strings.

## Main definitions
- `ClosedState`: momentum, winding and the occupation numbers of the two sets of oscillators
- `IsPhysical s`: `N - Ñ = n w`
- `massSq α R s = (n/R)² + (wR/α)² + (2/α)(N + Ñ - 2)`

## Main results
- `massShell_iff`: the two conditions are `m² = massSq` and `N - Ñ = n w`
- `dualityEquiv`: **duality** `R ↔ α'/R` with `n ↔ w`, state by state, at every mass
- `massless_selfDual`: at `R = √α'` there are four massless solutions with `|n| = |w| = 1`
- `massSq_pos_of_ne`: for other radii these states are massive
- `ncard_massless_selfDual`: with the polarizations they are `96 = 4 · 24` states. These are read
  as four vectors (of `23` polarizations) and four scalars; this reading is not proved here

## Not covered
The other massless states (those with `n = w = 0`, and with `|n| = 2`, `w = 0`, …), the gauge group
that the vectors form, compactification on tori.

## References
- K. Kikkawa, M. Yamasaki, *Casimir effects in superstring theories*, Phys. Lett. B **149**, 357
  (1984), doi 10.1016/0370-2693(84)90423-4
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.StringSpectrum

open Real

/-- Occupation numbers of `24` transverse oscillators. -/
abbrev Occupation := (Fin 24 × ℕ) →₀ ℕ

/-- The level `N = ∑ a (i, k) (k + 1)`. -/
def level (a : Occupation) : ℕ := Finsupp.weight (fun x : Fin 24 × ℕ => x.2 + 1) a

/-- A state of the closed string on a circle. -/
structure ClosedState where
  /-- The momentum around the circle in units of `1/R`. -/
  n : ℤ
  /-- The winding number. -/
  w : ℤ
  /-- The first set of oscillators, of level `N`. -/
  a : Occupation
  /-- The second set of oscillators, of level `Ñ`. -/
  b : Occupation

/-- The matching of the levels, `N - Ñ = n w`. -/
def IsPhysical (s : ClosedState) : Prop := (level s.a : ℤ) - level s.b = s.n * s.w

/-- The square of the mass of a state, `(n/R)² + (wR/α)² + (2/α)(N + Ñ - 2)`. -/
def massSq (α R : ℝ) (s : ClosedState) : ℝ :=
  (s.n / R) ^ 2 + (s.w * R / α) ^ 2 + 2 / α * (level s.a + level s.b - 2)

/-- The two mass conditions are equivalent to the formula for the mass and the matching of the
levels. -/
theorem massShell_iff {α R : ℝ} (hα : α ≠ 0) (hR : R ≠ 0) (s : ClosedState) (M : ℝ) :
    (M = (s.n / R - s.w * R / α) ^ 2 + 4 / α * (level s.a - 1) ∧
      M = (s.n / R + s.w * R / α) ^ 2 + 4 / α * (level s.b - 1)) ↔
    M = massSq α R s ∧ IsPhysical s := by
  have match_iff : IsPhysical s ↔ (level s.a : ℝ) - level s.b - s.n * s.w = 0 := by
    rw [IsPhysical, sub_eq_zero]
    exact_mod_cast Iff.rfl
  have diff : (s.n / R - s.w * R / α) ^ 2 + 4 / α * (level s.a - 1)
      - ((s.n / R + s.w * R / α) ^ 2 + 4 / α * (level s.b - 1))
      = 4 / α * (level s.a - level s.b - s.n * s.w) := by
    field_simp
    ring
  have mean : massSq α R s = ((s.n / R - s.w * R / α) ^ 2 + 4 / α * (level s.a - 1)
      + ((s.n / R + s.w * R / α) ^ 2 + 4 / α * (level s.b - 1))) / 2 := by
    rw [massSq]
    ring
  have four : 4 / α ≠ 0 := div_ne_zero four_ne_zero hα
  rw [match_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [mean, ← h1, ← h2]; ring, ?_⟩
    rw [← h1, ← h2, sub_self, eq_comm] at diff
    exact (mul_eq_zero.1 diff).resolve_left four
  · rintro ⟨h1, h2⟩
    rw [h2, mul_zero, sub_eq_zero] at diff
    rw [mean, ← diff] at h1
    have : M = (s.n / R - s.w * R / α) ^ 2 + 4 / α * (level s.a - 1) := by
      rw [h1]
      ring
    exact ⟨this, this.trans diff⟩

/-- Exchange of momentum and winding. -/
def ClosedState.swap (s : ClosedState) : ClosedState := ⟨s.w, s.n, s.a, s.b⟩

theorem isPhysical_swap (s : ClosedState) : IsPhysical s.swap ↔ IsPhysical s := by
  unfold IsPhysical ClosedState.swap
  rw [mul_comm]

/-- The mass of the exchanged state at the radius `α/R` is the mass at the radius `R`. -/
theorem massSq_swap {α R : ℝ} (hα : α ≠ 0) (hR : R ≠ 0) (s : ClosedState) :
    massSq α (α / R) s.swap = massSq α R s := by
  have e1 : (s.w : ℝ) / (α / R) = s.w * R / α := by rw [div_div_eq_mul_div]
  have e2 : (s.n : ℝ) * (α / R) / α = s.n / R := by field_simp
  change (s.w / (α / R)) ^ 2 + (s.n * (α / R) / α) ^ 2 + 2 / α * (level s.a + level s.b - 2)
    = _
  rw [e1, e2, massSq, add_comm ((s.w * R / α) ^ 2)]

/-- **Duality**: the physical states of the mass `M` at the radius `R` correspond one to one to
those at the radius `α/R`, with momentum and winding exchanged. -/
def dualityEquiv {α R : ℝ} (hα : α ≠ 0) (hR : R ≠ 0) (M : ℝ) :
    {s : ClosedState // IsPhysical s ∧ massSq α R s = M}
      ≃ {s : ClosedState // IsPhysical s ∧ massSq α (α / R) s = M} where
  toFun s := ⟨s.1.swap, (isPhysical_swap _).2 s.2.1, (massSq_swap hα hR _).trans s.2.2⟩
  invFun s := ⟨s.1.swap, (isPhysical_swap _).2 s.2.1, by
    have h := massSq_swap hα (div_ne_zero hα hR) s.1
    rw [div_div_cancel₀ hα] at h
    exact h.trans s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The self-dual radius -/

private theorem massSq_unit {α R : ℝ} (hα : α ≠ 0) (hR : R ≠ 0) {s : ClosedState}
    (hn : |s.n| = 1) (hw : |s.w| = 1) :
    massSq α R s = (1 / R - R / α) ^ 2 + 2 / α * (level s.a + level s.b - 1) := by
  have n2 : (s.n : ℝ) ^ 2 = 1 := by
    have h : s.n ^ 2 = 1 := by rw [← sq_abs, hn, one_pow]
    exact_mod_cast h
  have w2 : (s.w : ℝ) ^ 2 = 1 := by
    have h : s.w ^ 2 = 1 := by rw [← sq_abs, hw, one_pow]
    exact_mod_cast h
  rw [massSq, div_pow, div_pow, mul_pow, n2, w2]
  field_simp
  ring

private theorem levels_add_of_unit {s : ClosedState} (h : IsPhysical s) (hn : |s.n| = 1)
    (hw : |s.w| = 1) : 1 ≤ level s.a + level s.b := by
  have h1 : |(level s.a : ℤ) - level s.b| = 1 := by
    rw [h, abs_mul, hn, hw, one_mul]
  rcases (abs_eq zero_le_one).1 h1 with h | h <;> omega

/-- **Massive for other radii**: if `R² ≠ α` every state with `|n| = |w| = 1` has a positive
mass squared. -/
theorem massSq_pos_of_ne {α R : ℝ} (hα : 0 < α) (hR : R ≠ 0) (hne : R ^ 2 ≠ α)
    {s : ClosedState} (h : IsPhysical s) (hn : |s.n| = 1) (hw : |s.w| = 1) :
    0 < massSq α R s := by
  rw [massSq_unit hα.ne' hR hn hw]
  have d : 1 / R - R / α ≠ 0 := by
    rw [sub_ne_zero, Ne, div_eq_div_iff hR hα.ne', one_mul, ← sq]
    exact hne.symm
  have l : (1 : ℝ) ≤ level s.a + level s.b := by exact_mod_cast levels_add_of_unit h hn hw
  have : 0 ≤ 2 / α * (level s.a + level s.b - 1) :=
    mul_nonneg (div_nonneg zero_le_two hα.le) (by linarith)
  have := sq_pos_of_ne_zero d
  linarith

private theorem massless_iff_levels {α : ℝ} (hα : 0 < α) {s : ClosedState} (hn : |s.n| = 1)
    (hw : |s.w| = 1) : massSq α (√α) s = 0 ↔ level s.a + level s.b = 1 := by
  have r : √α ≠ 0 := (sqrt_pos.2 hα).ne'
  have z : 1 / √α - √α / α = 0 := by
    rw [sub_eq_zero, div_eq_div_iff r hα.ne', one_mul, mul_self_sqrt hα.le]
  rw [massSq_unit hα.ne' r hn hw, z, zero_pow two_ne_zero, zero_add, mul_eq_zero,
    or_iff_right (div_ne_zero two_ne_zero hα.ne'), sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- The levels of a massless state at the self-dual radius: `(1, 0)` if `n w = 1` and `(0, 1)` if
`n w = -1`. -/
private theorem massless_levels {α : ℝ} (hα : 0 < α) {s : ClosedState} :
    (IsPhysical s ∧ |s.n| = 1 ∧ |s.w| = 1 ∧ massSq α (√α) s = 0) ↔
      |s.n| = 1 ∧ |s.w| = 1 ∧ (level s.a : ℤ) = (1 + s.n * s.w) / 2 ∧
        (level s.b : ℤ) = (1 - s.n * s.w) / 2 := by
  have unit : |s.n| = 1 → |s.w| = 1 → s.n * s.w = 1 ∨ s.n * s.w = -1 := fun hn hw =>
    (abs_eq zero_le_one).1 (by rw [abs_mul, hn, hw, one_mul])
  constructor
  · rintro ⟨h, hn, hw, m⟩
    have l := (massless_iff_levels hα hn hw).1 m
    unfold IsPhysical at h
    refine ⟨hn, hw, ?_, ?_⟩ <;> rcases unit hn hw with u | u <;> omega
  · rintro ⟨hn, hw, ha, hb⟩
    refine ⟨?_, hn, hw, (massless_iff_levels hα hn hw).2 ?_⟩
    · unfold IsPhysical
      rcases unit hn hw with u | u <;> omega
    · rcases unit hn hw with u | u <;> omega

/-- **Four massless solutions** at the self-dual radius: the momenta, windings and levels
`(n, w, N, Ñ)` with `|n| = |w| = 1`, `N - Ñ = n w` and `m² = 0` are `(1, 1, 1, 0)`,
`(-1, -1, 1, 0)`, `(1, -1, 0, 1)` and `(-1, 1, 0, 1)`. -/
theorem massless_selfDual {α : ℝ} (hα : 0 < α) :
    {q : ℤ × ℤ × ℕ × ℕ | |q.1| = 1 ∧ |q.2.1| = 1 ∧ (q.2.2.1 : ℤ) - q.2.2.2 = q.1 * q.2.1 ∧
        (q.1 / √α) ^ 2 + (q.2.1 * √α / α) ^ 2 + 2 / α * (q.2.2.1 + q.2.2.2 - 2) = 0}
      = {(1, 1, 1, 0), (-1, -1, 1, 0), (1, -1, 0, 1), (-1, 1, 0, 1)} := by
  have value : ∀ (n w : ℤ) (N M : ℕ), |n| = 1 → |w| = 1 →
      ((n / √α) ^ 2 + (w * √α / α) ^ 2 + 2 / α * (N + M - 2) = 0 ↔ N + M = 1) := by
    intro n w N M hn hw
    have n2 : (n : ℝ) ^ 2 = 1 := by
      have h : n ^ 2 = 1 := by rw [← sq_abs, hn, one_pow]
      exact_mod_cast h
    have w2 : (w : ℝ) ^ 2 = 1 := by
      have h : w ^ 2 = 1 := by rw [← sq_abs, hw, one_pow]
      exact_mod_cast h
    have e : (n / √α) ^ 2 + (w * √α / α) ^ 2 + 2 / α * (N + M - 2)
        = 2 / α * (N + M - 1) := by
      rw [div_pow, div_pow, mul_pow, n2, w2, sq_sqrt hα.le]
      have := hα.ne'
      field_simp
      ring
    rw [e, mul_eq_zero, or_iff_right (div_ne_zero two_ne_zero hα.ne'), sub_eq_zero]
    exact_mod_cast Iff.rfl
  ext ⟨n, w, N, M⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hn, hw, h, m⟩
    have l := (value n w N M hn hw).1 m
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl <;>
      rcases (abs_eq zero_le_one).1 hw with rfl | rfl <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩) <;>
    exact ⟨by simp, by simp, by simp, (value _ _ _ _ (by simp) (by simp)).2 rfl⟩

private theorem level_eq_zero_iff (a : Occupation) : level a = 0 ↔ a = 0 := by
  refine ⟨fun h => Finsupp.ext fun x => ?_, fun h => by rw [h, level, map_zero]⟩
  by_contra hx
  have := Finsupp.le_weight_of_ne_zero' (fun x : Fin 24 × ℕ => x.2 + 1) hx
  rw [level] at h
  omega

private theorem ncard_level (N : ℕ) : {a : Occupation | level a = N}.ncard
    = (levelStates 24 N).ncard :=
  rfl

/-- The massless states with `|n| = |w| = 1` at the self-dual radius are `96 = 4 · 24`: each of the
four solutions has one oscillator, in one of `24` directions. -/
theorem ncard_massless_selfDual {α : ℝ} (hα : 0 < α) :
    {s : ClosedState | IsPhysical s ∧ |s.n| = 1 ∧ |s.w| = 1 ∧ massSq α (√α) s = 0}.ncard
      = 96 := by
  set one := {a : Occupation | level a = 1} with hone
  have card1 : one.ncard = 24 := (ncard_level 1).trans ncard_levelStates_twentyFour.2.1
  have fin1 : one.Finite := (ncard_levelStates 24 (le_refl 1)).1
  set same : Set (ℤ × ℤ) := {(1, 1), (-1, -1)}
  set opposite : Set (ℤ × ℤ) := {(1, -1), (-1, 1)}
  let f : (ℤ × ℤ) × Occupation → ClosedState := fun p => ⟨p.1.1, p.1.2, p.2, 0⟩
  let g : (ℤ × ℤ) × Occupation → ClosedState := fun p => ⟨p.1.1, p.1.2, 0, p.2⟩
  have zero : level 0 = 0 := (level_eq_zero_iff 0).2 rfl
  have split : {s : ClosedState | IsPhysical s ∧ |s.n| = 1 ∧ |s.w| = 1 ∧ massSq α (√α) s = 0}
      = f '' (same ×ˢ one) ∪ g '' (opposite ×ˢ one) := by
    ext ⟨n, w, a, b⟩
    rw [Set.mem_ofPred_eq, massless_levels hα]
    simp only [Set.mem_union, Set.mem_image, Set.mem_prod, Prod.exists, f, g, same, opposite,
      hone, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      ClosedState.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hn, hw, ha, hb⟩
      rcases (abs_eq zero_le_one).1 hn with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 hw with rfl | rfl
      · exact Or.inl ⟨1, 1, a, ⟨by omega, by omega⟩, rfl, rfl, rfl,
          ((level_eq_zero_iff b).1 (by omega)).symm⟩
      · exact Or.inr ⟨1, -1, b, ⟨by omega, by omega⟩, rfl, rfl,
          ((level_eq_zero_iff a).1 (by omega)).symm, rfl⟩
      · exact Or.inr ⟨-1, 1, b, ⟨by omega, by omega⟩, rfl, rfl,
          ((level_eq_zero_iff a).1 (by omega)).symm, rfl⟩
      · exact Or.inl ⟨-1, -1, a, ⟨by omega, by omega⟩, rfl, rfl, rfl,
          ((level_eq_zero_iff b).1 (by omega)).symm⟩
    · rintro (⟨n', w', c, ⟨h, hc⟩, rfl, rfl, rfl, rfl⟩ |
        ⟨n', w', c, ⟨h, hc⟩, rfl, rfl, rfl, rfl⟩) <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc, zero]
  have injf : Function.Injective f := fun p q h => by
    simp only [f, ClosedState.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2.1
  have injg : Function.Injective g := fun p q h => by
    simp only [g, ClosedState.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2.2
  have disj : Disjoint (f '' (same ×ˢ one)) (g '' (opposite ×ˢ one)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩ ⟨q, ⟨_, _⟩, h⟩
    simp only [f, g, ClosedState.mk.injEq] at h
    rw [hone, Set.mem_ofPred_eq, ← h.2.2.1, zero] at hp
    exact zero_ne_one hp
  have two1 : same.ncard = 2 := Set.ncard_pair (by decide)
  have two2 : opposite.ncard = 2 := Set.ncard_pair (by decide)
  rw [split, Set.ncard_union_eq disj (((Set.toFinite same).prod fin1).image f)
    (((Set.toFinite opposite).prod fin1).image g), Set.ncard_image_of_injective _ injf,
    Set.ncard_image_of_injective _ injg, Set.ncard_prod, Set.ncard_prod, two1, two2, card1]

end PhysicsMath.QuantumFieldTheory.StringSpectrum
