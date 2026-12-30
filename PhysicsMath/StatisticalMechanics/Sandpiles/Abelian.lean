module

public import PhysicsMath.StatisticalMechanics.Sandpiles.Toppling

/-!
# The abelian property: the order of the topplings does not matter

Two legal sequences of topplings that end in a stable configuration topple every site equally often
and end in the same configuration. The number of topplings of a site is the smallest one with
which a stable configuration can be reached at all.

## Physical assumptions
The rule of toppling of `Toppling.lean`, an input that describes a model. The order in which
unstable sites topple is not part of the model, and the results show that nothing depends on it.

## Main definitions
- `odometer Δ η x`: how often the site `x` topples in the avalanche of `η`
- `stabilize Δ η`: the stable configuration at the end of the avalanche

## Main results
- `IsLegal.counts_le`: the least action principle
- `exists_isLegal_isStable`: every configuration can be stabilized
- `IsLegal.counts_eq_odometer`, `IsLegal.topple_eq_stabilize`: the abelian property
- `odometer_le`: an avalanche does not do more than necessary
- `odometer_add`, `stabilize_add`: grains may be added before or after the avalanche

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- A. Björner, L. Lovász, P. W. Shor, *Chip-firing Games on Graphs*, Eur. J. Comb. **12**, 283 (1991)
- A. Fey, L. Levine, Y. Peres, *Growth Rates and Explosions in Sandpiles*, J. Stat. Phys. **138**,
  143 (2010)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {η ξ v : V → ℤ} {l : List V}

/-- **The least action principle**: a legal sequence of topplings never topples a site more often
than any way of reaching a stable configuration does. -/
theorem IsLegal.counts_le (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (h : IsLegal Δ η l)
    (hv : 0 ≤ v) (hs : IsStable Δ (topple Δ η v)) : counts l ≤ v := by
  induction l generalizing η v with
  | nil => simpa [counts_nil] using hv
  | cons x l ih =>
    have hvx : 1 ≤ v x := by
      by_contra h0
      have h1 : v x = 0 := le_antisymm (by omega) (hv x)
      have h2 : (v ᵥ* Δ) x ≤ 0 := sum_nonpos fun y _ => by
        rcases eq_or_ne y x with rfl | hy
        · simp [h1]
        · exact mul_nonpos_of_nonneg_of_nonpos (hv y) (hΔ y x hy)
      have h3 := hs x
      rw [topple, Pi.sub_apply] at h3
      have := h.1
      omega
    have hw : (0 : V → ℤ) ≤ v - Pi.single x 1 := fun y => by
      rcases eq_or_ne y x with rfl | hy
      · simpa using hvx
      · simpa [hy] using hv y
    have := ih h.2 hw (by
      rwa [← topple_single, topple_topple, add_sub_cancel])
    rw [counts_cons]
    exact add_comm (counts l) _ ▸ le_sub_iff_add_le.1 this

/-- **Every configuration can be stabilized** by a legal sequence of topplings. -/
theorem exists_isLegal_isStable (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) :
    ∃ l, IsLegal Δ η l ∧ IsStable Δ (topple Δ η (counts l)) := by
  by_contra h
  push Not at h
  have key : ∀ n : ℕ, ∃ l, IsLegal Δ η l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], trivial, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      have := h l hl
      simp only [IsStable, not_forall, not_lt] at this
      obtain ⟨x, hx⟩ := this
      exact ⟨l ++ [x], isLegal_append.2 ⟨hl, hx, trivial⟩, by simp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ x, (η x : ℝ) * meanSize Δ x)
  obtain ⟨l, hl, rfl⟩ := key n
  exact (hl.length_le hΔ hη).not_gt hn

open scoped Classical in
/-- The **odometer**: how often every site topples when `η` is stabilized. It is `0` if no legal
sequence stabilizes `η`, which does not happen for `η ≥ 0` (`exists_isLegal_isStable`). -/
noncomputable def odometer (Δ : Matrix V V ℤ) (η : V → ℤ) : V → ℤ :=
  if h : ∃ l, IsLegal Δ η l ∧ IsStable Δ (topple Δ η (counts l)) then counts h.choose else 0

/-- The stable configuration at the end of the avalanche of `η`. -/
noncomputable def stabilize (Δ : Matrix V V ℤ) (η : V → ℤ) : V → ℤ := topple Δ η (odometer Δ η)

/-- **The abelian property, numbers of topplings**: every stabilizing legal sequence topples each
site as often as the odometer says. -/
theorem IsLegal.counts_eq_odometer (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (h : IsLegal Δ η l)
    (hs : IsStable Δ (topple Δ η (counts l))) : counts l = odometer Δ η := by
  have hex : ∃ l, IsLegal Δ η l ∧ IsStable Δ (topple Δ η (counts l)) := ⟨l, h, hs⟩
  rw [odometer, dite_eq_left hex]
  obtain ⟨h', hs'⟩ := hex.choose_spec
  exact le_antisymm (h.counts_le hΔ (counts_nonneg _) hs') (h'.counts_le hΔ (counts_nonneg _) hs)

/-- **The abelian property, final configuration**. -/
theorem IsLegal.topple_eq_stabilize (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (h : IsLegal Δ η l)
    (hs : IsStable Δ (topple Δ η (counts l))) : topple Δ η (counts l) = stabilize Δ η := by
  rw [stabilize, ← h.counts_eq_odometer hΔ hs]

/-- The odometer and the final configuration belong to one stabilizing legal sequence. -/
theorem exists_isLegal_counts_eq_odometer (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) :
    ∃ l, IsLegal Δ η l ∧ IsStable Δ (stabilize Δ η) ∧ counts l = odometer Δ η := by
  obtain ⟨l, hl, hs⟩ := exists_isLegal_isStable hΔ hη
  have h := hl.counts_eq_odometer hΔ.offDiag_nonpos hs
  exact ⟨l, hl, by rwa [stabilize, ← h], h⟩

theorem isStable_stabilize (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) :
    IsStable Δ (stabilize Δ η) :=
  (exists_isLegal_counts_eq_odometer hΔ hη).choose_spec.2.1

theorem odometer_nonneg (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) : 0 ≤ odometer Δ η := by
  obtain ⟨l, -, -, h⟩ := exists_isLegal_counts_eq_odometer hΔ hη
  exact h ▸ counts_nonneg l

theorem stabilize_nonneg (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) : 0 ≤ stabilize Δ η := by
  obtain ⟨l, hl, -, h⟩ := exists_isLegal_counts_eq_odometer hΔ hη
  rw [stabilize, ← h]
  exact hl.nonneg hΔ.offDiag_nonpos hη

/-- **An avalanche does not do more than necessary**: the odometer is the smallest number of
topplings that leads to a stable configuration. -/
theorem odometer_le (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hs : IsStable Δ (topple Δ η v)) : odometer Δ η ≤ v := by
  obtain ⟨l, hl, -, h⟩ := exists_isLegal_counts_eq_odometer hΔ hη
  exact h ▸ hl.counts_le hΔ.offDiag_nonpos hv hs

/-- A stable configuration does not topple. -/
theorem odometer_of_isStable (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (hs : IsStable Δ η) :
    odometer Δ η = 0 := by
  have h : IsLegal Δ η [] := trivial
  rw [← h.counts_eq_odometer hΔ (by simpa [counts_nil] using hs), counts_nil]

theorem stabilize_of_isStable (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (hs : IsStable Δ η) :
    stabilize Δ η = η := by
  rw [stabilize, odometer_of_isStable hΔ hs, topple_zero]

/-- An avalanche can be started by any legal sequence; the rest follows. -/
theorem IsLegal.odometer_eq_add (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (h : IsLegal Δ η l) :
    odometer Δ η = counts l + odometer Δ (topple Δ η (counts l)) := by
  obtain ⟨l', hl', hs, hc⟩ :=
    exists_isLegal_counts_eq_odometer hΔ (h.nonneg hΔ.offDiag_nonpos hη)
  have h2 : IsStable Δ (topple Δ η (counts (l ++ l'))) := by
    rwa [counts_append, ← topple_topple, hc]
  rw [← (isLegal_append.2 ⟨h, hl'⟩).counts_eq_odometer hΔ.offDiag_nonpos h2, counts_append, hc]

theorem IsLegal.stabilize_eq (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (h : IsLegal Δ η l) :
    stabilize Δ η = stabilize Δ (topple Δ η (counts l)) := by
  rw [stabilize, h.odometer_eq_add hΔ hη, ← topple_topple, stabilize]

/-- **Grains may be added after the avalanche**: the numbers of topplings add up. -/
theorem odometer_add (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    odometer Δ (η + ξ) = odometer Δ η + odometer Δ (stabilize Δ η + ξ) := by
  obtain ⟨l, hl, -, hc⟩ := exists_isLegal_counts_eq_odometer hΔ hη
  have h := (hl.mono (le_add_of_nonneg_right hξ)).odometer_eq_add hΔ (add_nonneg hη hξ)
  have e : topple Δ (η + ξ) (counts l) = stabilize Δ η + ξ := by
    rw [hc, stabilize, topple, topple, sub_add_eq_add_sub]
  rwa [e, hc] at h

theorem stabilize_add (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    stabilize Δ (stabilize Δ η + ξ) = stabilize Δ (η + ξ) := by
  rw [stabilize, stabilize, stabilize, odometer_add hΔ hη hξ, ← topple_topple]
  congr 1
  rw [topple, topple, sub_add_eq_add_sub]

end PhysicsMath.StatisticalMechanics.Sandpiles
