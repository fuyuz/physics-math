module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Records of cycles and processes

A working system exchanges heat with heat reservoirs and delivers work. The reservoirs are the
elements of an arbitrary type `Θ`: they are only labels, and no numerical temperature is assumed.
What a cycle or process did to the surroundings is recorded by the heat absorbed from each
reservoir, which is nonzero for finitely many of them, and by the work delivered.

## Not covered
- A continuum of reservoirs, such as a system whose temperature of heat supply changes
  continuously: each record involves finitely many reservoirs.
- The matter of the reservoirs themselves: they have no state, and they are not changed by giving
  or taking heat.

## Main definitions
- `Record Θ`, `IsReversible P c`, `IsBetween θ₁ θ₂ c`
- `totalHeat Q = ∑ Q θ`, `clausiusSum T Q = ∑ Q θ / T θ`
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ : Type*}

/-- The record of a cycle or process: `c.1 θ` is the heat that the working system absorbs from the
reservoir `θ` (negative if it gives heat to it), and `c.2` is the work that it delivers. -/
abbrev Record (Θ : Type*) := (Θ →₀ ℝ) × ℝ

/-- A record is reversible with respect to the set `P` of possible cycles if it and its negative,
with all heats and the work reversed, are both possible. -/
def IsReversible (P : Set (Record Θ)) (c : Record Θ) : Prop := c ∈ P ∧ -c ∈ P

/-- The cycle `c` exchanges heat with no reservoir other than `θ₁` and `θ₂`. -/
def IsBetween (θ₁ θ₂ : Θ) (c : Record Θ) : Prop := ∀ θ, θ ≠ θ₁ → θ ≠ θ₂ → c.1 θ = 0

/-- The total heat absorbed. -/
def totalHeat (Q : Θ →₀ ℝ) : ℝ := Q.sum fun _ q => q

/-- Clausius' sum `∑ θ, Q θ / T θ` for a temperature `T` of the reservoirs. -/
noncomputable def clausiusSum (T : Θ → ℝ) (Q : Θ →₀ ℝ) : ℝ := Q.sum fun θ q => q / T θ

theorem IsReversible.neg {P : Set (Record Θ)} {c : Record Θ} (h : IsReversible P c) :
    IsReversible P (-c) := ⟨h.2, by rw [neg_neg]; exact h.1⟩

theorem IsBetween.fst_eq {θ₁ θ₂ : Θ} {c : Record Θ} (h : IsBetween θ₁ θ₂ c) (hne : θ₁ ≠ θ₂) :
    c.1 = Finsupp.single θ₁ (c.1 θ₁) + Finsupp.single θ₂ (c.1 θ₂) := by
  ext θ
  rw [add_apply]
  by_cases h1 : θ = θ₁
  · rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
  by_cases h2 : θ = θ₂
  · rw [h2, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add]
  rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero, h θ h1 h2]

@[simp] theorem totalHeat_zero : totalHeat (0 : Θ →₀ ℝ) = 0 := by simp [totalHeat]

@[simp] theorem totalHeat_single (θ : Θ) (q : ℝ) : totalHeat (Finsupp.single θ q) = q := by
  simp [totalHeat]

@[simp] theorem totalHeat_add (Q Q' : Θ →₀ ℝ) :
    totalHeat (Q + Q') = totalHeat Q + totalHeat Q' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] theorem totalHeat_neg (Q : Θ →₀ ℝ) : totalHeat (-Q) = -totalHeat Q := by
  have h := totalHeat_add Q (-Q)
  rw [add_neg_cancel, totalHeat_zero] at h
  linarith

@[simp] theorem clausiusSum_zero (T : Θ → ℝ) : clausiusSum T 0 = 0 := by simp [clausiusSum]

@[simp] theorem clausiusSum_single (T : Θ → ℝ) (θ : Θ) (q : ℝ) :
    clausiusSum T (Finsupp.single θ q) = q / T θ := by
  simp [clausiusSum]

@[simp] theorem clausiusSum_add (T : Θ → ℝ) (Q Q' : Θ →₀ ℝ) :
    clausiusSum T (Q + Q') = clausiusSum T Q + clausiusSum T Q' :=
  Finsupp.sum_add_index' (fun _ => zero_div _) (fun _ _ _ => add_div _ _ _)

@[simp] theorem clausiusSum_neg (T : Θ → ℝ) (Q : Θ →₀ ℝ) :
    clausiusSum T (-Q) = -clausiusSum T Q := by
  have h := clausiusSum_add T Q (-Q)
  rw [add_neg_cancel, clausiusSum_zero] at h
  linarith

end PhysicsMath.Thermodynamics.HeatEngines
