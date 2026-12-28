module

public import PhysicsMath.QuantumMechanics.Nonlocality.Examples.PRBox

/-!
# Both assumptions of a local model are needed

Without measurement independence, or without locality, hidden variables explain every behaviour,
including the quantum ones and the PR box. So neither assumption can be dropped from
`IsLocalHiddenVariableModel` in Bell's theorem, and neither follows from the other.

## Main definitions
- `IsSettingDependentModel`: locality, but the distribution of `l` may depend on the settings
- `IsNonlocalModel`: measurement independence, but each response may depend on both settings

## Main results
- `exists_settingDependentModel`, `exists_nonlocalModel`
- `prBox_has_models_but_is_not_local`

## References
- J. S. Bell, *Speakable and Unspeakable in Quantum Mechanics*, Ch. 12
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

variable {A B X Y Λ : Type*} [Fintype A] [Fintype B] [Fintype Λ]

/-- Hidden variables with local responses, whose distribution `w x y` depends on the settings. -/
structure IsSettingDependentModel (w : X → Y → Λ → ℝ) (PA : A → X → Λ → ℝ)
    (PB : B → Y → Λ → ℝ) (p : Behaviour A B X Y) : Prop where
  /-- `w x y` is a probability distribution. -/
  distribution : ∀ x y, (∀ l, 0 ≤ w x y l) ∧ ∑ l, w x y l = 1
  /-- The first party's response is a probability distribution. -/
  fst : ∀ x l, (∀ a, 0 ≤ PA a x l) ∧ ∑ a, PA a x l = 1
  /-- The second party's response is a probability distribution. -/
  snd : ∀ y l, (∀ b, 0 ≤ PB b y l) ∧ ∑ b, PB b y l = 1
  /-- The observed probabilities are the averages over the hidden variable. -/
  eq_sum : ∀ a b x y, p a b x y = ∑ l, w x y l * (PA a x l * PB b y l)

/-- Hidden variables with a distribution independent of the settings, where each response may
depend on the settings of both parties. -/
structure IsNonlocalModel (w : Λ → ℝ) (PA : A → X → Y → Λ → ℝ) (PB : B → X → Y → Λ → ℝ)
    (p : Behaviour A B X Y) : Prop where
  /-- `w` is a probability distribution. -/
  distribution : (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1
  /-- The first party's response is a probability distribution. -/
  fst : ∀ x y l, (∀ a, 0 ≤ PA a x y l) ∧ ∑ a, PA a x y l = 1
  /-- The second party's response is a probability distribution. -/
  snd : ∀ x y l, (∀ b, 0 ≤ PB b x y l) ∧ ∑ b, PB b x y l = 1
  /-- The observed probabilities are the averages over the hidden variable. -/
  eq_sum : ∀ a b x y, p a b x y = ∑ l, w l * (PA a x y l * PB b x y l)

variable [DecidableEq A] [DecidableEq B]

/-- Summing `p` against the indicators of a pair of outcomes gives that entry of `p`. -/
theorem sum_mul_indicator (q : A × B → ℝ) (a : A) (b : B) :
    ∑ l : A × B, q l * ((if a = l.1 then 1 else 0) * (if b = l.2 then 1 else 0)) = q (a, b) := by
  rw [Fintype.sum_prod_type]
  simp

omit [DecidableEq A] [DecidableEq B] in
/-- **Without measurement independence every behaviour has a local model**: the hidden variable
is the pair of outcomes, drawn according to the settings that will be chosen. -/
theorem exists_settingDependentModel {p : Behaviour A B X Y} (hp : IsBehaviour p) :
    ∃ (w : X → Y → A × B → ℝ) (PA : A → X → A × B → ℝ) (PB : B → Y → A × B → ℝ),
      IsSettingDependentModel w PA PB p := by
  classical
  refine ⟨fun x y l => p l.1 l.2 x y, fun a _ l => if a = l.1 then 1 else 0,
    fun b _ l => if b = l.2 then 1 else 0, ⟨fun x y => ⟨fun l => hp.nonneg _ _ _ _, ?_⟩,
    fun _ l => ⟨fun _ => by positivity, by simp⟩, fun _ l => ⟨fun _ => by positivity, by simp⟩,
    fun a b x y => (sum_mul_indicator (fun l => p l.1 l.2 x y) a b).symm⟩⟩
  rw [Fintype.sum_prod_type]
  exact hp.sum_eq_one x y

omit [Fintype Λ] in
omit [DecidableEq A] [DecidableEq B] in
/-- **Without locality every behaviour has a hidden variable model**: the hidden variable fixes a
pair of outcomes for every pair of settings. -/
theorem exists_nonlocalModel [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : Behaviour A B X Y} (hp : IsBehaviour p) :
    ∃ (w : (X × Y → A × B) → ℝ) (PA : A → X → Y → (X × Y → A × B) → ℝ)
      (PB : B → X → Y → (X × Y → A × B) → ℝ), IsNonlocalModel w PA PB p := by
  classical
  let q : X × Y → A × B → ℝ := fun s o => p o.1 o.2 s.1 s.2
  have hq : ∀ s, ∑ o, q s o = 1 := fun s => by
    rw [Fintype.sum_prod_type]
    exact hp.sum_eq_one _ _
  let w : (X × Y → A × B) → ℝ := fun l => ∏ s, q s (l s)
  have hsum : ∑ l, w l = 1 := by
    rw [← Fintype.prod_sum q]
    simp [hq]
  refine ⟨w, fun a x y l => if a = (l (x, y)).1 then 1 else 0,
    fun b x y l => if b = (l (x, y)).2 then 1 else 0,
    ⟨⟨fun l => Finset.prod_nonneg fun _ _ => hp.nonneg _ _ _ _, hsum⟩,
      fun _ _ _ => ⟨fun _ => by positivity, by simp⟩,
      fun _ _ _ => ⟨fun _ => by positivity, by simp⟩, fun a b x y => ?_⟩⟩
  have h := sum_prod_ite_eq (A := A × B) (X := X × Y) (fun o s => q s o) hq (x, y) (a, b)
  change q (x, y) (a, b) = _
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rcases hl : l (x, y) with ⟨a', b'⟩
  simp only [Prod.mk.injEq, eq_comm (a := a), eq_comm (a := b)]
  by_cases h₁ : a' = a <;> by_cases h₂ : b' = b <;> simp [h₁, h₂]

/-- The PR box, which has no local model, has models of both relaxed kinds. -/
theorem prBox_has_models_but_is_not_local :
    ¬ IsLocal prBox
      ∧ (∃ (w : Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ) (PA PB : Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ),
          IsSettingDependentModel w PA PB prBox)
      ∧ ∃ (w : (Fin 2 × Fin 2 → Fin 2 × Fin 2) → ℝ)
          (PA PB : Fin 2 → Fin 2 → Fin 2 → (Fin 2 × Fin 2 → Fin 2 × Fin 2) → ℝ),
          IsNonlocalModel w PA PB prBox :=
  ⟨fun h => not_isQuantum_prBox (IsLocal.isQuantum h),
    exists_settingDependentModel isBehaviour_prBox, exists_nonlocalModel isBehaviour_prBox⟩

end PhysicsMath.QuantumMechanics.Nonlocality
