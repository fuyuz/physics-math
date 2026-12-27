module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Compound states and their entropy

`Γ` is the type of equilibrium states of one unit of matter, and `kind : Γ → ι` says which substance
or system type a state belongs to. A state of a compound system is `X : Γ →₀ ℝ≥0`: `X γ` units are
in the state `γ`.

This representation builds in two assumptions of the paper: parts in the same state can be split and
recombined freely (axiom A5), and the order of the parts does not matter.

## Main definitions
- `amounts kind X`: how much matter of each kind `X` contains
- `entropy S X = ∑ γ, X γ * S γ`: the entropy of a compound state, for an entropy `S` per unit
- `IsEntropy kind R S`: `S` represents the relation `R`
- `entropyOrder kind S`: the relation that `S` represents

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*,
  Phys. Rep. 310 (1999) 1, §2
-/

@[expose] public section

open scoped NNReal

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {Γ ι : Type*}

/-- The amount of matter of each kind in the compound state `X`. -/
noncomputable def amounts (kind : Γ → ι) (X : Γ →₀ ℝ≥0) : ι →₀ ℝ≥0 :=
  X.mapDomain kind

/-- A compound state as an element of a real vector space, where states can be subtracted. -/
noncomputable def toVec : (Γ →₀ ℝ≥0) →+ (Γ →₀ ℝ) :=
  Finsupp.mapRange.addMonoidHom NNReal.toRealHom.toAddMonoidHom

@[simp]
theorem toVec_apply (X : Γ →₀ ℝ≥0) (γ : Γ) : toVec X γ = (X γ : ℝ) := rfl

theorem toVec_injective : Function.Injective (toVec (Γ := Γ)) := by
  intro X Y h
  ext γ
  exact DFunLike.congr_fun h γ

theorem toVec_smul (t : ℝ≥0) (X : Γ →₀ ℝ≥0) : toVec (t • X) = (t : ℝ) • toVec X := by
  ext γ
  simp

@[simp]
theorem toVec_single (γ : Γ) (t : ℝ≥0) :
    toVec (Finsupp.single γ t) = Finsupp.single γ (t : ℝ) := by
  classical
  ext δ
  simp [Finsupp.single_apply, apply_ite NNReal.toReal]

theorem mapDomain_toVec (kind : Γ → ι) (X : Γ →₀ ℝ≥0) :
    (toVec X).mapDomain kind = toVec (amounts kind X) :=
  Finsupp.mapDomain_mapRange kind X NNReal.toReal NNReal.coe_zero NNReal.coe_add

theorem amounts_add (kind : Γ → ι) (X Y : Γ →₀ ℝ≥0) :
    amounts kind (X + Y) = amounts kind X + amounts kind Y :=
  Finsupp.mapDomain_add

theorem amounts_smul (kind : Γ → ι) (t : ℝ≥0) (X : Γ →₀ ℝ≥0) :
    amounts kind (t • X) = t • amounts kind X :=
  Finsupp.mapDomain_smul t X

@[simp]
theorem amounts_single (kind : Γ → ι) (γ : Γ) (t : ℝ≥0) :
    amounts kind (Finsupp.single γ t) = Finsupp.single (kind γ) t :=
  Finsupp.mapDomain_single

/-- The entropy of a compound state: each unit in the state `γ` contributes `S γ`. -/
noncomputable def entropy (S : Γ → ℝ) (X : Γ →₀ ℝ≥0) : ℝ :=
  Finsupp.linearCombination ℝ S (toVec X)

/-- The entropy of a compound state as a sum over its parts. -/
theorem entropy_eq_sum (S : Γ → ℝ) (X : Γ →₀ ℝ≥0) :
    entropy S X = X.sum fun γ t => (t : ℝ) * S γ := by
  rw [entropy, Finsupp.linearCombination_apply]
  exact Finsupp.sum_mapRange_index (hf := NNReal.coe_zero) fun γ => zero_smul ℝ (S γ)

/-- **Entropy is additive**: the entropy of a compound system is the sum over its parts. -/
theorem entropy_add (S : Γ → ℝ) (X Y : Γ →₀ ℝ≥0) :
    entropy S (X + Y) = entropy S X + entropy S Y := by
  simp [entropy, map_add]

/-- **Entropy is extensive**: `t` times the amount has `t` times the entropy. -/
theorem entropy_smul (S : Γ → ℝ) (t : ℝ≥0) (X : Γ →₀ ℝ≥0) :
    entropy S (t • X) = t * entropy S X := by
  simp [entropy, toVec_smul]

@[simp]
theorem entropy_single (S : Γ → ℝ) (γ : Γ) (t : ℝ≥0) :
    entropy S (Finsupp.single γ t) = t * S γ := by
  simp [entropy]

/-- `S` is an entropy for `R`: among compound states with the same amounts of every kind, `Y` is
accessible from `X` exactly if the entropy of `Y` is at least that of `X`. -/
def IsEntropy (kind : Γ → ι) (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) (S : Γ → ℝ) : Prop :=
  ∀ X Y, amounts kind X = amounts kind Y → (R X Y ↔ entropy S X ≤ entropy S Y)

/-- The relation given by an entropy `S`: the same amounts of every kind, and no decrease of the
entropy. -/
def entropyOrder (kind : Γ → ι) (S : Γ → ℝ) (X Y : Γ →₀ ℝ≥0) : Prop :=
  amounts kind X = amounts kind Y ∧ entropy S X ≤ entropy S Y

theorem isEntropy_entropyOrder (kind : Γ → ι) (S : Γ → ℝ) :
    IsEntropy kind (entropyOrder kind S) S :=
  fun _ _ h => and_iff_right h

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
