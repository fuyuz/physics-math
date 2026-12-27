module

public import PhysicsMath.Thermodynamics.HeatEngines.StateFunctions

/-!
# The postulates can be satisfied

Label the reservoirs by positive numbers and allow all cycles that satisfy the first law and
Clausius' inequality. This set satisfies every postulate. Processes between states with given
internal energy and entropy form a process system.

## Main results
- `clausiusCycles_satisfies_postulates`: for any positive temperature on any type of reservoirs
- `consistency`: for the reservoirs `{T : ℝ // 0 < T}`
- `clausiusProcesses_isProcessSystem`
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ X : Type*} {T : Θ → ℝ}

theorem clausiusCycles_isCombinable : IsCombinable (clausiusCycles T) := by
  intro a ha b hb
  refine ⟨?_, ?_⟩
  · rw [Prod.snd_add, Prod.fst_add, totalHeat_add, ha.1, hb.1]
  · rw [Prod.fst_add, clausiusSum_add]
    linarith [ha.2, hb.2]

theorem clausiusCycles_satisfiesFirstLaw : SatisfiesFirstLaw (clausiusCycles T) :=
  fun _ hc => hc.1

theorem clausiusCycles_hasDissipation (hT : ∀ θ, 0 < T θ) :
    HasDissipation (clausiusCycles T) := by
  intro θ q hq
  refine ⟨(totalHeat_single θ (-q)).symm, ?_⟩
  rw [clausiusSum_single]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hq) (hT θ).le

theorem clausiusCycles_isAbsoluteTemperature (hT : ∀ θ, 0 < T θ) :
    IsAbsoluteTemperature (clausiusCycles T) T :=
  ⟨hT, fun _ hc => hc.2⟩

theorem clausiusCycles_satisfiesKelvin (hT : ∀ θ, 0 < T θ) :
    SatisfiesKelvin (clausiusCycles T) :=
  (clausiusCycles_isAbsoluteTemperature hT).satisfiesKelvin clausiusCycles_satisfiesFirstLaw

/-- The reversible engine between `θ₁` and `θ₂` that absorbs `q` from `θ₁`. -/
theorem clausiusCycles_hasReversibleEngines (hT : ∀ θ, 0 < T θ) :
    HasReversibleEngines (clausiusCycles T) := by
  intro θ₁ θ₂ hne q _
  let Q : Θ →₀ ℝ := Finsupp.single θ₁ q + Finsupp.single θ₂ (-(q / T θ₁ * T θ₂))
  have h0 : clausiusSum T Q = 0 := by
    rw [clausiusSum_add, clausiusSum_single, clausiusSum_single, neg_div,
      mul_div_cancel_right₀ _ (hT θ₂).ne', add_neg_cancel]
  refine ⟨(Q, totalHeat Q), ⟨⟨rfl, h0.le⟩, ?_, ?_⟩, fun θ h1 h2 => ?_, ?_⟩
  · simp
  · simp [h0]
  · simp [Q, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  · simp [Q, Finsupp.single_eq_of_ne hne]

/-- All records allowed by the first law and Clausius' inequality satisfy every postulate. -/
theorem clausiusCycles_satisfies_postulates (hT : ∀ θ, 0 < T θ) :
    IsCombinable (clausiusCycles T) ∧ SatisfiesFirstLaw (clausiusCycles T) ∧
      HasDissipation (clausiusCycles T) ∧ SatisfiesKelvin (clausiusCycles T) ∧
      HasReversibleEngines (clausiusCycles T) :=
  ⟨clausiusCycles_isCombinable, clausiusCycles_satisfiesFirstLaw,
    clausiusCycles_hasDissipation hT, clausiusCycles_satisfiesKelvin hT,
    clausiusCycles_hasReversibleEngines hT⟩

/-- **Consistency**: for reservoirs labelled by positive temperatures, the postulates are
satisfied. -/
theorem consistency :
    let P := clausiusCycles (Θ := {T : ℝ // 0 < T}) Subtype.val
    IsCombinable P ∧ SatisfiesFirstLaw P ∧ HasDissipation P ∧ SatisfiesKelvin P ∧
      HasReversibleEngines P :=
  clausiusCycles_satisfies_postulates fun θ => θ.2

/-- The processes of a system with given internal energy `U` and entropy `S`: all records allowed
by the first law and the entropy inequality. -/
def clausiusProcesses (T : Θ → ℝ) (U S : X → ℝ) (x y : X) : Set (Record Θ) :=
  {a | U y - U x = totalHeat a.1 - a.2 ∧ clausiusSum T a.1 ≤ S y - S x}

/-- These processes form a process system, if there is at least one reservoir. -/
theorem clausiusProcesses_isProcessSystem [Nonempty Θ] (hT : ∀ θ, 0 < T θ) (U S : X → ℝ) :
    IsProcessSystem (clausiusCycles T) (clausiusProcesses T U S) where
  comp {x y z a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, totalHeat_add]
      linarith [ha.1, hb.1]
    · rw [Prod.fst_add, clausiusSum_add]
      linarith [ha.2, hb.2]
  cycle x a ha := by
    obtain ⟨h1, h2⟩ := ha
    exact ⟨by linarith, by linarith⟩
  connected x y := by
    obtain ⟨θ⟩ := ‹Nonempty Θ›
    let q := T θ * (S y - S x)
    have hq : clausiusSum T (Finsupp.single θ q) = S y - S x := by
      rw [clausiusSum_single, mul_div_cancel_left₀ _ (hT θ).ne']
    refine ⟨(Finsupp.single θ q, q - (U y - U x)), ⟨?_, hq.le⟩, ?_, ?_⟩
    · rw [totalHeat_single]
      ring
    · rw [Prod.fst_neg, Prod.snd_neg, totalHeat_neg, totalHeat_single]
      ring
    · rw [Prod.fst_neg, clausiusSum_neg, hq, neg_sub]

end PhysicsMath.Thermodynamics.HeatEngines
