module

public import Mathlib.Probability.ProductMeasure

/-!
# Splitting off the first of infinitely many independent variables

A sequence of independent variables with the same law is the same as a first variable with that law
and an independent sequence of the same kind. Pure mathematics; no physical assumption is used.

## Main results
- `map_natCasesOn_prod_infinitePi`, `lintegral_infinitePi_nat_cons`
-/

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace PhysicsMath.Mathematics

variable {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]

private theorem measurable_natCons :
    Measurable fun (z : α × (ℕ → α)) (n : ℕ) => (Nat.casesOn n z.1 z.2 : α) :=
  Measurable.of_eval fun n => by
    cases n
    exacts [measurable_fst, (measurable_pi_apply _).comp measurable_snd]

/-- Putting an independent variable in front of the sequence does not change the law. -/
theorem map_natCasesOn_prod_infinitePi :
    (ρ.prod (infinitePi fun _ : ℕ => ρ)).map
        (fun z n => (Nat.casesOn n z.1 z.2 : α))
      = infinitePi fun _ : ℕ => ρ := by
  classical
  refine eq_infinitePi _ fun s t ht => ?_
  rw [map_apply measurable_natCons (.pi s.countable_toSet ht)]
  set s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  have e : (fun (z : α × (ℕ → α)) (n : ℕ) => (Nat.casesOn n z.1 z.2 : α)) ⁻¹' Set.pi s t
      = (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi s' fun i => t (i + 1) := by
    ext ⟨a, ω⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, hs', Finset.coe_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      split_ifs with h0
      exacts [h 0 h0, mem_univ _]
    · rintro ⟨h0, h⟩ (_ | i) hi
      · rwa [ite_eq_left hi] at h0
      · exact h i hi
  rw [e, prod_prod, infinitePi_pi _ fun i hi => ht (i + 1) (by simpa [hs'] using hi),
    ← Finset.prod_filter_mul_prod_filter_not s (fun x => x ∈ range Nat.succ),
    hs', Finset.prod_preimage' Nat.succ s Nat.succ_injective.injOn fun i => ρ (t i), mul_comm]
  congr 1
  have h0 : s.filter (fun x => x ∉ range Nat.succ) = s.filter (fun x => x = 0) :=
    Finset.filter_congr fun x _ => by cases x <;> simp
  rw [h0, Finset.filter_eq']
  split_ifs
  · rw [Finset.prod_singleton]
  · rw [Finset.prod_empty, measure_univ]

/-- The integral over a sequence, as an integral over its first term and the rest. -/
theorem lintegral_infinitePi_nat_cons {F : α × (ℕ → α) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω 0, fun n => ω (n + 1)) ∂infinitePi (fun _ : ℕ => ρ)
      = ∫⁻ a, ∫⁻ ω, F (a, ω) ∂infinitePi (fun _ : ℕ => ρ) ∂ρ := by
  have hm : Measurable fun ω : ℕ → α => F (ω 0, fun n => ω (n + 1)) :=
    hF.comp ((measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun n => measurable_pi_apply _))
  rw [← lintegral_prod _ hF.aemeasurable]
  conv_lhs => rw [← map_natCasesOn_prod_infinitePi ρ]
  rw [lintegral_map hm measurable_natCons]
  rfl

end PhysicsMath.Mathematics
