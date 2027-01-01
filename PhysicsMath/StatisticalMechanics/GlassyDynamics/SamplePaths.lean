module

public import Mathlib.Probability.Independence.InfinitePi
public import PhysicsMath.Mathematics.ExponentialDistribution
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.TrapDistribution

/-!
# Sample paths of the trap model with infinitely many traps

With infinitely many traps every trap that the system visits is new. The system starts at the time
`0` in a new trap (as after a quench from a very high temperature). The `n`-th trap that it visits
has `v_n = τ₀/τ` with the law `trapMeasure μ`, and the system stays there for the time
`h_n = τ₀ y_n / v_n`, where `y_n` is exponential with the mean `1`; all these are independent. The
jumps happen at the times `S_n = h_0 + ⋯ + h_{n-1}`.

## Physical assumptions (inputs that describe the system)
Those of `TrapDistribution`, and every trap visited is new. Time is real; the model is the limit of
`M → ∞` traps of the system of `FiniteSystem.lean` (this limit is not derived here).

## Main definitions
- `walkLaw μ`, `waitTime`, `jumpTime`

## Main results
- `iIndepFun_waitTime`: the waiting times are independent (their survival function is
  `walkLaw_lt_waitTime`, in `Renewal.lean`)
- `map_jumpTime_prod`: the time of the `n`-th jump is independent of the `n`-th visit

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ : ℝ}

/-! ### Sample paths -/

/-- The law of one visit: `v = τ₀/τ` of the new trap and an independent exponential variable. -/
noncomputable def stepLaw (μ : ℝ) : Measure (ℝ × ℝ) := (trapMeasure μ).prod (expMeasure 1)

/-- The law of the sequence of visits: all are independent. -/
noncomputable def walkLaw (μ : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ => stepLaw μ

/-- The time `τ₀ y / v` of one visit. -/
noncomputable def stayTime (τ₀ : ℝ) (z : ℝ × ℝ) : ℝ := τ₀ * z.2 / z.1

/-- The time `h_n` spent in the `n`-th trap. -/
noncomputable def waitTime (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := stayTime τ₀ (ω n)

/-- The time `S_n = h_0 + ⋯ + h_{n-1}` of the `n`-th jump. -/
noncomputable def jumpTime (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, waitTime τ₀ k ω

@[fun_prop]
theorem measurable_stayTime (τ₀ : ℝ) : Measurable (stayTime τ₀) := by
  unfold stayTime
  fun_prop

@[fun_prop]
theorem measurable_jumpTime (τ₀ : ℝ) (n : ℕ) : Measurable (jumpTime τ₀ n) := by
  unfold jumpTime waitTime
  fun_prop

theorem jumpTime_succ (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    jumpTime τ₀ (n + 1) ω = jumpTime τ₀ n ω + stayTime τ₀ (ω n) := by
  rw [jumpTime, Finset.sum_range_succ]
  rfl

theorem isProbabilityMeasure_stepLaw (hμ : 0 < μ) : IsProbabilityMeasure (stepLaw μ) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_expMeasure one_pos
  unfold stepLaw
  infer_instance

theorem isProbabilityMeasure_walkLaw (hμ : 0 < μ) : IsProbabilityMeasure (walkLaw μ) := by
  have := isProbabilityMeasure_stepLaw hμ
  unfold walkLaw
  infer_instance

/-- Almost surely the trap has `v ∈ (0, 1]` and the time spent there is positive. -/
theorem ae_stepLaw (μ : ℝ) : ∀ᵐ z ∂stepLaw μ, z.1 ∈ Ioc (0 : ℝ) 1 ∧ 0 < z.2 := by
  have := isProbabilityMeasure_expMeasure one_pos
  unfold stepLaw
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_trapMeasure_mem μ)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_expMeasure one_pos))

/-- Almost surely every visit takes a positive time. -/
theorem ae_walkLaw (hμ : 0 < μ) :
    ∀ᵐ ω ∂walkLaw μ, ∀ n, (ω n).1 ∈ Ioc (0 : ℝ) 1 ∧ 0 < (ω n).2 := by
  have := isProbabilityMeasure_stepLaw hμ
  refine ae_all_iff.mpr fun n => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw μ) n).quasiMeasurePreserving.ae
    (ae_stepLaw μ)

/-- Almost surely the times of the jumps increase. -/
theorem ae_monotone_jumpTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    ∀ᵐ ω ∂walkLaw μ, Monotone fun n => jumpTime τ₀ n ω := by
  filter_upwards [ae_walkLaw hμ] with ω hω
  refine monotone_nat_of_le_succ fun n => ?_
  rw [jumpTime_succ]
  refine le_add_of_nonneg_right ?_
  exact div_nonneg (mul_nonneg hτ₀.le (hω n).2.le) (hω n).1.1.le

/-! ### Independence -/

/-- The time of the `n`-th jump and the `n`-th visit are independent. -/
theorem map_jumpTime_prod (hμ : 0 < μ) (τ₀ : ℝ) (n : ℕ) :
    (walkLaw μ).map (fun ω => (jumpTime τ₀ n ω, ω n))
      = ((walkLaw μ).map (jumpTime τ₀ n)).prod (stepLaw μ) := by
  have := isProbabilityMeasure_stepLaw hμ
  have := isProbabilityMeasure_walkLaw hμ
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ × ℝ) => ω i) (walkLaw μ) :=
    iIndepFun_infinitePi (X := fun _ z => z) fun _ => measurable_id
  have h := hind.indepFun_finset (Finset.range n) {n} (by simp) fun i => measurable_pi_apply i
  have h' : IndepFun (jumpTime τ₀ n) (fun ω => ω n) (walkLaw μ) := by
    have h1 := h.comp
      (φ := fun x : Finset.range n → ℝ × ℝ => ∑ i, stayTime τ₀ (x i))
      (ψ := fun x : ({n} : Finset ℕ) → ℝ × ℝ => x ⟨n, Finset.mem_singleton_self n⟩)
      (by fun_prop)
      (measurable_pi_apply (X := fun _ : ({n} : Finset ℕ) => ℝ × ℝ)
        ⟨n, Finset.mem_singleton_self n⟩)
    refine h1.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl)
    exact Finset.sum_coe_sort (Finset.range n) fun i => stayTime τ₀ (ω i)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_jumpTime τ₀ n).aemeasurable
    (measurable_pi_apply n).aemeasurable).mp h']
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw μ) n).map_eq

/-- Probabilities of events of the `n`-th jump time and the `n`-th visit. -/
theorem walkLaw_jumpTime_mem (hμ : 0 < μ) (τ₀ : ℝ) (n : ℕ) {B : Set (ℝ × ℝ × ℝ)}
    (hB : MeasurableSet B) :
    walkLaw μ {ω | (jumpTime τ₀ n ω, ω n) ∈ B}
      = ∫⁻ x, stepLaw μ (Prod.mk x ⁻¹' B) ∂(walkLaw μ).map (jumpTime τ₀ n) := by
  have := isProbabilityMeasure_stepLaw hμ
  rw [← Measure.prod_apply hB, ← map_jumpTime_prod hμ, Measure.map_apply (by fun_prop) hB]
  rfl

/-- **The waiting times are independent.** -/
theorem iIndepFun_waitTime (hμ : 0 < μ) (τ₀ : ℝ) : iIndepFun (waitTime τ₀) (walkLaw μ) := by
  have := isProbabilityMeasure_stepLaw hμ
  exact iIndepFun_infinitePi (X := fun _ z => stayTime τ₀ z) fun _ => measurable_stayTime τ₀

end PhysicsMath.StatisticalMechanics.GlassyDynamics
