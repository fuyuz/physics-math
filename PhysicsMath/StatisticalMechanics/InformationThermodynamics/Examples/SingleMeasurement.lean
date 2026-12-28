module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Measurement
public import PhysicsMath.StatisticalMechanics.InformationThermodynamics.InformationFlow

/-!
# Feedback after one measurement as an information flow

The setting of `sagawa_ueda` is the special case of two interacting systems in which `Y` is the
memory: in the first step `X` waits while `Y` measures it, and afterwards `Y` keeps the outcome
while `X` evolves with jump probabilities that depend on it. The total transfer entropy along a
trajectory is then the pointwise information `log (c x m / p m)` of `sagawa_ueda`, and the initial
mutual information vanishes. So `Θ` is the final mutual information minus that information: the
bound of Ito and Sagawa has the information term of Sagawa and Ueda, and in addition the information
that remains. The comparison of `σ` with `β (W - ΔF)` is not carried out here.

## Main results
- `isInteractingProcess_feedback`: this is an interacting process
- `sum_transferEntropy_feedback`: the total transfer entropy is the information of the measurement
- `informationBalance_feedback`: `Θ = I_fin - I`

## References
- T. Sagawa, M. Ueda, *Generalized Jarzynski equality under nonequilibrium feedback control*,
  Phys. Rev. Lett. **104**, 090602 (2010)
- S. Ito, T. Sagawa, *Information thermodynamics on causal networks*, Phys. Rev. Lett. **111**,
  180603 (2013)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.InformationThermodynamics

open Canonical FluctuationTheorems

variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ] {N : ℕ}
variable (p : ι → ℝ) (c : ι → μ → ℝ) (M : μ → Fin N → ι → ι → ℝ) (m₀ : μ)

/-- The initial joint distribution: the memory is in the state `m₀`. -/
def feedbackInitial (x : ι) (m : μ) : ℝ := if m = m₀ then p x else 0

/-- `X` waits during the measurement and then follows the protocol of the outcome, which is the
state of the memory after the first step. -/
def feedbackSystem : SystemKernel ι μ (N + 1) :=
  Fin.cases (motive := fun k => (Fin (k.val + 1) → μ) → ι → ι → ℝ)
    (fun _ x x' => if x' = x then 1 else 0) fun k h => M (h ⟨1, by simp⟩) k

/-- The memory records the outcome in the first step and keeps it afterwards. -/
def feedbackMemory : MemoryKernel ι μ (N + 1) :=
  Fin.cases (motive := fun k => (Fin (k.val + 1) → μ) → ι → μ → ℝ)
    (fun _ x m => c x m) fun _ h _ m => if m = h (Fin.last _) then 1 else 0

variable {p c M}

/-- The measurement followed by feedback is an interacting process. -/
theorem isInteractingProcess_feedback (hp : IsDistribution p) (hc : ∀ x m, 0 ≤ c x m)
    (hc₁ : ∀ x, ∑ m, c x m = 1) (hM : ∀ m k, IsTransitionMatrix (M m k)) :
    IsInteractingProcess (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) where
  initial := by
    refine ⟨fun z => ?_, ?_⟩
    · simp only [feedbackInitial]
      exact ite_nonneg (hp.nonneg _) le_rfl
    · rw [Fintype.sum_prod_type]
      simp [feedbackInitial, hp.sum_eq_one]
  system k h := by
    cases k using Fin.cases with
    | zero =>
      exact ⟨fun x x' => ite_nonneg zero_le_one le_rfl, fun x => by
        simp only [feedbackSystem, Fin.cases_zero]
        simp⟩
    | succ j => exact hM _ _
  memory_nonneg k h x m := by
    cases k using Fin.cases with
    | zero => exact hc _ _
    | succ j => exact ite_nonneg zero_le_one le_rfl
  memory_sum k h x := by
    cases k using Fin.cases with
    | zero => exact hc₁ _
    | succ j =>
      simp only [feedbackMemory, Fin.cases_succ]
      simp

omit [Fintype ι] [Fintype μ] in
/-- A trajectory is possible only if the memory keeps the outcome of the first step. -/
private theorem memory_eq_of_ne_zero {s : (Fin (N + 2) → ι) × (Fin (N + 2) → μ)}
    (hs : jointPathProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s ≠ 0) :
    s.2 0 = m₀ ∧ ∀ j : Fin (N + 1), s.2 j.succ = s.2 1 := by
  obtain ⟨h0, hprod⟩ := mul_ne_zero_iff.mp hs
  refine ⟨?_, fun j => ?_⟩
  · by_contra h
    exact h0 (by simp [feedbackInitial, h])
  induction j using Fin.induction with
  | zero => rw [Fin.succ_zero_eq_one]
  | succ j ih =>
    have h := right_ne_zero_of_mul
      (Finset.prod_ne_zero_iff.mp hprod j.succ (Finset.mem_univ _))
    simp only [feedbackMemory, Fin.cases_succ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    rw [h, ← ih]
    exact congrArg s.2 (Fin.ext (by simp [Fin.val_last]))

/-- The trajectory of the memory with the outcome `m`. -/
private def memoryPath (m : μ) : Fin (N + 2) → μ := Fin.cons m₀ fun _ => m

/-- **The probability of a memory trajectory is the probability of its outcome.** -/
private theorem marginalProb_memoryPath (hM : ∀ m k, IsTransitionMatrix (M m k)) (m : μ) :
    marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) (fun t => t.2)
        (memoryPath (N := N) m₀ m)
      = outcomeProb p c m := by
  set T : Fin (N + 1) → ι → ι → ℝ :=
    Fin.cons (α := fun _ => ι → ι → ℝ) (fun x x' => if x' = x then 1 else 0) (M m) with hT
  have hstoch : ∀ k, IsTransitionMatrix (T k) := fun k => by
    cases k using Fin.cases with
    | zero =>
      rw [hT, Fin.cons_zero]
      exact ⟨fun x x' => ite_nonneg zero_le_one le_rfl, fun x => by simp⟩
    | succ j =>
      rw [hT, Fin.cons_succ]
      exact hM m j
  have h : ∀ x : Fin (N + 2) → ι,
      jointPathProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
          (x, memoryPath m₀ m)
        = pathProb (fun a => p a * c a m) T x := fun x => by
    have h0 : memoryPath (N := N) m₀ m 0 = m₀ := Fin.cons_zero ..
    have h1 : ∀ j : Fin (N + 1), memoryPath (N := N) m₀ m j.succ = m := fun j =>
      Fin.cons_succ ..
    simp only [jointPathProb, pathProb, h0, feedbackInitial, ite_eq_left]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hz : history (memoryPath (N := N) m₀ m) 0 = fun _ => m₀ := funext fun j => by
      have : (⟨j.val, by omega⟩ : Fin (N + 2)) = 0 := Fin.ext (by
        have := j.isLt
        simp only [Fin.val_zero] at this ⊢
        omega)
      rw [history, this, h0]
    have hs : ∀ k : Fin N, feedbackSystem M k.succ (history (memoryPath m₀ m) k.succ)
        = M m k := fun k => by
      have : history (memoryPath (N := N) m₀ m) k.succ ⟨1, by simp⟩ = m := h1 0
      simp only [feedbackSystem, Fin.cases_succ, this]
    have hm : ∀ k : Fin N, feedbackMemory c k.succ (history (memoryPath m₀ m) k.succ)
        (x k.succ.castSucc) (memoryPath m₀ m k.succ.succ) = 1 := fun k => by
      have : history (memoryPath (N := N) m₀ m) k.succ (Fin.last _) = m := by
        have e : history (memoryPath (N := N) m₀ m) k.succ (Fin.last _)
            = memoryPath m₀ m k.castSucc.succ :=
          congrArg (memoryPath m₀ m) (Fin.ext (by simp [Fin.val_last]))
        rw [e, h1]
      simp only [feedbackMemory, Fin.cases_succ, this, h1, ite_eq_left]
    simp only [hs, hm, mul_one]
    have hc0 : feedbackMemory c (0 : Fin (N + 1)) (history (memoryPath m₀ m) 0)
        (x (Fin.castSucc 0)) (memoryPath (N := N) m₀ m (Fin.succ 0)) = c (x 0) m := by
      rw [h1, Fin.castSucc_zero]
      rfl
    rw [hc0]
    simp only [feedbackSystem, Fin.cases_zero, hT, Fin.cons_zero, Fin.cons_succ]
    ring
  have hsum : marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
      (fun t => t.2) (memoryPath (N := N) m₀ m)
      = ∑ x : Fin (N + 2) → ι, jointPathProb (feedbackInitial p m₀) (feedbackSystem M)
        (feedbackMemory c) (x, memoryPath m₀ m) := by
    rw [marginalProb, expect, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_ite]
  rw [hsum]
  simp only [h]
  rw [sum_pathProb hstoch, outcomeProb]

/-- **The total transfer entropy is the information of the measurement**: along every possible
trajectory it is `log (c x_0 m / p m)`, the quantity `information` of `sagawa_ueda`. -/
theorem sum_transferEntropy_feedback (hp : IsDistribution p) (hc : ∀ x m, 0 ≤ c x m)
    (hc₁ : ∀ x, ∑ m, c x m = 1) (hM : ∀ m k, IsTransitionMatrix (M m k))
    {s : (Fin (N + 2) → ι) × (Fin (N + 2) → μ)}
    (hs : jointPathProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s ≠ 0) :
    ∑ k, transferEntropy (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s k
      = information p c (s.1 0) (s.2 1) := by
  have h := isInteractingProcess_feedback m₀ hp hc hc₁ hM
  have hnn := (isDistribution_jointPathProb h).nonneg
  obtain ⟨h0, hk⟩ := memory_eq_of_ne_zero m₀ hs
  have hpath : s.2 = memoryPath m₀ (s.2 1) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [h0, memoryPath, Fin.cons_zero]
    | succ j => rw [hk, memoryPath, Fin.cons_succ]
  have hy := marginalProb_pos hnn (fun t => t.2) hs
  rw [hpath, marginalProb_memoryPath m₀ hM] at hy
  have hy0 : marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
      (fun t => t.2 0) (s.2 0) = 1 := by
    have h1 := expect_initial (p := feedbackInitial p m₀) h.system h.memory_sum
      fun _ m => if m = m₀ then 1 else 0
    rw [h0, marginalProb, h1]
    simp [feedbackInitial, hp.sum_eq_one]
  have hQ : ∀ k : Fin (N + 1), log (feedbackMemory c k (history s.2 k) (s.1 k.castSucc)
      (s.2 k.succ)) = if k = 0 then log (c (s.1 0) (s.2 1)) else 0 := fun k => by
    cases k using Fin.cases with
    | zero =>
      rw [ite_eq_left rfl, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      rfl
    | succ j =>
      have e : history s.2 j.succ (Fin.last _) = s.2 j.castSucc.succ :=
        congrArg s.2 (Fin.ext (by simp [Fin.val_last]))
      simp only [feedbackMemory, Fin.cases_succ, e, hk, ite_eq_left, log_one,
        Fin.succ_ne_zero, ite_false]
  have hcpos : 0 < c (s.1 0) (s.2 1) := by
    refine (hc _ _).lt_of_ne' ?_
    have h1 := right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 0
      (Finset.mem_univ _))
    rwa [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h1
  rw [sum_transferEntropy h hs, hy0, log_one, add_zero]
  simp only [hQ, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm : marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
      (fun t => t.2) s.2 = outcomeProb p c (s.2 1) := by
    conv_lhs => rw [hpath]
    exact marginalProb_memoryPath m₀ hM _
  rw [hm, information, log_div hcpos.ne' hy.ne']

/-- **`Θ = I_fin - I`**: the initial mutual information vanishes and the transfer entropy is the
information of the measurement. -/
theorem informationBalance_feedback (hp : IsDistribution p) (hc : ∀ x m, 0 ≤ c x m)
    (hc₁ : ∀ x, ∑ m, c x m = 1) (hM : ∀ m k, IsTransitionMatrix (M m k))
    {s : (Fin (N + 2) → ι) × (Fin (N + 2) → μ)}
    (hs : jointPathProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s ≠ 0) :
    informationBalance (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s
      = finalInformation (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s
        - information p c (s.1 0) (s.2 1) := by
  have h := isInteractingProcess_feedback m₀ hp hc hc₁ hM
  have hnn := (isDistribution_jointPathProb h).nonneg
  obtain ⟨h0, -⟩ := memory_eq_of_ne_zero m₀ hs
  have hinit : initialInformation (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c) s
      = 0 := by
    have hx := marginalProb_pos hnn (fun t => t.1 0) hs
    have hE := expect_initial (p := feedbackInitial p m₀) h.system h.memory_sum
    have hy0 : marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
        (fun t => t.2 0) (s.2 0) = 1 := by
      have h1 := hE fun _ m => if m = m₀ then 1 else 0
      rw [h0, marginalProb, h1]
      simp [feedbackInitial, hp.sum_eq_one]
    have hxy : marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
        (fun t => (t.1 0, t.2 0)) (s.1 0, s.2 0)
        = marginalProb (feedbackInitial p m₀) (feedbackSystem M) (feedbackMemory c)
          (fun t => t.1 0) (s.1 0) := by
      have h1 := hE fun x m => if (x, m) = (s.1 0, m₀) then 1 else 0
      have h2 := hE fun x _ => if x = s.1 0 then 1 else 0
      rw [h0, marginalProb, marginalProb, h1, h2]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = m₀
      · simp [hm]
      · simp [feedbackInitial, hm]
    rw [initialInformation, hy0, mul_one, hxy, div_self hx.ne', log_one]
  rw [informationBalance, hinit, sub_zero, sum_transferEntropy_feedback m₀ hp hc hc₁ hM hs]

end PhysicsMath.StatisticalMechanics.InformationThermodynamics
