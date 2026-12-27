module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Measurement
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Relaxation

/-!
# Examples: two-state systems

## Main results
- `jarzynski_sudden`: the level spacing changes suddenly from `ε` to `ε'`. The exponential average
  of the work is computed directly and equals `(1 + exp (-β ε')) / (1 + exp (-β ε))`, the ratio of
  the partition functions
- `expect_work_sudden`: the mean work is `(ε' - ε)` times the initial population of the upper level
- `evolve_erase`: a protocol that erases a bit approximately, to which `landauer_bit` applies
- `exp_average_perfect_measurement`: for an error-free measurement `⟨exp (-I)⟩ = 1/2`, so the
  Sagawa–Ueda equality needs positive error probabilities
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.TwoState

open Canonical

/-- The energies `0` and `ε` of the two microstates. -/
def levels (ε : ℝ) : Fin 2 → ℝ :=
  ![0, ε]

/-- The sudden change of the level spacing from `ε` to `ε'`. -/
def sudden (ε ε' : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![levels ε, levels ε']

/-- No jumps: the change is so fast that the microstate stays. -/
def stay : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ x y => if x = y then 1 else 0

/-- Staying is a transition matrix for which every distribution is stationary. -/
theorem isStationary_stay (E : Fin 2 → ℝ) (β : ℝ) (k : Fin 1) :
    IsStationary E β (stay k) := fun y => by
  simp [stay]

private theorem sum_trajectories (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- Jarzynski's equality computed explicitly. -/
theorem jarzynski_sudden (β ε ε' : ℝ) :
    expect (pathProb (canonical (levels ε) β) stay)
        (fun x => exp (-β * work (sudden ε ε') x))
      = (1 + exp (-β * ε')) / (1 + exp (-β * ε)) := by
  have hexp : exp (-β * ε) * exp (-β * (ε' - ε)) = exp (-β * ε') := by
    rw [← exp_add]; congr 1; ring
  rw [expect, sum_trajectories]
  simp only [pathProb, work, sudden, stay, levels, canonical,
    partitionFunction, Fin.sum_univ_two, Fin.prod_univ_one, Fin.sum_univ_one]
  norm_num
  simp only [neg_mul] at hexp ⊢
  rw [← hexp]
  ring

/-- The mean work of the sudden change. -/
theorem expect_work_sudden (β ε ε' : ℝ) :
    expect (pathProb (canonical (levels ε) β) stay) (work (sudden ε ε'))
      = (ε' - ε) * (exp (-β * ε) / (1 + exp (-β * ε))) := by
  rw [expect, sum_trajectories]
  simp only [pathProb, work, sudden, stay, levels, canonical,
    partitionFunction, Fin.sum_univ_two, Fin.prod_univ_one, Fin.sum_univ_one]
  norm_num
  ring

/-- Erasure of a bit: the upper level is raised to `Δ` and the system equilibrates, then the level
is lowered again without a jump. -/
def eraseProtocol (Δ : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![levels 0, levels Δ, levels 0]

/-- The jumps of the erasure: full equilibration at level spacing `Δ`, then none. -/
noncomputable def eraseJumps (β Δ : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![fun _ y => canonical (levels Δ) β y, fun x y => if x = y then 1 else 0]

/-- The jumps of the erasure are transition matrices. -/
theorem isTransitionMatrix_eraseJumps (β Δ : ℝ) (k : Fin 2) :
    IsTransitionMatrix (eraseJumps β Δ k) := by
  fin_cases k
  · exact ⟨fun _ y => (canonical_pos _ _ y).le, fun _ => sum_canonical _ _⟩
  · exact ⟨fun x y => by simp [eraseJumps]; split <;> norm_num, fun x => by simp [eraseJumps]⟩

/-- Equilibrium is stationary for the erasure, so the assumptions of `landauer_bit` hold. -/
theorem isStationary_eraseJumps (β Δ : ℝ) (k : Fin 2) :
    IsStationary (eraseProtocol Δ k.succ) β (eraseJumps β Δ k) := by
  intro y
  fin_cases k
  · simp [eraseJumps, eraseProtocol, ← Finset.sum_mul, sum_canonical]
  · simp [eraseJumps]

/-- The final distribution of the erasure is the equilibrium at level spacing `Δ`, in which the
upper state has probability `exp (-β Δ) / (1 + exp (-β Δ))`: small but not zero for large `β Δ`. -/
theorem evolve_erase (β Δ : ℝ) {p : Fin 2 → ℝ} (hp : ∑ i, p i = 1) :
    evolve p (eraseJumps β Δ) (Fin.last 2) = canonical (levels Δ) β := by
  have h₁ : evolve p (eraseJumps β Δ) 1 = canonical (levels Δ) β := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, evolve_succ, Fin.castSucc_zero, evolve_zero]
    funext y
    simp [push, eraseJumps, ← Finset.sum_mul, hp]
  rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, evolve_succ,
    show (1 : Fin 2).castSucc = 1 from rfl, h₁]
  funext y
  simp [push, eraseJumps]

/-- An error-free measurement: the outcome is the microstate. -/
def perfect : Fin 2 → Fin 2 → ℝ :=
  fun x m => if x = m then 1 else 0

/-- With an error-free measurement of a uniformly distributed bit and no protocol at all,
`⟨exp (-I)⟩ = 1/2`, not `1`. -/
theorem exp_average_perfect_measurement {p : Fin 2 → ℝ} (hp : ∀ i, p i = 1 / 2) :
    expect (feedbackProb (N := 0) p perfect fun _ k => k.elim0)
        (fun s => exp (-information p perfect (s.2 0) s.1)) = 1 / 2 := by
  have hsum : ∀ f : (Fin 1 → Fin 2) → ℝ, ∑ x, f x = f ![0] + f ![1] := fun f => by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    congr <;> funext i <;> fin_cases i <;> rfl
  have hm : ∀ m, outcomeProb p perfect m = 1 / 2 := fun m => by
    simp [outcomeProb, perfect, hp]
  rw [expect, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, hsum, feedbackProb, pathProb, information, hm]
  norm_num [perfect, hp, exp_neg, exp_log]

end PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.TwoState
