module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PhysicsMath.Mathematics.SingletTensors

/-!
# The light quarks and their quantum numbers

The three light flavours `u`, `d`, `s`, numbered `0, 1, 2`, with their electric charges, third
component of isospin, hypercharge and strangeness. These are inputs that describe the system; the
charges `2/3` and `-1/3` also follow from anomaly cancellation (`ParticlePhysics/Anomalies`). The
quantum numbers of a hadron are the sums over its constituents, with the opposite sign for
antiquarks.

## Main definitions
- `quarkCharge`, `isospin`, `hypercharge`, `strangeness`
- `hadronSum σ q f`: the sum of the quantum number `q` over quarks and antiquarks
- `letterCount a x`: how many constituents of the word `a` have the flavour `x`

## Main results
- `hadronSum_charge`: **`Q = I₃ + Y/2`** for every hadron
- `hadronSum_hypercharge`: `Y = B + S`
- `baryonCharge_eq`: a baryon with `m` up quarks has the charge `m - 1`

## References
- M. Gell-Mann, *Symmetries of baryons and mesons*, Phys. Rev. 125, 1067 (1962)
- M. Gell-Mann, *A schematic model of baryons and mesons*, Phys. Lett. 8, 214 (1964)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open PhysicsMath.Mathematics

/-- The electric charges of `u`, `d`, `s` in units of the proton charge. -/
noncomputable def quarkCharge : Fin 3 → ℝ := ![2 / 3, -(1 / 3), -(1 / 3)]

/-- The third component of isospin of `u`, `d`, `s`. -/
noncomputable def isospin : Fin 3 → ℝ := ![1 / 2, -(1 / 2), 0]

/-- The hypercharge of `u`, `d`, `s`. -/
noncomputable def hypercharge : Fin 3 → ℝ := ![1 / 3, 1 / 3, -(2 / 3)]

/-- The strangeness of `u`, `d`, `s`. -/
noncomputable def strangeness : Fin 3 → ℝ := ![0, 0, -1]

theorem quarkCharge_eq (x : Fin 3) : quarkCharge x = isospin x + hypercharge x / 2 := by
  fin_cases x <;> norm_num [quarkCharge, isospin, hypercharge]

theorem hypercharge_eq (x : Fin 3) : hypercharge x = 1 / 3 + strangeness x := by
  fin_cases x <;> norm_num [hypercharge, strangeness]

/-- Every quark charge is `2/3` plus an integer. -/
theorem exists_quarkCharge_eq (x : Fin 3) : ∃ m : ℤ, quarkCharge x = 2 / 3 + m := by
  fin_cases x
  exacts [⟨0, by simp [quarkCharge]⟩, ⟨-1, by norm_num [quarkCharge]⟩,
    ⟨-1, by norm_num [quarkCharge]⟩]

variable {ι : Type*} [Fintype ι]

/-- The total of the quantum number `q` of a hadron: the constituent `i` has the flavour `f i` and
is an antiquark if `σ i`. -/
noncomputable def hadronSum (σ : ι → Bool) (q : Fin 3 → ℝ) (f : ι → Fin 3) : ℝ :=
  ∑ i, kindSign (σ i) * q (f i)

/-- The baryon number: one third of the number of quarks minus antiquarks. -/
noncomputable def baryonNumber (σ : ι → Bool) : ℝ := (∑ i, kindSign (σ i) : ℤ) / 3

/-- **The Gell-Mann–Nishijima formula** `Q = I₃ + Y/2` for every hadron. -/
theorem hadronSum_charge (σ : ι → Bool) (f : ι → Fin 3) :
    hadronSum σ quarkCharge f = hadronSum σ isospin f + hadronSum σ hypercharge f / 2 := by
  simp only [hadronSum, quarkCharge_eq, mul_add, Finset.sum_add_distrib, Finset.sum_div,
    mul_div_assoc]

/-- The hypercharge is the sum of baryon number and strangeness. -/
theorem hadronSum_hypercharge (σ : ι → Bool) (f : ι → Fin 3) :
    hadronSum σ hypercharge f = baryonNumber σ + hadronSum σ strangeness f := by
  simp only [hadronSum, baryonNumber, hypercharge_eq, mul_add, Finset.sum_add_distrib,
    Int.cast_sum, Finset.sum_div, mul_one_div]

/-! ### Contents of words of flavours -/

/-- The number of constituents of the word `a` with the label `x`. -/
def letterCount {α : Type*} [DecidableEq α] (a : ι → α) (x : α) : ℕ :=
  (Finset.univ.filter fun i => a i = x).card

theorem sum_letterCount {α : Type*} [Fintype α] [DecidableEq α] (a : ι → α) :
    ∑ x, letterCount a x = Fintype.card ι :=
  (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

theorem letterCount_comp_perm {α : Type*} [DecidableEq α] (a : ι → α) (π : Equiv.Perm ι) :
    letterCount (a ∘ π) = letterCount a := by
  funext x
  exact Finset.card_equiv π fun i => by simp

theorem sum_comp_eq_sum_letterCount {α : Type*} [Fintype α] [DecidableEq α] (a : ι → α)
    (q : α → ℝ) : ∑ i, q (a i) = ∑ x, letterCount a x * q x := by
  rw [← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [letterCount, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- **The charge of a baryon** is the number of its up quarks minus one. -/
theorem baryonCharge_eq (a : Fin 3 → Fin 3) :
    ∑ i, quarkCharge (a i) = letterCount a 0 - 1 := by
  have h := sum_letterCount a
  rw [Fin.sum_univ_three, Fintype.card_fin] at h
  have h' : (letterCount a 0 : ℝ) + letterCount a 1 + letterCount a 2 = 3 := by exact_mod_cast h
  rw [sum_comp_eq_sum_letterCount, Fin.sum_univ_three]
  norm_num [quarkCharge]
  linear_combination (-1 / 3 : ℝ) * h'

/-- The strangeness of a baryon is minus the number of its strange quarks. -/
theorem baryonStrangeness_eq (a : Fin 3 → Fin 3) :
    ∑ i, strangeness (a i) = -(letterCount a 2 : ℝ) := by
  rw [sum_comp_eq_sum_letterCount, Fin.sum_univ_three]
  simp [strangeness]

end PhysicsMath.ParticlePhysics.QuarkModel
