module

public import PhysicsMath.StatisticalMechanics.OrderingDynamics.DomainGrowth

/-!
# Domain walls are particles that annihilate

At zero temperature the walls between domains of the Ising ring form a jump process of their own:
every wall jumps to each of the two neighbouring bonds at the rate `½`, and two walls that meet on a
bond disappear.

## Physical assumptions
Those of `Chain.lean` at `γ = 1`.

## Main definitions
- `walls σ`: the configuration of walls; the bond `e` joins the sites `e` and `e + 1`
- `toggleBond e η`, `wallHop m`, `wallHopRate m η`, `wallRates`

## Main results
- `walls_solves`: the distribution of the walls solves the master equation with `wallRates`
- `mean_wall_eq`: the density of walls on the ring is `D_1/2`

## References
- J. G. Amar, F. Family, *Diffusion annihilation in one dimension and kinetics of the Ising model at
  zero temperature*, Phys. Rev. A **41**, 3258 (1990)
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {N : ℕ}

/-- The walls of a configuration: the bond `e` between the sites `e` and `e + 1` carries a wall if
the two spins differ. -/
def walls (σ : ZMod N → ℤˣ) (e : ZMod N) : Bool := decide (σ e ≠ σ (e + 1))

/-- A wall is put on the bond `e` if there is none, and removed if there is one. Two walls on the
same bond annihilate. -/
def toggleBond (e : ZMod N) (η : ZMod N → Bool) : ZMod N → Bool :=
  fun a => xor (η a) (decide (a = e))

/-- A move of a wall: from the bond `m.1` to the right (`m.2 = true`) or to the left. -/
def wallHop (m : ZMod N × Bool) (η : ZMod N → Bool) : ZMod N → Bool :=
  toggleBond m.1 (toggleBond (if m.2 then m.1 + 1 else m.1 - 1) η)

/-- A move happens at the rate `½` if there is a wall on the bond. -/
noncomputable def wallHopRate (m : ZMod N × Bool) (η : ZMod N → Bool) : ℝ :=
  occupation η m.1 / 2

/-- The rates of the annihilating walks of the walls. -/
noncomputable def wallRates [NeZero N] : (ZMod N → Bool) → (ZMod N → Bool) → ℝ :=
  moveRates wallHop wallHopRate

/-- A reversal of the spin `i` toggles the two bonds next to `i`. -/
theorem walls_flipSpin (i : ZMod N) (σ : ZMod N → ℤˣ) :
    walls (flipSpin i σ) = toggleBond (i - 1) (toggleBond i (walls σ)) := by
  funext e
  have key : ∀ (u v : ℤˣ) (b c : Prop) [Decidable b] [Decidable c],
      decide ((if b then -u else u) ≠ (if c then -v else v))
        = xor (xor (decide (u ≠ v)) (decide b)) (decide c) := by
    intro u v b c _ _
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      by_cases hb : b <;> by_cases hc : c <;> simp [hb, hc]
  have hf : ∀ a, flipSpin i σ a = if a = i then -σ a else σ a := fun a => by
    unfold flipSpin
    rw [Function.update_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have h1 : (e + 1 = i) = (e = i - 1) := propext eq_sub_iff_add_eq.symm
  simp only [walls, toggleBond, hf, key, h1]

private theorem chainRate_one_eq (i : ZMod N) (σ : ZMod N → ℤˣ) :
    chainRate 1 i σ = occupation (walls σ) (i - 1) / 2 + occupation (walls σ) i / 2 := by
  have h : ∀ a b : ZMod N, spin σ a * spin σ b = 1 - 2 * (if σ a ≠ σ b then 1 else 0) := by
    intro a b
    unfold spin
    rcases Int.units_eq_one_or (σ a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ b) with h2 | h2 <;> simp [h1, h2] <;> norm_num
  have e1 : occupation (walls σ) (i - 1) = if σ (i - 1) ≠ σ i then 1 else 0 := by
    simp [occupation, walls]
  have e2 : occupation (walls σ) i = if σ i ≠ σ (i + 1) then 1 else 0 := by
    simp [occupation, walls]
  have h1 := h (i - 1) i
  have h2 := h i (i + 1)
  rw [e1, e2, chainRate]
  linear_combination (-1 / 4 : ℝ) * h1 - (1 / 4 : ℝ) * h2

private theorem sum_moveRates_mul_sub' {S μ : Type*} [Fintype S] [DecidableEq S] [Fintype μ]
    (f : μ → S → S) (c : μ → S → ℝ) (g : S → ℝ) (η : S) :
    ∑ η', moveRates f c η η' * (g η' - g η) = generatorOn f c g η := by
  simp only [moveRates, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by rw [sum_ite_eq univ (f m η), ite_eq_left (Finset.mem_univ _)]

variable [NeZero N] {p : ℝ → (ZMod N → ℤˣ) → ℝ} {s : Set ℝ}

/-- **The walls form a jump process of their own**: if the spins follow Glauber's dynamics at zero
temperature, the distribution of the walls solves the master equation of walls that jump to each
side at the rate `½` and annihilate when they meet. -/
theorem walls_solves (hp : SolvesMasterEquation (fun _ => chainRates 1) p s) :
    SolvesMasterEquation (fun _ => wallRates) (fun t η => ∑ σ with walls σ = η, p t σ) s := by
  refine solvesMasterEquation_map walls (fun σ g => ?_) hp
  unfold chainRates wallRates
  rw [sum_moveRates_mul_sub' flipSpin (chainRate 1) (fun τ => g (walls τ)),
    sum_moveRates_mul_sub']
  set η := walls σ with hη
  set Δ : ZMod N → ℝ := fun i => g (toggleBond (i - 1) (toggleBond i η)) - g η with hΔ
  have hcomm : ∀ (a b : ZMod N), toggleBond a (toggleBond b η) = toggleBond b (toggleBond a η) :=
    fun a b => by
      funext c
      simp only [toggleBond, Bool.xor_assoc]
      rw [Bool.xor_comm (decide (c = b))]
  have hL : generatorOn flipSpin (chainRate 1) (fun τ => g (walls τ)) σ
      = ∑ i, occupation η (i - 1) / 2 * Δ i + ∑ i, occupation η i / 2 * Δ i := by
    rw [generatorOn, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [walls_flipSpin, chainRate_one_eq, add_mul]
  have hR : generatorOn wallHop wallHopRate g η
      = ∑ e, occupation η e / 2 * Δ (e + 1) + ∑ e, occupation η e / 2 * Δ e := by
    rw [generatorOn, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [wallHop, wallHopRate, hΔ, ite_true, Bool.false_eq_true, ite_false,
      add_sub_cancel_right]
    rw [hcomm e (e - 1)]
  have hshift : ∑ e, occupation η e / 2 * Δ (e + 1) = ∑ i, occupation η (i - 1) / 2 * Δ i := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      fun i => occupation η (i - 1) / 2 * Δ i]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hL, hR, hshift]

/-- **The density of walls** on the ring, after the quench from the uniform distribution, is half
the fraction `D_1` of neighbours that are not aligned. -/
theorem mean_wall_eq (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0))
    (h0 : p 0 = uniformSpins N) {t : ℝ} (ht : 0 ≤ t) (e : ZMod N) :
    meanOf (p t) (fun σ => occupation (walls σ) e) = ringSolution N t (1 : ZMod N).val / 2 := by
  have hinv : IsTranslationInvariant (p t) := isTranslationInvariant_of_solves hp
    (h0 ▸ isTranslationInvariant_uniformSpins) ht
  have hsum := (isDistribution_of_solves_Ici (isRateMatrix_chainRates zero_le_one le_rfl) hp
    (h0 ▸ isDistribution_uniformSpins) ht).sum_eq_one
  have h := meanOf_spin_mul_of_invariant hinv e (e + 1)
  rw [add_sub_cancel_left] at h
  rw [← one_sub_pairCorrelation_eq hp h0 ht, ← h]
  have hocc : ∀ σ : ZMod N → ℤˣ,
      occupation (walls σ) e = (1 - spin σ e * spin σ (e + 1)) / 2 := by
    intro σ
    unfold occupation walls spin
    rcases Int.units_eq_one_or (σ e) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ (e + 1)) with h2 | h2 <;> simp [h1, h2]
  unfold meanOf
  rw [← hsum, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun σ _ => by simp only [hocc]; ring

end PhysicsMath.StatisticalMechanics.OrderingDynamics
