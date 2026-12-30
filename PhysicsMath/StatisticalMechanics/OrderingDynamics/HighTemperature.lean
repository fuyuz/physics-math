module

public import PhysicsMath.Mathematics.LinearComparison
public import PhysicsMath.Mathematics.SignValue
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.TwoTime

/-!
# Glauber's dynamics at high temperature

If `∑_j tanh(β|J_ij|) ≤ q < 1` for every `i` and there is no field, the mean of every spin decays
like `e^{-(1-q)t}`, from every initial distribution and whatever the number of spins.

## Physical assumptions
Those of `Glauber.lean`, with `h = 0`.

## Main results
- `abs_mean_spin_le`

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
-/

@[expose] public section

open Finset Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {β : ℝ}

private theorem glauberRate_flip_self (j : V) (σ : V → ℤˣ) :
    glauberRate J 0 β j (flipSpin j σ) + glauberRate J 0 β j σ = 1 := by
  have h : localField J 0 (flipSpin j σ) j = localField J 0 σ j := by
    unfold localField
    congr 1
    exact sum_congr rfl fun k hk => by
      rw [spin_flipSpin_of_ne σ (Finset.ne_of_mem_erase hk)]
  unfold glauberRate
  rw [h, spin_flipSpin_self]
  ring

/-- Flipping another spin changes the rate of a spin by at most `tanh(β|J|)`. -/
private theorem abs_glauberRate_flip_sub_le (hβ : 0 ≤ β) {i j : V} (hij : i ≠ j)
    (σ : V → ℤˣ) :
    |glauberRate J 0 β i (flipSpin j σ) - glauberRate J 0 β i σ| ≤ tanh (β * |J i j|) := by
  have hfield : localField J 0 (flipSpin j σ) i = localField J 0 σ i - 2 * (J i j * spin σ j) := by
    have hj : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
    unfold localField
    rw [← add_sum_erase _ (fun k => J i k * spin (flipSpin j σ) k) hj,
      ← add_sum_erase _ (fun k => J i k * spin σ k) hj, spin_flipSpin_self,
      sum_congr rfl fun k hk => by rw [spin_flipSpin_of_ne σ (Finset.ne_of_mem_erase hk)]]
    ring
  have h : |β * localField J 0 (flipSpin j σ) i - β * localField J 0 σ i| / 2
      = β * |J i j| := by
    have e : β * localField J 0 (flipSpin j σ) i - β * localField J 0 σ i
        = -(2 * (β * (J i j * spin σ j))) := by
      rw [hfield]
      ring
    rw [e, abs_neg, abs_mul, abs_two, abs_mul, abs_mul, abs_spin, abs_of_nonneg hβ]
    ring
  have ht := abs_tanh_sub_tanh_le (β * localField J 0 (flipSpin j σ) i)
    (β * localField J 0 σ i)
  rw [h] at ht
  have hsi : spin (flipSpin j σ) i = spin σ i := spin_flipSpin_of_ne σ hij
  unfold glauberRate
  rw [hsi, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
  have e : 1 - spin σ i * tanh (β * localField J 0 (flipSpin j σ) i)
        - (1 - spin σ i * tanh (β * localField J 0 σ i))
      = -(spin σ i * (tanh (β * localField J 0 (flipSpin j σ) i)
          - tanh (β * localField J 0 σ i))) := by ring
  rw [e, abs_neg, abs_mul, abs_spin, one_mul, mul_comm (tanh (β * |J i j|))]
  exact ht

/-- The evolved spin `P_t σ_k` is odd. -/
private theorem transitionOp_spin_neg (t : ℝ) (k : V) (σ : V → ℤˣ) :
    transitionOp (glauberRates J 0 β) t (fun σ => spin σ k) (-σ)
      = -transitionOp (glauberRates J 0 β) t (fun σ => spin σ k) σ := by
  have hr : ∀ x y, glauberRates J 0 β (Equiv.neg _ x) (Equiv.neg _ y) = glauberRates J 0 β x y :=
    fun x y => by
      simp only [glauberRates, moveRates, Equiv.neg_apply, flipSpin_neg, neg_inj,
        glauberRate_neg]
  have h := transitionOp_comp_of_invariant (Equiv.neg _) hr (fun σ => spin σ k) t
  have e : (fun σ => spin σ k) ∘ Equiv.neg (V → ℤˣ) = -fun σ => spin σ k :=
    funext fun σ => spin_neg σ k
  rw [e, map_neg] at h
  exact (congrFun h σ).symm

/-- **High temperature**: if `∑_{j ≠ i} tanh(β|J_ij|) ≤ q` for every `i` and there is no field,
then `|⟨σ_k⟩_t| ≤ e^{-(1-q)t}`. -/
theorem abs_mean_spin_le (hβ : 0 ≤ β) {q : ℝ}
    (hq : ∀ i, ∑ j ∈ univ.erase i, tanh (β * |J i j|) ≤ q) {p : ℝ → (V → ℤˣ) → ℝ}
    (hp : SolvesMasterEquation (fun _ => glauberRates J 0 β) p (Ici 0))
    (h0 : IsDistribution (p 0)) {t : ℝ} (ht : 0 ≤ t) (k : V) :
    |meanOf (p t) fun σ => spin σ k| ≤ exp (-(1 - q) * t) := by
  set c := glauberRate J 0 β with hc
  set u : ℝ → (V → ℤˣ) → ℝ := fun τ =>
    transitionOp (glauberRates J 0 β) τ (fun σ => spin σ k) with hu
  set w : ℝ → V → (V → ℤˣ) → ℝ := fun τ j σ => u τ (flipSpin j σ) - u τ σ with hw
  set K : V → V → ℝ := fun j i => if i = j then -1 else tanh (β * |J i j|) with hK
  -- the equation of the evolved spin
  have hud : ∀ τ σ, HasDerivAt (fun τ => u τ σ) (∑ i, c i σ * w τ i σ) τ := by
    intro τ σ
    have h := hasDerivAt_pi.1 (hasDerivAt_transitionOp (glauberRates J 0 β)
      (fun σ => spin σ k) τ) σ
    exact h.congr_deriv (backwardOp_moveRates _ _ _ σ)
  -- the equations of its differences: each is driven by the reversals of the other spins
  have hwd : ∀ τ j σ, HasDerivAt (fun τ => w τ j σ)
      ((∑ i, (if i = j then 0 else c i (flipSpin j σ)) * (w τ j (flipSpin i σ) - w τ j σ))
        + ∑ i, (if i = j then -1 else c i (flipSpin j σ) - c i σ) * w τ i σ) τ := by
    intro τ j σ
    refine ((hud τ (flipSpin j σ)).sub (hud τ σ)).congr_deriv ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_single j]
    · have hjj : w τ j (flipSpin j σ) = -w τ j σ := by
        simp only [hw, flipSpin_involutive j σ, neg_sub]
      simp only [ite_true]
      rw [hjj]
      linear_combination (-w τ j σ) * glauberRate_flip_self (J := J) (β := β) j σ
    · intro i _ hij
      have e : w τ i (flipSpin j σ) = w τ i σ + (w τ j (flipSpin i σ) - w τ j σ) := by
        simp only [hw, flipSpin_comm i j]
        ring
      simp only [ite_eq_right hij]
      rw [e]
      ring
    · exact fun h => absurd (Finset.mem_univ j) h
  -- the sum over the sites of the largest differences decays
  obtain ⟨d, hd, hsum⟩ := exists_bound_sum_le_exp_of_coupled (K := K) (a := 1 - q) (w := w)
    (c := fun j i σ => if i = j then 0 else c i (flipSpin j σ)) (f := flipSpin)
    (b := fun j i σ => if i = j then -1 else c i (flipSpin j σ) - c i σ)
    (v₀ := Pi.single k 2)
    (fun j i σ => by
      split_ifs
      exacts [le_rfl, (glauberRate_pos _ _ _ _ _).le])
    (fun j i σ h => by
      simp only [hK, ite_eq_right h.symm]
      exact abs_glauberRate_flip_sub_le hβ h.symm σ)
    (fun j σ => by simp only [hK, ite_true])
    (fun i => by
      rw [← add_sum_erase _ _ (Finset.mem_univ i)]
      have e : ∑ j ∈ univ.erase i, K j i = ∑ j ∈ univ.erase i, tanh (β * |J i j|) :=
        sum_congr rfl fun j hj => by
          simp only [hK, ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      rw [e]
      simp only [hK, ite_true]
      linarith [hq i])
    (fun τ _ j σ => (hwd τ j σ).hasDerivWithinAt)
    (fun j σ => by
      have hu0 : u 0 = fun σ => spin σ k := transitionOp_zero _ _
      simp only [hw, hu0]
      rcases eq_or_ne j k with rfl | hj
      · rw [Pi.single_eq_same, spin_flipSpin_self, ← neg_add', abs_neg, ← two_mul, abs_mul,
          abs_two, abs_spin, mul_one]
      · rw [Pi.single_eq_of_ne hj, spin_flipSpin_of_ne σ hj.symm, sub_self, abs_zero])
    ht
  rw [sum_pi_single', ite_eq_left (Finset.mem_univ _), mul_comm] at hsum
  have hubound : ∀ σ, |u t σ| ≤ exp (-(1 - q) * t) := by
    intro σ
    have h := abs_sub_le_sum_of_update_neg (f := u t) (d := d) (fun j τ => hd j τ) σ (-σ)
    have e : u t (-σ) - u t σ = -(2 * u t σ) := by
      have hodd : u t (-σ) = -u t σ := transitionOp_spin_neg t k σ
      rw [hodd]
      ring
    rw [e, abs_neg, abs_mul, abs_two] at h
    linarith
  have hmean : (meanOf (p t) fun σ => spin σ k) = ∑ σ, p 0 σ * u t σ := by
    have h := sum_mul_eq_transitionOp hp le_rfl ht fun σ => spin σ k
    rwa [sub_zero] at h
  rw [hmean]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun σ => p 0 σ * exp (-(1 - q) * t)) fun σ _ => ?_).trans_eq
    (by rw [← sum_mul, h0.sum_eq_one, one_mul])
  rw [abs_mul, abs_of_nonneg (h0.nonneg σ)]
  exact mul_le_mul_of_nonneg_left (hubound σ) (h0.nonneg σ)

end PhysicsMath.StatisticalMechanics.OrderingDynamics
