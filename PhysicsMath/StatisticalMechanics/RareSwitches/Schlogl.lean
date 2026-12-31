module

public import PhysicsMath.StatisticalMechanics.RareSwitches.Diffusion
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Postulates

/-!
# Schlögl's reaction: bistability needs a flow of matter

The reactions `2X + A ⇌ 3X` (rate constants `k₁`, `k₂`) and `B ⇌ X` (`k₃`, `k₄`) with the
concentrations `a`, `b` of `A` and `B` held fixed. Mass action gives
`w₊ = k₁ a x² + k₃ b` and `w₋ = k₂ x³ + k₄ x`.

**In equilibrium**, `k₁ a/k₂ = k₃ b/k₄ = ρ`, the ratio is `w₊/w₋ = ρ/x`: one fixed point `ρ`, the
quasi-potential `x log x - x - x log ρ` of Poisson's distribution with a single minimum, and for
the stochastic mass-action rates of a finite volume the stationary distribution is exactly
Poisson's.

**Away from equilibrium** the choice `k₁ a = 6`, `k₂ = 1`, `k₃ b = 6`, `k₄ = 11` gives
`w₊ - w₋ = -(x - 1)(x - 2)(x - 3)`: two stable states `1` and `3`. The time to switch from the
first to the second grows like `e^{V (φ 2 - φ 1)}`.

The chain with the rates `V w±(n/V)` and the stochastic mass-action rates, with `n (n-1)` in place
of `n²`, are two different jump processes; the switching time is stated for the first.

## Physical assumptions
The law of mass action (`SelfOrganization/ReactionNetworks/Postulates.lean`) and the Markov jump
process of `StationaryDistribution.lean`. The rate constants and the concentrations of `A` and `B`
are inputs that describe the system.

## Main definitions
- `schloglUp`, `schloglDown`, `schloglNetwork`
- `schloglStochasticUp`, `schloglStochasticDown`: the rates for `n` molecules

## Main results
- `massActionField_schloglNetwork`
- `schlogl_equilibrium_ratio`, `schlogl_equilibrium_fixedPoint_iff`,
  `schlogl_equilibrium_quasiPotential_lt`
- `schlogl_equilibrium_poisson`: the stationary distribution is Poisson's
- `schlogl_bistable_fixedPoint_iff`, `schlogl_bistable_stability`
- `schlogl_bistable_switching`: **the time to switch grows exponentially with the volume**
- `schlogl_bistable_diffusion_barrier_lt`

## References
- F. Schlögl, *Chemical reaction models for non-equilibrium phase transitions*, Z. Phys. **253**,
  147 (1972), doi 10.1007/BF01379769
-/

@[expose] public section

open Set Real Filter
open scoped Topology Nat

namespace PhysicsMath.StatisticalMechanics.RareSwitches

open SelfOrganization StochasticThermodynamics EscapeRates

variable {k₁ k₂ k₃ k₄ a b ρ x : ℝ}

/-- The rate up `k₁ a x² + k₃ b`. -/
def schloglUp (k₁ a k₃ b x : ℝ) : ℝ := k₁ * a * x ^ 2 + k₃ * b

/-- The rate down `k₂ x³ + k₄ x`. -/
def schloglDown (k₂ k₄ x : ℝ) : ℝ := k₂ * x ^ 3 + k₄ * x

/-- **The network** of the four reactions of the one species `X`: `2X → 3X`, `3X → 2X`, `0 → X`,
`X → 0`, with the concentrations of `A` and `B` in the rate constants. -/
def schloglNetwork (k₁ k₂ k₃ k₄ a b : ℝ) (h₁ : 0 < k₁ * a) (h₂ : 0 < k₂) (h₃ : 0 < k₃ * b)
    (h₄ : 0 < k₄) : Network (Fin 1) (Fin 4) where
  reactant := ![![2], ![3], ![0], ![1]]
  product := ![![3], ![2], ![1], ![0]]
  rate := ![k₁ * a, k₂, k₃ * b, k₄]
  rate_pos r := by fin_cases r <;> assumption

/-- Mass action for this network is `x' = w₊ x - w₋ x`. -/
theorem massActionField_schloglNetwork (h₁ : 0 < k₁ * a) (h₂ : 0 < k₂) (h₃ : 0 < k₃ * b)
    (h₄ : 0 < k₄) (c : Fin 1 → ℝ) :
    (schloglNetwork k₁ k₂ k₃ k₄ a b h₁ h₂ h₃ h₄).massActionField c 0
      = schloglUp k₁ a k₃ b (c 0) - schloglDown k₂ k₄ (c 0) := by
  simp [Network.massActionField, Network.massActionRate, Network.reactionVector, schloglNetwork,
    schloglUp, schloglDown, Fin.sum_univ_four]
  ring

theorem admissibleRates_schlogl (h₁ : 0 ≤ k₁ * a) (h₂ : 0 < k₂) (h₃ : 0 < k₃ * b) (h₄ : 0 < k₄)
    (L : ℝ) : AdmissibleRates (schloglUp k₁ a k₃ b) (schloglDown k₂ k₄) L where
  up_continuous := by
    unfold schloglUp
    fun_prop
  up_pos x _ := add_pos_of_nonneg_of_pos (mul_nonneg h₁ (sq_nonneg x)) h₃
  down_factor := ⟨1, fun x => k₂ * x ^ 2 + k₄, by fun_prop,
    fun x _ => add_pos_of_nonneg_of_pos (mul_nonneg h₂.le (sq_nonneg x)) h₄,
    fun x _ => by
      unfold schloglDown
      ring⟩

/-! ### Equilibrium -/

/-- **In equilibrium** `w₊ x/w₋ x = ρ/x`. -/
theorem schlogl_equilibrium_ratio (h₂ : 0 < k₂) (h₄ : 0 < k₄) (ha : k₁ * a = ρ * k₂)
    (hb : k₃ * b = ρ * k₄) (x : ℝ) : schloglUp k₁ a k₃ b x / schloglDown k₂ k₄ x = ρ / x := by
  have h : k₂ * x ^ 2 + k₄ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg h₂.le (sq_nonneg x)) h₄).ne'
  have e1 : schloglUp k₁ a k₃ b x = ρ * (k₂ * x ^ 2 + k₄) := by
    rw [schloglUp, ha, hb]
    ring
  have e2 : schloglDown k₂ k₄ x = x * (k₂ * x ^ 2 + k₄) := by
    rw [schloglDown]
    ring
  rw [e1, e2, mul_div_mul_right _ _ h]

/-- In equilibrium there is exactly one fixed point. -/
theorem schlogl_equilibrium_fixedPoint_iff (h₂ : 0 < k₂) (h₄ : 0 < k₄) (ha : k₁ * a = ρ * k₂)
    (hb : k₃ * b = ρ * k₄) : schloglUp k₁ a k₃ b x = schloglDown k₂ k₄ x ↔ x = ρ := by
  have h : k₂ * x ^ 2 + k₄ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg h₂.le (sq_nonneg x)) h₄).ne'
  have e : schloglUp k₁ a k₃ b x - schloglDown k₂ k₄ x = (ρ - x) * (k₂ * x ^ 2 + k₄) := by
    rw [schloglUp, schloglDown, ha, hb]
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_left h, sub_eq_zero, eq_comm]

/-- In equilibrium the quasi-potential is that of Poisson's distribution. -/
theorem schlogl_equilibrium_quasiPotential (h₂ : 0 < k₂) (h₄ : 0 < k₄) (hρ : 0 < ρ)
    (ha : k₁ * a = ρ * k₂) (hb : k₃ * b = ρ * k₄) (hx : 0 ≤ x) :
    quasiPotential (schloglUp k₁ a k₃ b) (schloglDown k₂ k₄) x
      = x * log x - x - x * log ρ := by
  have h : ∫ t in (0 : ℝ)..x, log (schloglUp k₁ a k₃ b t / schloglDown k₂ k₄ t)
      = ∫ t in (0 : ℝ)..x, (log ρ - log t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hx] at ht
    rw [schlogl_equilibrium_ratio h₂ h₄ ha hb, log_div hρ.ne' ht.1.ne']
  rw [quasiPotential, h, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log,
    log_zero, smul_eq_mul]
  ring

/-- **In equilibrium the quasi-potential has a single minimum**, at `ρ`. -/
theorem schlogl_equilibrium_quasiPotential_lt (h₂ : 0 < k₂) (h₄ : 0 < k₄) (hρ : 0 < ρ)
    (ha : k₁ * a = ρ * k₂) (hb : k₃ * b = ρ * k₄) (hx : 0 ≤ x) (hne : x ≠ ρ) :
    quasiPotential (schloglUp k₁ a k₃ b) (schloglDown k₂ k₄) ρ
      < quasiPotential (schloglUp k₁ a k₃ b) (schloglDown k₂ k₄) x := by
  rw [schlogl_equilibrium_quasiPotential h₂ h₄ hρ ha hb hx,
    schlogl_equilibrium_quasiPotential h₂ h₄ hρ ha hb hρ.le]
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]
    simp only [zero_mul, sub_zero]
    linarith
  have h1 := log_lt_sub_one_of_pos (div_pos hρ h) (by
    rw [Ne, div_eq_one_iff_eq h.ne']
    exact hne.symm)
  rw [log_div hρ.ne' h.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 h
  have e : x * (ρ / x - 1) = ρ - x := by
    field_simp
  rw [e] at h2
  linarith

/-! ### The stationary distribution of a finite volume -/

/-- The rate of `n → n + 1` of the stochastic mass action in the volume `V`. -/
noncomputable def schloglStochasticUp (k₁ a k₃ b V : ℝ) (n : ℕ) : ℝ :=
  k₁ * a * (n * (n - 1)) / V + k₃ * b * V

/-- The rate of `n → n - 1` of the stochastic mass action in the volume `V`. -/
noncomputable def schloglStochasticDown (k₂ k₄ V : ℝ) (n : ℕ) : ℝ :=
  k₂ * (n * (n - 1) * (n - 2)) / V ^ 2 + k₄ * n

/-- Poisson's weights `(ρ V)^n/n!` are in detailed balance with the rates. -/
theorem schlogl_poisson_detailedBalance {V : ℝ} (hV : V ≠ 0) (ha : k₁ * a = ρ * k₂)
    (hb : k₃ * b = ρ * k₄) (n : ℕ) :
    (ρ * V) ^ n / n ! * schloglStochasticUp k₁ a k₃ b V n
      = (ρ * V) ^ (n + 1) / (n + 1)! * schloglStochasticDown k₂ k₄ V (n + 1) := by
  rw [schloglStochasticUp, schloglStochasticDown, ha, hb, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one]
  have h1 : (n ! : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **In equilibrium the stationary distribution is Poisson's**, here on the states `0, …, N`. -/
theorem schlogl_equilibrium_poisson {V : ℝ} (hV : V ≠ 0) (ha : k₁ * a = ρ * k₂)
    (hb : k₃ * b = ρ * k₄) (N : ℕ) :
    IsStationaryDistribution
      (chainRates N (schloglStochasticUp k₁ a k₃ b V) (schloglStochasticDown k₂ k₄ V))
      fun i : Fin (N + 1) => (ρ * V) ^ (i : ℕ) / (i : ℕ)!
        / ∑ j : Fin (N + 1), (ρ * V) ^ (j : ℕ) / (j : ℕ)! := by
  refine isStationaryDistribution_of_detailedBalance (fun y z => ?_) _
  have hdb : ∀ y z : Fin (N + 1), (z : ℕ) = y + 1 →
      (ρ * V) ^ (y : ℕ) / (y : ℕ)! * schloglStochasticUp k₁ a k₃ b V y
        = (ρ * V) ^ (z : ℕ) / (z : ℕ)! * schloglStochasticDown k₂ k₄ V z := fun y z h => by
    rw [h]
    exact schlogl_poisson_detailedBalance hV ha hb y
  unfold chainRates
  split_ifs <;> first
    | omega
    | exact hdb y z (by omega)
    | exact (hdb z y (by omega)).symm
    | rw [mul_zero, mul_zero]

/-! ### Two stable states -/

/-- With these numbers `w₊ - w₋ = -(x - 1)(x - 2)(x - 3)`. -/
theorem schlogl_bistable_drift (x : ℝ) :
    schloglUp 6 1 6 1 x - schloglDown 1 11 x = -((x - 1) * (x - 2) * (x - 3)) := by
  rw [schloglUp, schloglDown]
  ring

theorem schlogl_bistable_fixedPoint_iff :
    schloglUp 6 1 6 1 x = schloglDown 1 11 x ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  rw [← sub_eq_zero, schlogl_bistable_drift, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- The states `1` and `3` are stable and `2` is unstable: the signs of the derivative of the
drift. -/
theorem schlogl_bistable_stability :
    deriv (fun x => schloglUp 6 1 6 1 x - schloglDown 1 11 x) 1 < 0 ∧
      0 < deriv (fun x => schloglUp 6 1 6 1 x - schloglDown 1 11 x) 2 ∧
      deriv (fun x => schloglUp 6 1 6 1 x - schloglDown 1 11 x) 3 < 0 := by
  have h : ∀ y : ℝ, deriv (fun x => schloglUp 6 1 6 1 x - schloglDown 1 11 x) y
      = -(3 * y ^ 2 - 12 * y + 11) := fun y => by
    have e : (fun x => schloglUp 6 1 6 1 x - schloglDown 1 11 x)
        = fun x => -(x ^ 3 - 6 * x ^ 2 + 11 * x - 6) := by
      funext x
      rw [schlogl_bistable_drift]
      ring
    rw [e]
    have hd := (((hasDerivAt_pow 3 y).sub ((hasDerivAt_pow 2 y).const_mul 6)).add
      ((hasDerivAt_id y).const_mul 11)).sub_const 6
    refine (hd.neg.congr_deriv ?_).deriv
    push_cast
    ring
  simp only [h]
  norm_num

private theorem bistable_admissible :
    AdmissibleRates (schloglUp 6 1 6 1) (schloglDown 1 11) 4 :=
  admissibleRates_schlogl (by norm_num) one_pos (by norm_num) (by norm_num) 4

private theorem bistable_continuous : ContinuousOn (schloglDown 1 11) (Icc 0 4) := by
  unfold schloglDown
  fun_prop

private theorem bistable_le {t : ℝ} (h : 0 ≤ -((t - 1) * (t - 2) * (t - 3))) :
    schloglDown 1 11 t ≤ schloglUp 6 1 6 1 t := by
  rw [← sub_nonneg, schlogl_bistable_drift]
  exact h

private theorem bistable_lt {t : ℝ} (h : t ∈ Ioo (1 : ℝ) 2) :
    schloglUp 6 1 6 1 t < schloglDown 1 11 t := by
  rw [← sub_neg, schlogl_bistable_drift, neg_neg_iff_pos]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith [h.1]) (by linarith [h.2]))
    (by linarith [h.2])

/-- **The time to switch from the state `1` to the state `3`** grows like `e^{V (φ 2 - φ 1)}`, and
the barrier is positive: a bistable reaction stays in one state for a time that is exponentially
long in its volume. -/
theorem schlogl_bistable_switching :
    Tendsto (fun V => log (switchingTime (schloglUp 6 1 6 1) (schloglDown 1 11) V 1 3) / V) atTop
        (𝓝 (quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 2
          - quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 1)) ∧
      quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 1
        < quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 2 := by
  have h := bistable_admissible
  have hc := bistable_continuous
  refine ⟨?_, quasiPotential_barrier_pos h hc zero_le_one one_lt_two (by norm_num)
    fun t ht => bistable_lt ht⟩
  have h1 : AntitoneOn (quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11)) (Icc 0 1) := by
    refine antitoneOn_quasiPotential h hc le_rfl (by norm_num) fun t ht => bistable_le ?_
    refine neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos ?_ ?_) ?_) <;> linarith [ht.2]
  have h2 : MonotoneOn (quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11)) (Icc 1 2) :=
    monotoneOn_quasiPotential h hc zero_le_one (by norm_num) fun t ht => (bistable_lt ht).le
  have h3 : AntitoneOn (quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11)) (Icc 2 3) := by
    refine antitoneOn_quasiPotential h hc zero_le_two (by norm_num) fun t ht => bistable_le ?_
    refine neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ?_ ?_) ?_) <;>
      linarith [ht.1, ht.2]
  rw [← largestRise_bistable zero_le_one one_le_two (by norm_num : (2 : ℝ) ≤ 3) h1 h2 h3]
  exact tendsto_log_switchingTime h zero_le_one (by norm_num) (by norm_num)

/-- Here the approximation by diffusion gives a lower barrier. -/
theorem schlogl_bistable_diffusion_barrier_lt :
    diffusionPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 2
        - diffusionPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 1
      < quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 2
        - quasiPotential (schloglUp 6 1 6 1) (schloglDown 1 11) 1 :=
  (diffusion_barrier_lt bistable_admissible bistable_continuous one_pos one_lt_two (by norm_num)
    fun _ ht => bistable_lt ht).2

end PhysicsMath.StatisticalMechanics.RareSwitches
