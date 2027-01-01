module

public import PhysicsMath.Mathematics.HyperbolicLimits
public import PhysicsMath.StatisticalMechanics.HeatConduction.ExactSolution

/-!
# Without reversals there is no law of Fourier (Rieder, Lebowitz, Lieb)

Consequences of the exact solution for a harmonic chain of `N ≥ 2` particles between two baths at
temperatures `T_L`, `T_R`, without reversals of velocities. Let `cosh α = 1 + k/(2γ²)`, `α > 0`.

* The current is `J_N = (kΔ/2γ) sinh((N-1)α)/sinh(Nα)`, `Δ = T_L - T_R`. It does not decrease
  with the length: for `Δ > 0` it increases with `N`, to `(kΔ/2γ) e^{-α} > 0`. So `N J_N/Δ → ∞`:
  the conductivity of this chain is infinite.
* The profile of the temperature `Tᵢ = ⟨pᵢ²⟩` is flat away from the ends: inside the chain
  `Tᵢ - T̄ = -(kΔ/2γ²) sinh((N+1-2i)α)/sinh(Nα)`, where `T̄ = (T_L + T_R)/2`. It is odd under the
  reflection of the chain, and next to the hot end the chain is colder than `T̄`.

## Physical assumptions
As in `Basic.lean`, with `λ = 0`.

## Main results
- `BathsAtEnds.current_eq_sinh`, `.current_strictMono`, `.current_two_le`, `.tendsto_current`,
  `.tendsto_mul_current_atTop`
- `BathsAtEnds.temperature_sub_mean`, `.temperature_add_mirror`,
  `.abs_temperature_sub_mean_le`, `.temperature_two_lt_mean`

## Not covered
Chains with nonlinear forces, disordered chains, the fluctuations of the current.

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
- A. Dhar, *Heat transport in low-dimensional systems*, Adv. Phys. **57**, 457 (2008)
-/

@[expose] public section

open Matrix Filter Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HeatConduction

namespace BathsAtEnds

variable (P : BathsAtEnds)

/-- `(kΔ/2γ) sinh((N-1)α)/sinh(Nα)`, the current of the chain without reversals. -/
noncomputable def ballisticCurrent (N : ℕ) : ℝ :=
  P.stiffness * (P.hot - P.cold) / (2 * P.friction)
    * (sinh (((N : ℝ) - 1) * P.decay) / sinh (N * P.decay))

variable {P} {N : ℕ} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}

private theorem velVel_eq_exact (h : (P.chain N).IsStationaryMoments C) (hN : 2 ≤ N)
    (hl : P.rate = 0) {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    velVel C a a = P.velVelExact N a a := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  rw [velVel_val, eq_exactMoments h hN hl]
  rfl

/-- **The current of the chain without reversals.** -/
theorem current_eq_sinh (h : (P.chain N).IsStationaryMoments C) (hN : 2 ≤ N) (hl : P.rate = 0) :
    (P.chain N).current C 1 = P.ballisticCurrent N := by
  have h1N : (1 : ℕ) ≠ N := by omega
  have hγ := P.friction_pos.ne'
  rw [current_eq_hot h hN, velVel_eq_exact h hN hl le_rfl (by omega), velVelExact,
    show ((1 : ℕ) : ℤ) + (1 : ℕ) - 1 = 1 by norm_num]
  simp only [h1N, and_self, ite_true, ite_false]
  rw [ballisticCurrent, profile, Int.cast_one]
  field_simp
  ring

/-- `sinh((x-a)) sinh(x+a) < sinh² x` for `a ≠ 0`. -/
private theorem sinh_sub_mul_sinh_add_lt {x a : ℝ} (ha : 0 < a) :
    sinh (x - a) * sinh (x + a) < sinh x ^ 2 := by
  have h : sinh (x - a) * sinh (x + a) = sinh x ^ 2 - sinh a ^ 2 := by
    rw [sinh_sub, sinh_add]
    linear_combination sinh x ^ 2 * cosh_sq a - sinh a ^ 2 * cosh_sq x
  rw [h]
  exact sub_lt_self _ (pow_pos (sinh_pos_iff.2 ha) 2)

theorem ballisticCurrent_lt_succ (hT : P.cold < P.hot) (hN : 1 ≤ N) :
    P.ballisticCurrent N < P.ballisticCurrent (N + 1) := by
  have hα := P.decay_pos
  have h1 : 0 < sinh (N * P.decay) :=
    sinh_pos_iff.2 (mul_pos (by exact_mod_cast hN) hα)
  have h2 : 0 < sinh (((N + 1 : ℕ) : ℝ) * P.decay) :=
    sinh_pos_iff.2 (mul_pos (by exact_mod_cast Nat.succ_pos N) hα)
  refine mul_lt_mul_of_pos_left ?_
    (div_pos (mul_pos P.stiffness_pos (sub_pos.2 hT)) (mul_pos zero_lt_two P.friction_pos))
  rw [div_lt_div_iff₀ h1 h2]
  have := sinh_sub_mul_sinh_add_lt (x := (N : ℝ) * P.decay) hα
  rw [show ((N : ℝ) - 1) * P.decay = N * P.decay - P.decay by ring,
    show (((N + 1 : ℕ) : ℝ) - 1) * P.decay = N * P.decay by push_cast; ring,
    show ((N + 1 : ℕ) : ℝ) * P.decay = N * P.decay + P.decay by push_cast; ring, ← sq]
  exact this

/-- **A longer chain conducts more**: for `T_R < T_L` the current increases with the length. -/
theorem current_strictMono (hl : P.rate = 0) (hT : P.cold < P.hot) (hN : 2 ≤ N)
    {C' : Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ}
    (h : (P.chain N).IsStationaryMoments C) (h' : (P.chain (N + 1)).IsStationaryMoments C') :
    (P.chain N).current C 1 < (P.chain (N + 1)).current C' 1 := by
  rw [current_eq_sinh h hN hl, current_eq_sinh h' (by omega) hl]
  exact ballisticCurrent_lt_succ hT (by omega)

/-- The current of every chain is at least the current of the chain of two particles, which is
positive for `T_R < T_L`. -/
theorem current_two_le (hl : P.rate = 0) (hT : P.cold < P.hot) (hN : 2 ≤ N)
    {C₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (h₂ : (P.chain 2).IsStationaryMoments C₂)
    (h : (P.chain N).IsStationaryMoments C) :
    (P.chain 2).current C₂ 1 ≤ (P.chain N).current C 1 := by
  rw [current_eq_sinh h₂ le_rfl hl, current_eq_sinh h hN hl]
  refine Nat.le_induction le_rfl (fun n hn ih => ?_) N hN
  exact ih.trans (ballisticCurrent_lt_succ hT (by omega)).le

private theorem tendsto_cosh_div_sinh : Tendsto (fun x => cosh x / sinh x) atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 + exp (-x) / sinh x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_exp_neg_atTop_nhds_zero.div_atTop PhysicsMath.Mathematics.tendsto_sinh_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  rw [← cosh_sub_sinh]
  field_simp
  ring

theorem tendsto_ballisticCurrent : Tendsto P.ballisticCurrent atTop
    (𝓝 (P.stiffness * (P.hot - P.cold) / (2 * P.friction) * exp (-P.decay))) := by
  have hx : Tendsto (fun N : ℕ => (N : ℝ) * P.decay) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const P.decay_pos
  have h : Tendsto (fun N : ℕ => cosh P.decay
        - cosh (N * P.decay) / sinh (N * P.decay) * sinh P.decay) atTop
      (𝓝 (cosh P.decay - 1 * sinh P.decay)) :=
    tendsto_const_nhds.sub ((tendsto_cosh_div_sinh.comp hx).mul_const _)
  rw [one_mul, cosh_sub_sinh] at h
  refine (h.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs : sinh (N * P.decay) ≠ 0 :=
    (sinh_pos_iff.2 (mul_pos (by exact_mod_cast hN) P.decay_pos)).ne'
  rw [ballisticCurrent, show ((N : ℝ) - 1) * P.decay = N * P.decay - P.decay by ring, sinh_sub]
  field_simp

/-- **The current does not vanish with the length**: `J_N → (kΔ/2γ) e^{-α}`. -/
theorem tendsto_current (hl : P.rate = 0)
    {C : (N : ℕ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (h : ∀ N, 2 ≤ N → (P.chain N).IsStationaryMoments (C N)) :
    Tendsto (fun N => (P.chain N).current (C N) 1) atTop
      (𝓝 (P.stiffness * (P.hot - P.cold) / (2 * P.friction) * exp (-P.decay))) := by
  refine tendsto_ballisticCurrent.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (current_eq_sinh (h N hN) hN hl).symm

/-- **No law of Fourier**: the conductivity `N J_N / (T_L - T_R)` grows without bound. -/
theorem tendsto_mul_current_atTop (hl : P.rate = 0) (hT : P.cold < P.hot)
    {C : (N : ℕ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (h : ∀ N, 2 ≤ N → (P.chain N).IsStationaryMoments (C N)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (P.chain N).current (C N) 1 / (P.hot - P.cold))
      atTop atTop := by
  have hL : 0 < P.stiffness * (P.hot - P.cold) / (2 * P.friction) * exp (-P.decay) :=
    mul_pos (div_pos (mul_pos P.stiffness_pos (sub_pos.2 hT))
      (mul_pos zero_lt_two P.friction_pos)) (exp_pos _)
  exact (tendsto_natCast_atTop_atTop.atTop_mul_pos hL (tendsto_current hl h)).atTop_div_const
    (sub_pos.2 hT)

/-- **The profile of the temperature** inside the chain. -/
theorem temperature_sub_mean (h : (P.chain N).IsStationaryMoments C) (hl : P.rate = 0) {i : ℕ}
    (hi : 2 ≤ i) (hiN : i < N) :
    velVel C i i - (P.hot + P.cold) / 2
      = -(P.stiffness * (P.hot - P.cold) / (2 * P.friction ^ 2)
        * (sinh (((N : ℝ) + 1 - 2 * i) * P.decay) / sinh (N * P.decay))) := by
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ N := by omega
  have hγ := P.friction_pos.ne'
  rw [velVel_eq_exact h (by omega) hl (by omega) hiN.le, velVelExact]
  simp only [h1, h2, and_self, ite_true, ite_false]
  rw [profile, show ((N : ℝ) - (((i : ℤ) + i - 1 : ℤ) : ℝ)) * P.decay
    = ((N : ℝ) + 1 - 2 * i) * P.decay by push_cast; ring]
  field_simp
  ring

/-- The profile is odd under the reflection of the chain: `Tᵢ + T_{N+1-i} = T_L + T_R`. -/
theorem temperature_add_mirror (h : (P.chain N).IsStationaryMoments C) (hN : 2 ≤ N)
    (hl : P.rate = 0) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    velVel C i i + velVel C (N + 1 - i) (N + 1 - i) = P.hot + P.cold := by
  have hr : P.profile N (((N + 1 - i : ℕ) : ℤ) + (N + 1 - i : ℕ) - 1)
      = -P.profile N ((i : ℤ) + i - 1) := by
    rw [show (((N + 1 - i : ℕ) : ℤ) + (N + 1 - i : ℕ) - 1) = N + (N - ((i : ℤ) + i - 1)) by omega,
      profile_length_add, sub_sub_cancel]
  have e1 : (N + 1 - i = 1 ∧ N + 1 - i = 1) = (i = N ∧ i = N) := by
    rw [show (N + 1 - i = 1) = (i = N) from propext (by omega)]
  have eN : (N + 1 - i = N ∧ N + 1 - i = N) = (i = 1 ∧ i = 1) := by
    rw [show (N + 1 - i = N) = (i = 1) from propext (by omega)]
  rw [velVel_eq_exact h hN hl hi hiN, velVel_eq_exact h hN hl (by omega) (by omega), velVelExact,
    velVelExact, hr]
  simp only [e1, eN, ite_true]
  ring

private theorem sinh_div_sinh_le {x y : ℝ} (hxy : x ≤ y) (hy : 0 < y) :
    sinh x / sinh y ≤ exp (x - y) := by
  rw [div_le_iff₀ (sinh_pos_iff.2 hy), sinh_eq, sinh_eq, ← mul_div_assoc,
    div_le_div_iff_of_pos_right zero_lt_two, mul_sub, ← exp_add, ← exp_add,
    sub_add_cancel]
  refine sub_le_sub_left (exp_le_exp.2 ?_) _
  linarith

/-- **The profile is flat** away from the ends: in the left half of the chain
`|Tᵢ - T̄| ≤ (k|Δ|/2γ²) e^{-(2i-1)α}`, uniformly in the length. -/
theorem abs_temperature_sub_mean_le (h : (P.chain N).IsStationaryMoments C) (hl : P.rate = 0)
    {i : ℕ} (hi : 2 ≤ i) (hiN : 2 * i ≤ N + 1) :
    |velVel C i i - (P.hot + P.cold) / 2|
      ≤ P.stiffness * |P.hot - P.cold| / (2 * P.friction ^ 2)
        * exp (-((2 * (i : ℝ) - 1) * P.decay)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hiN' : 2 * (i : ℝ) ≤ N + 1 := by exact_mod_cast hiN
  have hα := P.decay_pos
  have hx : 0 ≤ sinh (((N : ℝ) + 1 - 2 * i) * P.decay) :=
    sinh_nonneg_iff.2 (mul_nonneg (by linarith) hα.le)
  have hy : 0 < sinh (N * P.decay) := sinh_pos_iff.2 (mul_pos hN hα)
  have hb := sinh_div_sinh_le (x := ((N : ℝ) + 1 - 2 * i) * P.decay) (y := N * P.decay)
    (mul_le_mul_of_nonneg_right (by linarith) hα.le) (mul_pos hN hα)
  rw [show ((N : ℝ) + 1 - 2 * i) * P.decay - N * P.decay = -((2 * (i : ℝ) - 1) * P.decay) by
    ring] at hb
  have hc : 0 ≤ P.stiffness / (2 * P.friction ^ 2) :=
    div_nonneg P.stiffness_pos.le (mul_nonneg zero_le_two (sq_nonneg _))
  rw [temperature_sub_mean h hl hi (by omega), abs_neg, abs_mul,
    abs_of_nonneg (div_nonneg hx hy.le), abs_div, abs_mul, abs_of_pos P.stiffness_pos,
    abs_of_pos (mul_pos zero_lt_two (pow_pos P.friction_pos 2))]
  exact mul_le_mul_of_nonneg_left hb (div_nonneg
    (mul_nonneg P.stiffness_pos.le (abs_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _)))

/-- Next to the hot end the chain is **colder than the mean temperature**. -/
theorem temperature_two_lt_mean (h : (P.chain N).IsStationaryMoments C) (hl : P.rate = 0)
    (hN : 4 ≤ N) (hT : P.cold < P.hot) : velVel C 2 2 < (P.hot + P.cold) / 2 := by
  have hα := P.decay_pos
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < sinh (((N : ℝ) + 1 - 2 * (2 : ℕ)) * P.decay) :=
    sinh_pos_iff.2 (mul_pos (by push_cast; linarith) hα)
  have hy : 0 < sinh (N * P.decay) := sinh_pos_iff.2 (mul_pos (by linarith) hα)
  rw [← sub_neg, temperature_sub_mean h hl le_rfl (by omega), neg_lt_zero]
  exact mul_pos (div_pos (mul_pos P.stiffness_pos (sub_pos.2 hT))
    (mul_pos zero_lt_two (pow_pos P.friction_pos 2))) (div_pos hx hy)

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
