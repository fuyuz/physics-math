module

public import PhysicsMath.Mathematics.WalkKernel
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Chain
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Expectations

/-!
# Growth of domains after a quench of the Ising chain

At the time `0` all configurations of the ring have the same probability, as at infinite
temperature; then the temperature is zero. The fraction `D_r = 1 - ⟨σ_0 σ_r⟩` is solved exactly on
the finite ring, and has a limit for `N → ∞` at fixed time.

## Physical assumptions
Those of `Chain.lean` at `γ = 1`. The uniform initial distribution is an input.

## Main definitions
- `uniformSpins N`: the initial distribution
- `ringSolution N t n`: the solution on the ring
- `limitDefect t r`: `D_r(t)` of the infinite chain, defined as the limit of the rings

## Main results
- `one_sub_pairCorrelation_eq`: on the ring
  `D_r(t) = N⁻¹ ∑_{k odd, 0 < k < 2N} cot(πk/2N) sin(πkr/N) e^{-2t(1 - cos(πk/N))}`
- `tendsto_ringSolution`: for `N → ∞` it tends to `p_t(0) + 2 ∑_{0<j<r} p_t(j) + p_t(r)` with
  `p_t(j) = walkKernel (2t) j`

## References
- A. J. Bray, *Theory of phase-ordering kinetics*, Adv. Phys. **43**, 357 (1994)
- J. G. Amar, F. Family, *Diffusion annihilation in one dimension and kinetics of the Ising model at
  zero temperature*, Phys. Rev. A **41**, 3258 (1990)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

/-- All configurations have the same probability. -/
noncomputable def uniformSpins (N : ℕ) [NeZero N] : (ZMod N → ℤˣ) → ℝ :=
  fun _ => (Fintype.card (ZMod N → ℤˣ) : ℝ)⁻¹

/-- The solution `D_n(t)` on the ring of `N` sites:
`N⁻¹ ∑_{m<N} cot(θ_m/2) sin(θ_m n) e^{-2t(1 - cos θ_m)}` with `θ_m = π(2m+1)/N`. -/
noncomputable def ringSolution (N : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (∑ m ∈ range N, cot (oddAngle N m / 2) * sin (n * oddAngle N m)
    * exp (-(2 * t) * (1 - cos (oddAngle N m)))) / N

/-- `D_r(t)` of the infinite chain: `π⁻¹ ∫_0^π cot(θ/2) sin(rθ) e^{-2t(1 - cos θ)} dθ`, written
with a trigonometric polynomial. -/
noncomputable def limitDefect (t : ℝ) (r : ℕ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, wallKernel r θ * exp (-(2 * t) * (1 - cos θ))

variable {N : ℕ} [NeZero N] {p : ℝ → (ZMod N → ℤˣ) → ℝ}

theorem isDistribution_uniformSpins : IsDistribution (uniformSpins N) := by
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  simp only [uniformSpins, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [NeZero N] in
theorem isTranslationInvariant_uniformSpins [NeZero N] :
    IsTranslationInvariant (uniformSpins N) := fun _ _ => rfl

/-- In the uniform distribution different spins are uncorrelated. -/
theorem pairCorrelation_uniformSpins {r : ZMod N} (hr : r ≠ 0) :
    pairCorrelation (uniformSpins N) r = 0 := by
  have h : pairCorrelation (uniformSpins N) r = -pairCorrelation (uniformSpins N) r := by
    unfold pairCorrelation meanOf
    conv_lhs => rw [← Equiv.sum_comp ((flipSpin_involutive (0 : ZMod N)).toPerm _)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm, spin_flipSpin_self, spin_flipSpin_of_ne σ hr,
      uniformSpins]
    ring
  linarith

omit [NeZero N] in
theorem ringSolution_zero (t : ℝ) : ringSolution N t 0 = 0 := by
  simp [ringSolution]

theorem ringSolution_self (t : ℝ) : ringSolution N t N = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold ringSolution
  rw [sum_eq_zero, zero_div]
  intro m _
  have e : (N : ℝ) * oddAngle N m = (2 * m + 1 : ℕ) * π := by
    rw [oddAngle]
    push_cast
    field_simp
  rw [e, sin_nat_mul_pi, mul_zero, zero_mul]

omit [NeZero N] in
private theorem sin_half_oddAngle_ne_zero {m : ℕ} (hm : m < N) : sin (oddAngle N m / 2) ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h0 : 0 < oddAngle N m / 2 := by
    unfold oddAngle
    positivity
  have h1 : oddAngle N m / 2 < π := by
    have h : (2 * m + 1 : ℝ) < 2 * N := by exact_mod_cast (by omega : 2 * m + 1 < 2 * N)
    rw [oddAngle, div_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) pi_pos
  exact (sin_pos_of_pos_of_lt_pi h0 h1).ne'

omit [NeZero N] in
/-- The solution on the ring written with `wallKernel`. -/
theorem ringSolution_eq_sum_wallKernel (t : ℝ) (n : ℕ) :
    ringSolution N t n = (∑ m ∈ range N, wallKernel n (oddAngle N m)
      * exp (-(2 * t) * (1 - cos (oddAngle N m)))) / N := by
  unfold ringSolution
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [cot_mul_sin_eq_wallKernel n (sin_half_oddAngle_ne_zero (mem_range.1 hm))]

/-- The initial value `D_r = 1` for `0 < r < N`. -/
theorem ringSolution_time_zero {n : ℕ} (h0 : n ≠ 0) (h : n < N) : ringSolution N 0 n = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [ringSolution_eq_sum_wallKernel]
  simp only [mul_zero, neg_zero, zero_mul, exp_zero, mul_one]
  rw [sum_wallKernel_oddAngle h0 h, div_self hN]

omit [NeZero N] in
/-- The solution solves the discrete diffusion equation. -/
theorem hasDerivAt_ringSolution (t : ℝ) (n : ℕ) :
    HasDerivAt (fun t => ringSolution N t (n + 1))
      (-2 * ringSolution N t (n + 1) + (ringSolution N t n + ringSolution N t (n + 2))) t := by
  have h : ∀ (m : ℕ) (k : ℕ), HasDerivAt
      (fun t => cot (oddAngle N m / 2) * sin (k * oddAngle N m)
        * exp (-(2 * t) * (1 - cos (oddAngle N m))))
      (cot (oddAngle N m / 2) * sin (k * oddAngle N m)
        * (exp (-(2 * t) * (1 - cos (oddAngle N m))) * (-2 * (1 - cos (oddAngle N m))))) t := by
    intro m k
    have he := ((((hasDerivAt_id t).const_mul 2).neg).mul_const (1 - cos (oddAngle N m))).exp
    simp only [id, Pi.neg_apply, mul_one] at he
    exact he.const_mul _
  unfold ringSolution
  refine ((HasDerivAt.fun_sum fun m _ => h m (n + 1)).div_const _).congr_deriv ?_
  simp only [← add_div, mul_div_assoc', mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  set θ := oddAngle N m with hθ
  have htrig : sin (n * θ) + sin ((n + 2 : ℕ) * θ) = 2 * cos θ * sin ((n + 1 : ℕ) * θ) := by
    have e1 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
    rw [e1, e2, sin_sub, sin_add]
    ring
  linear_combination (-(cot (θ / 2) * exp (-(2 * t) * (1 - cos θ)))) * htrig

/-- **The fraction of pairs of spins that are not aligned on the ring**: after the quench from the
uniform distribution,
`1 - C_r(t) = N⁻¹ ∑_{k odd} cot(πk/2N) sin(πkr/N) e^{-2t(1 - cos(πk/N))}`. -/
theorem one_sub_pairCorrelation_eq (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0))
    (h0 : p 0 = uniformSpins N) {t : ℝ} (ht : 0 ≤ t) (r : ZMod N) :
    1 - pairCorrelation (p t) r = ringSolution N t r.val := by
  have hinv : IsTranslationInvariant (p 0) := h0 ▸ isTranslationInvariant_uniformSpins
  have hdist : ∀ u, 0 ≤ u → ∑ σ, p u σ = 1 := fun u hu =>
    (isDistribution_of_solves_Ici (isRateMatrix_chainRates zero_le_one le_rfl) hp
      (h0 ▸ isDistribution_uniformSpins) hu).sum_eq_one
  set K : ZMod N → ZMod N → ℝ := fun i j => if i = 0 then 0 else cycleMatrix 2 1 i j with hK
  have hoff : ∀ i j, i ≠ j → 0 ≤ K i j := fun i j hij => by
    simp only [hK]
    split_ifs
    exacts [le_rfl, cycleMatrix_nonneg zero_le_one hij]
  have hKsum : ∀ (i : ZMod N) (v : ZMod N → ℝ), i ≠ 0 →
      ∑ j, K i j * v j = -2 * v i + (v (i - 1) + v (i + 1)) := fun i v hi => by
    simp only [hK, ite_eq_right hi, sum_cycleMatrix_mul, one_mul]
  have hK0 : ∀ v : ZMod N → ℝ, ∑ j, K 0 j * v j = 0 := fun v => by
    simp [hK]
  have h := eq_of_linear (K := K) (y := fun u a => 1 - pairCorrelation (p u) a)
    (z := fun u a => ringSolution N u a.val) hoff ?_ ?_ ?_ ht
  · exact congrFun h r
  · intro u hu a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hK0]
      refine (hasDerivWithinAt_const u (Ici (0 : ℝ)) (0 : ℝ)).congr_of_mem (fun v hv => ?_) hu
      rw [pairCorrelation_zero (hdist v hv), sub_self]
    · refine ((hasDerivWithinAt_pairCorrelation hp hinv hu ha).const_sub 1).congr_deriv ?_
      rw [hKsum a _ ha]
      ring
  · intro u hu a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hK0]
      simp only [ZMod.val_zero, ringSolution_zero]
      exact hasDerivWithinAt_const _ _ _
    have hg : ringSolution N u N = ringSolution N u 0 := by
      rw [ringSolution_self, ringSolution_zero]
    have h0' : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0'
    refine (hasDerivAt_ringSolution (N := N) u n).hasDerivWithinAt.congr_of_mem (fun v _ => ?_)
      hu |>.congr_deriv ?_
    · rw [hn]
    · rw [hKsum a _ ha, val_sub_one ha,
        apply_val_add_one (g := fun k => ringSolution N u k)
          (by rw [ringSolution_self, ringSolution_zero]), hn]
      rfl
  · funext a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [pairCorrelation_zero (hdist 0 le_rfl), sub_self, ZMod.val_zero, ringSolution_zero]
    · rw [h0, pairCorrelation_uniformSpins ha, sub_zero,
        ringSolution_time_zero (fun h => ha ((ZMod.val_eq_zero a).1 h)) (ZMod.val_lt a)]

omit [NeZero N] in
/-- **The limit of the infinite chain**: at fixed time and distance the solution on the ring tends
to `limitDefect`. -/
theorem tendsto_ringSolution (t : ℝ) (r : ℕ) :
    Tendsto (fun N => ringSolution N t r) atTop (𝓝 (limitDefect t r)) := by
  have h := tendsto_sum_oddAngle
    (f := fun θ => wallKernel r θ * exp (-(2 * t) * (1 - cos θ))) (by fun_prop) fun θ => by
      have hc : ∀ j : ℕ, cos (j * (2 * π - θ)) = cos (j * θ) := fun j => by
        rw [mul_sub, cos_nat_mul_two_pi_sub]
      simp only [wallKernel, hc, cos_two_pi_sub]
  refine h.congr fun M => ?_
  rw [ringSolution_eq_sum_wallKernel]

/-- `D_r = ∑_{j<r} (p_t(j) + p_t(j+1))`, that is `p_t(0) + 2 ∑_{0<j<r} p_t(j) + p_t(r)` for
`r ≥ 1`, with `p_t(j) = walkKernel (2t) j`. -/
theorem limitDefect_eq_sum_walkKernel (t : ℝ) (r : ℕ) :
    limitDefect t r
      = ∑ j ∈ range r, (walkKernel (2 * t) j + walkKernel (2 * t) (j + 1 : ℕ)) := by
  have hi : ∀ j : ℕ, IntervalIntegrable
      (fun θ => cos (j * θ) * exp (-(2 * t) * (1 - cos θ))) MeasureTheory.volume 0 π := fun j =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold limitDefect wallKernel walkKernel
  simp only [sum_mul, add_mul, Int.cast_natCast, ← mul_add]
  rw [intervalIntegral.integral_finsetSum fun j _ => (hi j).add (hi (j + 1)), mul_sum]
  exact sum_congr rfl fun j _ => by rw [intervalIntegral.integral_add (hi j) (hi (j + 1))]

end PhysicsMath.StatisticalMechanics.OrderingDynamics
