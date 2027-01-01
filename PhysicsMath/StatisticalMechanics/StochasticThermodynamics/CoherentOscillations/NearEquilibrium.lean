module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.UniformRing

/-!
# The current form of the bound fails for weak driving

The inequality `σ ≥ (2πJ)² / λ_R` of `CurrentForm.lean` needs the condition `λ_R ≤ λ_I`. For a ring
with uniform rates `a` and `b` the three quantities are connected by
`λ_R tanh (A/2N) = 2N sin² (π/N) J`, so `σ λ_R / (2πJ)² = (sin θ / θ)² x coth x` with `θ = π/N` and
`x = A/2N`. For weak driving this is smaller than one. So for every `N ≥ 3` there are rings whose
slowest mode oscillates and whose entropy production is smaller than `(2πJ)² / λ_R`.

For arbitrary rates and `λ_R ≤ λ_I` this relation for uniform rates becomes the inequality
`λ_R ≥ 2N sin² (π/N) J coth (A/2N)` (`SharpCurrentForm.lean`), which fails without a condition on
the mode (`SharpFormWeakDriving.lean`). The ratio `σ λ_R / J²` is never smaller than `27`
(`UnconditionalBound.lean`), the limit of the value above for `N = 3` and weak driving.

## Physical assumptions
The system is a Markov jump process on a single cycle with uniform positive rates, in its stationary
state.

## Main results
- `SingleCycle.affinity_uniform`, `SingleCycle.current_uniform`: `A = N log (a/b)`, `J = (a - b)/N`
- `SingleCycle.relaxation_uniform`: **`λ_R tanh (A/2N) = 2N sin² (π/N) J`** for the slowest mode
- `SingleCycle.entropyRate_uniform_lt`: **`σ < (2πJ)² / λ_R` if
  `(a + b) (1 - cos (2π/N)) < b (2π/N)²`** and `a > b`
- `SingleCycle.exists_entropyRate_lt`: such rings exist for every `N ≥ 3`

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

variable {N : ℕ} {a b : ℝ} [NeZero N] (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b)

/-- The affinity of a uniform ring. -/
theorem affinity_uniform : (uniform hN ha hb).affinity = N * log (a / b) := by
  simp [affinity, uniform, ZMod.card]

/-- The stationary current of a uniform ring. -/
theorem current_uniform : (uniform hN ha hb).current = (a - b) / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 := sum_congr rfl fun i (_ : i ∈ univ) => (uniform hN ha hb).stationary_mul_sub i
  have h2 := (uniform hN ha hb).isDistribution_stationary.sum_eq_one
  simp only [uniform] at h1 h2 ⊢
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, Mathematics.sum_cyclic_succ, h2, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul] at h1
  rw [eq_div_iff hN0]
  linarith

/-- **The relaxation rate of a uniform ring** in terms of the current and the affinity. -/
theorem relaxation_uniform :
    -(waveExponent a b (2 * π / N)).re * tanh ((uniform hN ha hb).affinity / (2 * N))
      = 2 * N * sin (π / N) ^ 2 * (uniform hN ha hb).current := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : tanh ((uniform hN ha hb).affinity / (2 * N)) = (a - b) / (a + b) := by
    have e1 : N * log (a / b) / (2 * N) = log (a / b) / 2 := by field_simp
    have h2 : exp (log (a / b) / 2) ^ 2 = a / b := by
      rw [← exp_natCast_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, exp_log (div_pos ha hb)]
    have h3 := exp_pos (log (a / b) / 2)
    rw [affinity_uniform, e1, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    generalize exp (log (a / b) / 2) = y at *
    have h4 : a = b * y ^ 2 := by rw [h2]; field_simp
    rw [h4]
    field_simp
  have h2 : 1 - cos (2 * π / N) = 2 * sin (π / N) ^ 2 := by
    rw [mul_div_assoc, cos_two_mul_eq_one_sub]
    ring
  rw [h1, current_uniform, waveExponent, neg_neg, h2]
  field_simp

/-- **For weak driving the entropy production is smaller than `(2πJ)² / λ_R`**, although the slowest
mode oscillates. -/
theorem entropyRate_uniform_lt (hab : b < a)
    (h : (a + b) * (1 - cos (2 * π / N)) < b * (2 * π / N) ^ 2) :
    0 < (waveExponent a b (2 * π / N)).im ∧ (uniform hN ha hb).entropyRate
      < (2 * π * (uniform hN ha hb).current) ^ 2 / -(waveExponent a b (2 * π / N)).re := by
  have hN0 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hd := sub_pos.2 hab
  have hk0 : 0 < 2 * π / N := by positivity
  have hk : 2 * π / N < π := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [pi_pos]
  have hc : cos (2 * π / N) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hk.le hk0
  refine ⟨mul_pos hd (sin_pos_of_pos_of_lt_pi hk0 hk), ?_⟩
  have h1 : log (a / b) ≤ (a - b) / b :=
    (log_le_sub_one_of_pos (div_pos ha hb)).trans_eq (by field_simp)
  have h2 : 0 < (a + b) * (1 - cos (2 * π / N)) := mul_pos (add_pos ha hb) (sub_pos.2 hc)
  rw [entropyRate_uniform, current_uniform, waveExponent, neg_neg, lt_div_iff₀ h2]
  calc (a - b) * log (a / b) * ((a + b) * (1 - cos (2 * π / N)))
      ≤ (a - b) * ((a - b) / b) * ((a + b) * (1 - cos (2 * π / N))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hd.le) h2.le
    _ < (a - b) * ((a - b) / b) * (b * (2 * π / N) ^ 2) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = (2 * π * ((a - b) / N)) ^ 2 := by field_simp

/-- **The condition `λ_R ≤ λ_I` is needed**: for every number `N ≥ 3` of states there is a ring
whose slowest mode oscillates and whose entropy production is smaller than `(2πJ)² / λ_R`. -/
theorem exists_entropyRate_lt (hN : 3 ≤ N) :
    ∃ (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ), IsSlowestMode S.rates lam v ∧ 0 < lam.im
      ∧ S.entropyRate < (2 * π * S.current) ^ 2 / -lam.re := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hk : 2 * π / N ≠ 0 := by positivity
  have h1 := one_sub_sq_div_two_lt_cos hk
  set d := (2 * π / N) ^ 2 - 2 * (1 - cos (2 * π / N)) with hd
  have hd0 : 0 < d := by linarith
  have hc : 0 ≤ 1 - cos (2 * π / N) := sub_nonneg.2 (cos_le_one _)
  have hε : 0 < d / 4 := by positivity
  have h2 : (1 + d / 4 + 1) * (1 - cos (2 * π / N)) < 1 * (2 * π / N) ^ 2 := by
    have := neg_one_le_cos (2 * π / N)
    nlinarith
  exact ⟨_, _, _, isSlowestMode_uniform hN (by linarith) one_pos,
    entropyRate_uniform_lt hN (by linarith : 0 < 1 + d / 4) one_pos (by linarith) h2⟩

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
