module

public import PhysicsMath.Mathematics.TanhConcave
public import PhysicsMath.Mathematics.TanhTan
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.IsotropicPolygon
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpUniformRing

/-!
# The price of a clock without any condition

A single cycle of `N` states has the stationary current `J`, the affinity `A` and the entropy
production `σ = J A`. Let `-λ_R ± i λ_I` be the exponent of an arbitrary oscillating mode,
`λ_I ≠ 0`: it may decay much faster than it oscillates, and turn any number of times. Then

* **`λ_R ≥ (27 / 2N) · J coth (A / 2N)`**,
* **`σ ≥ 27 J² / λ_R`**.

For three states the first bound is that of `RateMeans.lean`, an equality for uniform rates. The
constant `27` in the second one is the best one: weakly driven rings of three states with uniform
rates come as close to equality as one likes, with their slowest mode.

A clock with `λ_R ≤ λ_I` pays at least `σ λ_R ≥ 4π² J²` (`CurrentForm.lean`), where `4π² ≈ 39.5`.
This fails for weakly driven rings (`NearEquilibrium.lean`). So a clock that decays before it has
turned can be cheaper, but never by more than the factor `27/4π² ≈ 0.68`.

The mode, divided by the stationary distribution, is a closed polygon that carries an isotropic
distribution of mass, and the decay rate is a quadratic form of its sides
(`IsotropicPolygon.lean`). Such a polygon is at least as long as an equilateral triangle in the
unit circle (`Mathematics/IsotropicLength.lean`). The inequalities of Cauchy and Schwarz and of
Jensen give the bound. Neither the bounds nor the statement of plane geometry were found in the
literature in a search in January 2027. Conditional forms are due to Kolchinsky (2026).

Not covered: the best bound of this kind for a given number `N ≥ 4` of states. The proof does not
use the whole equation of the mode, and no ring with `N ≥ 4` and equality in the first bound is
known. For strong driving `λ_R ≥ 2N sin² (π/N) J coth (A / 4)` is better, and in the limit of
infinite driving it is the best bound (`SharpFormEveryMode.lean`). A numerical search suggests that
the smallest `λ_R` of a mode with one turn for given `J` and `A` is that of a ring with `k ≤ N`
states and uniform rates, `2k sin² (π/k) J coth (A / 2k)`; this is not proved.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.abs_current_mul_sum_inv_meanFlux_le`: `|J| ∑ 1/c i ≤ 2N tanh (|A| / 2N)`
- `SingleCycle.unconditional_bound`: **`(27 / 2N) J / tanh (A / 2N) ≤ λ_R`**
- `SingleCycle.twentySeven_mul_abs_current_le_affinity`: `27 |J| ≤ λ_R |A|`
- `SingleCycle.twentySeven_mul_sq_current_le`: **`27 J² / λ_R ≤ σ`**
- `SingleCycle.uniform_three_eq`: equality in the first bound for three states with uniform rates
- `SingleCycle.exists_mul_entropyRate_lt`: **the constant `27` is the best one**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

section general

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **The resistance of a ring**: `|J| ∑ 1/c i ≤ 2N tanh (|A| / 2N)` for the mean fluxes `c i` of
the bonds, with equality for uniform rates. -/
theorem abs_current_mul_sum_inv_meanFlux_le :
    |S.current| * ∑ i, (S.meanFlux i)⁻¹ ≤ 2 * N * Real.tanh (|S.affinity| / (2 * N)) := by
  have hF : ∀ i, 0 < S.stationary i * S.a i := fun i => mul_pos (S.stationary_pos i) (S.a_pos i)
  have hG : ∀ i, 0 < S.stationary (i + 1) * S.b i := fun i =>
    mul_pos (S.stationary_pos _) (S.b_pos i)
  have key : ∀ f g : ZMod N → ℝ, (∀ i, 0 < g i) → (∀ i, f i - g i = |S.current|) →
      (∀ i, S.meanFlux i = (f i + g i) / 2) → ∑ i, Real.log (f i / g i) = |S.affinity| →
      |S.current| * ∑ i, (S.meanFlux i)⁻¹ ≤ 2 * N * Real.tanh (|S.affinity| / (2 * N)) :=
    fun f g hg hJ hc hA => by
      have h1 := sum_sub_div_add_le (f := f) hg fun i => by linarith [hJ i, abs_nonneg S.current]
      rw [hA, ZMod.card] at h1
      rw [mul_assoc]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 two_pos.le)
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [hc, hJ, inv_div]
        ring
  rcases le_or_gt 0 S.current with hJ | hJ
  · have hA : 0 ≤ S.affinity := by
      rw [S.affinity_eq_sum_log_flux]
      exact sum_nonneg fun i _ => Real.log_nonneg ((one_le_div (hG i)).2
        (by linarith [S.stationary_mul_sub i]))
    refine key _ _ hG (fun i => ?_) (fun _ => rfl) ?_
    · rw [abs_of_nonneg hJ, S.stationary_mul_sub]
    · rw [abs_of_nonneg hA, S.affinity_eq_sum_log_flux]
  · have hA : S.affinity ≤ 0 := not_lt.1 fun h0 => hJ.not_gt (S.current_pos_iff.2 h0)
    refine key _ _ hF (fun i => ?_) (fun _ => by rw [meanFlux, add_comm]) ?_
    · rw [abs_of_neg hJ, ← S.stationary_mul_sub i]
      ring
    · rw [abs_of_nonpos hA, S.affinity_eq_sum_log_flux, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [← Real.log_inv, inv_div]

/-- The price of a clock without division: `27 |J| ≤ λ_R · 2N tanh (|A| / 2N)` for every oscillating
mode. -/
theorem twentySeven_mul_abs_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    27 * |S.current| ≤ -lam.re * (2 * N * Real.tanh (|S.affinity| / (2 * N))) := by
  obtain ⟨w, hw, hκ⟩ := S.exists_isotropic_polygon h him
  have h1 := hw.twentySeven_le_mul_sum_inv S.meanFlux_pos
  rw [hκ] at h1
  calc 27 * |S.current| ≤ -lam.re * (∑ i, (S.meanFlux i)⁻¹) * |S.current| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = -lam.re * (|S.current| * ∑ i, (S.meanFlux i)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left S.abs_current_mul_sum_inv_meanFlux_le
        (neg_pos.2 (S.re_neg h him)).le

/-- **The price of a clock without any condition**: `λ_R ≥ (27 / 2N) · J coth (A / 2N)` for every
oscillating mode of every ring. -/
theorem unconditional_bound (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    27 / (2 * N) * (S.current / Real.tanh (S.affinity / (2 * N))) ≤ -lam.re := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 := S.twentySeven_mul_abs_current_le h him
  rw [S.current_div_tanh, div_mul_div_comm, div_le_iff₀
    (mul_pos (by positivity) (S.tanh_abs_affinity_pos h him))]
  exact h1

/-- **The affinity of a clock**: `27 |J| ≤ λ_R |A|` for every oscillating mode. The entropy that is
produced in one round is at least `27` times the number of rounds in the relaxation time. -/
theorem twentySeven_mul_abs_current_le_affinity (h : IsRelaxationMode S.rates lam v)
    (him : lam.im ≠ 0) : 27 * |S.current| ≤ -lam.re * |S.affinity| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine (S.twentySeven_mul_abs_current_le h him).trans
    (mul_le_mul_of_nonneg_left ?_ (neg_pos.2 (S.re_neg h him)).le)
  have h1 : Real.tanh (|S.affinity| / (2 * N)) ≤ |S.affinity| / (2 * N) :=
    tanh_le_self (by positivity)
  calc 2 * N * Real.tanh (|S.affinity| / (2 * N)) ≤ 2 * N * (|S.affinity| / (2 * N)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |S.affinity| := by field_simp

/-- **The entropy production of a clock**: `σ ≥ 27 J² / λ_R` for every oscillating mode of every
ring, whatever the ratio of its decay rate and its frequency is. -/
theorem twentySeven_mul_sq_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    27 * S.current ^ 2 / -lam.re ≤ S.entropyRate := by
  rw [div_le_iff₀ (neg_pos.2 (S.re_neg h him)), S.entropyRate_eq_abs, ← sq_abs S.current]
  have h1 := mul_le_mul_of_nonneg_right (S.twentySeven_mul_abs_current_le_affinity h him)
    (abs_nonneg S.current)
  linarith

end general

section three

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

/-- **Equality for three states with uniform rates**, for the slowest mode
(`isSlowestMode_uniform`). -/
theorem uniform_three_eq (hab : a ≠ b) :
    27 / (2 * (3 : ℕ)) * ((uniform (N := 3) le_rfl ha hb).current
      / Real.tanh ((uniform (N := 3) le_rfl ha hb).affinity / (2 * (3 : ℕ))))
      = -(waveExponent a b (2 * Real.pi / (3 : ℕ))).re := by
  have h1 := uniform_sharp_eq (N := 3) le_rfl ha hb hab (Real.pi / 3)
  have h2 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h2] at h1
  rw [Nat.cast_ofNat, mul_div_assoc 2 Real.pi, ← h1]
  norm_num

/-- **The constant `27` is the best one**: for every `ε > 0` there is a ring of three states with
uniform rates whose slowest mode oscillates and for which `σ λ_R < (27 + ε) J²`. -/
theorem exists_mul_entropyRate_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : SingleCycle 3) (lam : ℂ) (v : ZMod 3 → ℂ), IsSlowestMode S.rates lam v ∧ lam.im ≠ 0
      ∧ S.entropyRate * -lam.re < (27 + ε) * S.current ^ 2 := by
  have h1 : 0 < 1 + ε / 27 := by positivity
  have hcos : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2) := by
    rw [Nat.cast_ofNat, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / (3 : ℕ)) ≠ 0 := fun h0 => by
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi / (3 : ℕ))
    rw [h0, hcos] at h2
    norm_num at h2
  refine ⟨_, _, _, isSlowestMode_uniform le_rfl h1 one_pos, ?_, ?_⟩
  · rw [waveExponent]
    exact mul_ne_zero (by rw [add_sub_cancel_left]; positivity) hsin
  · rw [entropyRate_uniform, current_uniform, waveExponent, neg_neg, hcos, div_one,
      add_sub_cancel_left]
    have h2 : Real.log (1 + ε / 27) ≤ ε / 27 := by linarith [Real.log_le_sub_one_of_pos h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / 27)
    have h4 := mul_le_mul_of_nonneg_right h3
      (by positivity : 0 ≤ (1 + ε / 27 + 1) * (1 - -(1 / 2)))
    refine h4.trans_lt ?_
    push_cast
    have h5 : 0 < ε ^ 3 := by positivity
    linarith

end three

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
