module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Relativity.Special.Boost

/-!
# The power law of shock acceleration from chance, and Fermi's clouds

A fast particle that crosses a shock back and forth gains each time a fixed fraction of its energy
on average, and is carried away downstream with a fixed probability. A constant gain and a constant
probability of loss make a power law. Fermi's first mechanism, collisions with clouds that move in
random directions, gains only in the second order of the speed of the clouds.

## Physical assumptions
Inputs, not postulates.
- The particles have the speed `c` and are **isotropic** in the rest frame of the gas on either
  side (scattering by the gas); the shock is plane.
- The Doppler factor of a crossing is taken to first order in `V/c`, `V = u₁ - u₂`: a particle that
  crosses with `μ = cos θ` to the normal gains the factor `1 + V μ/c`.
- Every cycle multiplies the energy by the mean factor `1 + β` (fluctuations of the gain are
  neglected), and the number `N` of cycles has the geometric law `P(N ≥ n) = P^n`.
- Fermi's clouds: elastic reflection in the rest frame of a cloud, motion in one dimension, and a
  rate of collisions proportional to the relative speed. Units with `c = 1` there.

## Main definitions
- `fluxMean g`: the mean of `g(μ)` over the particles that cross a plane
- `energyTail E₀ β P E`: the probability that the energy is at least `E`
- `spectralSlope β P = log(1/P)/log(1+β)`
- `cloudReflection w p`: the four-momentum after the reflection from a cloud with velocity `w`

## Main results
- `fluxMean_doppler`: the mean factor `1 + 2V/3c` of one crossing, `β = 4V/3c` of a cycle
- `integral_crossing_flux`, `escapeProbability_eq`: the flux `n c/4` and the probability `4u₂/c`
- `energyTail_eq`: `P(E ≥ E₀(1+β)^n) = P^n`; `energyTail_bounds`: **between two multiples of
  `E^(-s)`**
- `tendsto_spectralSlope`: **`s → 3/(r-1)`** for slow shocks, as the transport equation gives
- `cloudReflection_energy`, `fermi_mean_gain`: the mean gain `4V²/(1-V²)` is of **second order**

## Not covered
Fluctuations of the gain, the time the cycles take, higher orders in `V/c` at the shock.

## References
- E. Fermi, *On the origin of the cosmic radiation*, Phys. Rev. **75**, 1169 (1949)
- A. R. Bell, *The acceleration of cosmic rays in shock fronts – I*, Mon. Not. R. Astron. Soc.
  **182**, 147 (1978)
-/

@[expose] public section

open Filter Real PhysicsMath.SpaceTime.Minkowski PhysicsMath.Relativity.Special
open scoped Topology

namespace PhysicsMath.Astrophysics.CosmicRays

variable {E E₀ β P V c n u r : ℝ}

/-! ### One cycle -/

/-- The mean of `g(μ)` over the particles of an isotropic gas that cross a plane in one direction:
they are weighted with their speed `c μ` across it, `0 ≤ μ ≤ 1`. -/
noncomputable def fluxMean (g : ℝ → ℝ) : ℝ := (∫ μ in (0 : ℝ)..1, g μ * μ) / ∫ μ in (0 : ℝ)..1, μ

/-- **The mean gain of one crossing** is `1 + 2V/3c`. Two crossings make a cycle, with the factor
`1 + β + β²/4`, `β = 4V/3c`, of which the first order `1 + β` is kept. -/
theorem fluxMean_doppler (V c : ℝ) :
    fluxMean (fun μ => 1 + V * μ / c) = 1 + 2 * V / (3 * c) ∧
      (1 + 2 * V / (3 * c)) ^ 2 = 1 + 4 * V / (3 * c) + (4 * V / (3 * c)) ^ 2 / 4 := by
  refine ⟨?_, by ring⟩
  have h : (∫ μ in (0 : ℝ)..1, (1 + V * μ / c) * μ) = 1 / 2 + V / c / 3 := by
    have e : (fun μ : ℝ => (1 + V * μ / c) * μ) = fun μ => μ + V / c * μ ^ 2 := by
      funext μ
      ring
    rw [e, intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
      (((continuous_pow 2).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [fluxMean, h, integral_id]
  ring

/-- The flux of an isotropic gas of density `n` and speed `c` through a plane, in one direction:
the directions have the density `n/2` in `μ`, and the flux is `n c/4`. -/
theorem integral_crossing_flux (n c : ℝ) :
    ∫ μ in (0 : ℝ)..1, n / 2 * (c * μ) = n * c / 4 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **The probability of escape** per cycle: of the flux `n c/4` into the downstream gas the part
`n u₂` is carried away. -/
theorem escapeProbability_eq (hn : n ≠ 0) (c u : ℝ) : n * u / (n * c / 4) = 4 * u / c := by
  rw [div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ hn, mul_comm]

/-! ### Many cycles -/

/-- The probability that the energy `E₀ (1+β)^N` after `N` cycles is at least `E`, with the
geometric law `P(N = m) = (1-P) P^m`. -/
noncomputable def energyTail (E₀ β P E : ℝ) : ℝ :=
  ∑' m : ℕ, if E ≤ E₀ * (1 + β) ^ m then (1 - P) * P ^ m else 0

/-- The exponent `s = log(1/P)/log(1+β)` of the integral spectrum. -/
noncomputable def spectralSlope (β P : ℝ) : ℝ := log (1 / P) / log (1 + β)

/-- The probability of `n` or more cycles is `P^n`. -/
private theorem hasSum_tail (hP : 0 ≤ P) (hP1 : P < 1) (n : ℕ) :
    HasSum (fun m => if n ≤ m then (1 - P) * P ^ m else 0) (P ^ n) := by
  have h1 : HasSum (fun m => (1 - P) * P ^ (m + n)) (P ^ n) := by
    have h := ((hasSum_geometric_of_lt_one hP hP1).mul_left (1 - P)).mul_right (P ^ n)
    rw [mul_inv_cancel₀ (sub_pos.2 hP1).ne', one_mul] at h
    exact h.congr_fun fun m => by rw [pow_add, mul_assoc]
  refine (Function.Injective.hasSum_iff (add_left_injective n) fun m hm => ?_).1 ?_
  · rw [ite_eq_right]
    intro h
    exact hm ⟨m - n, Nat.sub_add_cancel h⟩
  · exact h1.congr_fun fun m => by simp

/-- **The probability of reaching `E₀ (1+β)^n` is `P^n`.** -/
theorem energyTail_eq (hE : 0 < E₀) (hβ : 0 < β) (hP : 0 ≤ P) (hP1 : P < 1) (n : ℕ) :
    energyTail E₀ β P (E₀ * (1 + β) ^ n) = P ^ n := by
  have h1 : 1 < 1 + β := by linarith
  refine (tsum_congr fun m => ?_).trans (hasSum_tail hP hP1 n).tsum_eq
  simp only [mul_le_mul_iff_right₀ hE, pow_le_pow_iff_right₀ h1]

/-- `P^n` is the power `(E_n/E₀)^(-s)` of the energy `E_n = E₀ (1+β)^n`. -/
theorem rpow_neg_spectralSlope (hβ : 0 < β) (hP : 0 < P) (n : ℕ) :
    ((1 + β) ^ n) ^ (-spectralSlope β P) = P ^ n := by
  have h0 : 0 < 1 + β := by linarith
  have hl : log (1 + β) ≠ 0 := (log_pos (by linarith)).ne'
  have h : (1 + β) ^ (-spectralSlope β P) = P := by
    rw [rpow_def_of_pos h0, spectralSlope, one_div, log_inv]
    rw [show log (1 + β) * -(-log P / log (1 + β)) = log P by field_simp, exp_log hP]
  rw [← rpow_natCast_mul h0.le, mul_comm, rpow_mul_natCast h0.le, h]

/-- **A power law**: above `E₀` the probability of an energy of at least `E` lies between
`P (E/E₀)^(-s)` and `(E/E₀)^(-s)`. -/
theorem energyTail_bounds (hE₀ : 0 < E₀) (hβ : 0 < β) (hP : 0 < P) (hP1 : P < 1) (hE : E₀ ≤ E) :
    P * (E / E₀) ^ (-spectralSlope β P) ≤ energyTail E₀ β P E ∧
      energyTail E₀ β P E ≤ (E / E₀) ^ (-spectralSlope β P) := by
  have h1 : 1 < 1 + β := by linarith
  have hs : 0 ≤ spectralSlope β P :=
    div_nonneg (log_nonneg (by rw [le_div_iff₀ hP]; linarith)) (log_pos h1).le
  have hx : 1 ≤ E / E₀ := (one_le_div hE₀).2 hE
  classical
  have hex : ∃ m : ℕ, E / E₀ ≤ (1 + β) ^ m :=
    (pow_unbounded_of_one_lt _ h1).imp fun _ h => h.le
  set k := Nat.find hex with hk
  have hkx : E / E₀ ≤ (1 + β) ^ k := Nat.find_spec hex
  have htail : energyTail E₀ β P E = P ^ k := by
    refine (tsum_congr fun m => ?_).trans (hasSum_tail hP.le hP1 k).tsum_eq
    have : E ≤ E₀ * (1 + β) ^ m ↔ k ≤ m := by
      rw [← div_le_iff₀' hE₀]
      exact ⟨fun h => Nat.find_min' hex h,
        fun h => hkx.trans (pow_le_pow_right₀ h1.le h)⟩
    simp only [this]
  rw [htail]
  constructor
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero]
      have := rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.2 hs)
      nlinarith [rpow_nonneg (zero_le_one.trans hx) (-spectralSlope β P)]
    · have hlt : (1 + β) ^ (k - 1) < E / E₀ :=
        not_le.1 (Nat.find_min hex (Nat.sub_lt h0 one_pos))
      have h := rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans h1) _) hlt.le (neg_nonpos.2 hs)
      rw [rpow_neg_spectralSlope hβ hP] at h
      have e : P ^ k = P * P ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h0]
      rw [e]
      exact mul_le_mul_of_nonneg_left h hP.le
  · have h := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hkx (neg_nonpos.2 hs)
    rwa [rpow_neg_spectralSlope hβ hP] at h

/-- **Slow shocks**: with `β = 4(u₁-u₂)/3c`, `P = 1 - 4u₂/c` and `u₁ = r u₂` the exponent tends to
`3/(r-1)` as `u₂ → 0`. The number per energy is then `∝ E^(-(s+1))` with `s + 1 = (r+2)/(r-1)`, the
same as `p² f ∝ p^(2 - 3r/(r-1))` of the transport equation. -/
theorem tendsto_spectralSlope (hc : c ≠ 0) (hr : r ≠ 1) :
    Tendsto (fun u => spectralSlope (4 * (r * u - u) / (3 * c)) (1 - 4 * u / c))
      (𝓝[≠] 0) (𝓝 (3 / (r - 1))) := by
  have hf : HasDerivAt (fun u => -log (1 - 4 * u / c)) (4 / c) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 4).div_const c).const_sub 1
    refine (h.log (by simp)).neg.congr_deriv ?_
    simp only [mul_zero, zero_div, sub_zero, div_one, mul_one, neg_neg]
  have hg : HasDerivAt (fun u => log (1 + 4 * (r * u - u) / (3 * c)))
      (4 * (r - 1) / (3 * c)) 0 := by
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_mul r).sub (hasDerivAt_id' 0)).const_mul 4
      ).div_const (3 * c)).const_add 1
    refine (h.log (by simp)).congr_deriv ?_
    simp only [Pi.sub_apply, mul_zero, sub_zero, zero_div, add_zero, div_one, mul_one]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  have h := hf.tendsto_slope_zero.div hg.tendsto_slope_zero
    (div_ne_zero (mul_ne_zero four_ne_zero hr1) (mul_ne_zero three_ne_zero hc))
  have e : 4 / c / (4 * (r - 1) / (3 * c)) = 3 / (r - 1) := by
    field_simp
  rw [e] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) => ?_)
  simp only [Pi.div_apply, zero_add, mul_zero, zero_div, sub_zero, add_zero, log_one, neg_zero,
    smul_eq_mul, spectralSlope, one_div, log_inv]
  exact mul_div_mul_left _ _ (inv_ne_zero hu)

/-! ### Fermi's clouds -/

/-- The four-momentum after an **elastic reflection** from a cloud that moves with the velocity `w`
along the first axis (`c = 1`): go to the frame of the cloud, reverse the momentum along the axis,
and go back. -/
noncomputable def cloudReflection (w : ℝ) (p : FourVector) : FourVector :=
  let q := boostFrame 1 w p
  boostFrame 1 (-w) ![q 0, -q 1, q 2, q 3]

/-- The energy after the reflection of a particle of energy `E` and speed `v` along the axis:
`E (1 + w² - 2 w v)/(1 - w²)`. -/
theorem cloudReflection_energy {w v : ℝ} (hw : |w| < 1) (E : ℝ) :
    cloudReflection w ![E, v * E, 0, 0] 0 = E * (1 + w ^ 2 - 2 * w * v) / (1 - w ^ 2) := by
  have hw' : |-w| < 1 := by rwa [abs_neg]
  have h1 : 0 < 1 - w ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one w).2 hw)
  have hs : √(1 - w ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
  have hq := sq_sqrt h1.le
  simp only [cloudReflection, boostFrame_apply hw, boostFrame_apply hw', Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, lorentzFactor, neg_sq]
  generalize √(1 - w ^ 2) = g at hq hs ⊢
  rw [← hq]
  field_simp
  ring

/-- **Fermi's clouds** (`0 ≤ V < v`): a particle of speed `v` meets clouds of speed `V` head on at a
rate proportional to `v + V`, and overtakes them at a rate proportional to `v - V`. The mean relative
gain of a collision is `4V²/(1-V²)`, of **second order** in `V` and the same for all `v`. -/
theorem fermi_mean_gain {v : ℝ} (hV : |V| < 1) (hv : v ≠ 0) (hE : E ≠ 0) :
    (v + V) / (2 * v) * ((cloudReflection (-V) ![E, v * E, 0, 0] 0 - E) / E)
      + (v - V) / (2 * v) * ((cloudReflection V ![E, v * E, 0, 0] 0 - E) / E)
      = 4 * V ^ 2 / (1 - V ^ 2) := by
  have h1 : 1 - V ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one V).2 hV)).ne'
  rw [cloudReflection_energy hV, cloudReflection_energy (by rwa [abs_neg]), neg_sq]
  field_simp
  ring

end PhysicsMath.Astrophysics.CosmicRays
