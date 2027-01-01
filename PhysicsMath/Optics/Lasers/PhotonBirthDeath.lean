module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Optics.QuantumOptics.PhotonStatistics

/-!
# The photons of a laser: the theory of Scully and Lamb

The number `n` of photons in the mode grows at the rate `A (n+1)/(1 + (n+1)/s)` and falls at the
rate `C n`: `A` is the gain, `C` the loss, and `s` the number of photons that saturates the gain.
There is exactly one stationary distribution,
`p_{n+1}/p_n = x/(n + 1 + s)` with `x = A s/C`, for all `A`, `C`, `s`. Without saturation
(`s = ∞`) it is that of thermal light with the ratio `A/C`, and there is none for `A ≥ C`. The
moments are exactly `⟨n⟩ = x - s + s p₀` and `Var n = x - s p₀ ⟨n⟩`. `PhotonTransition.lean` treats
the limit `s → ∞`.

## Physical assumptions
The birth and death process of the photons with these rates (`saturatedGain`, `cavityLoss`) is an
input that describes the model. `A ≥ 0`, `C > 0`, `s > 0`.

## Main definitions
- `IsStationaryPhotons up down p`: the stationary master equation of the chain on `ℕ`
- `saturatedGain`, `cavityLoss`: the rates
- `lambStatistics x s`: the distribution `p_n ∝ x^n / ((s+1) ⋯ (s+n))`

## Main results
- `isStationaryPhotons_iff_flux`: stationary means that no net flux passes between `n` and `n+1`
- `isStationaryPhotons_saturated_iff`: **exactly one stationary distribution**
- `isStationaryPhotons_linear_iff`, `not_isStationaryPhotons_linear`: thermal light below
  threshold, none above, without saturation
- `meanPhotonNumber_lambStatistics`, `photonVariance_lambStatistics`,
  `secondOrderCoherence_lambStatistics`

## Not covered
The quantum master equation of the field, of which this is the equation for the diagonal elements;
the time dependence of the distribution (for the mean with linear rates see
`Mathematics/LinearBirthDeath.lean`).

## References
- M. O. Scully, W. E. Lamb, *Quantum Theory of an Optical Maser. I. General Theory*, Phys. Rev.
  159, 208 (1967)
-/

@[expose] public section

open Real Filter Finset PhysicsMath.Optics.QuantumOptics
open scoped Topology

namespace PhysicsMath.Optics.Lasers

/-- The **stationary master equation** of a birth and death process on the number of photons:
`up n` is the rate of `n → n+1`, `down n` that of `n → n-1`; for each `n` the gains of the
probability `p n` equal its losses. -/
structure IsStationaryPhotons (up down p : ℕ → ℝ) : Prop where
  /-- The balance of the state without photons. -/
  zero : down 1 * p 1 = up 0 * p 0
  /-- The balance of the state with `n + 1` photons. -/
  succ : ∀ n, down (n + 2) * p (n + 2) + up n * p n = (up (n + 1) + down (n + 1)) * p (n + 1)

/-- **Stationary means detailed balance** on the chain: the net flux between `n` and `n + 1` is
zero. -/
theorem isStationaryPhotons_iff_flux {up down p : ℕ → ℝ} :
    IsStationaryPhotons up down p ↔ ∀ n, up n * p n = down (n + 1) * p (n + 1) := by
  constructor
  · intro h n
    induction n with
    | zero => exact h.zero.symm
    | succ n ih => linear_combination ih - h.succ n
  · intro h
    exact ⟨(h 0).symm, fun n => by linear_combination h n - h (n + 1)⟩

/-- The rate of emission into a mode with `n` photons with saturation: `A (n+1)/(1 + (n+1)/s)`. -/
noncomputable def saturatedGain (A s : ℝ) (n : ℕ) : ℝ := A * (n + 1) / (1 + (n + 1) / s)

/-- The rate at which the cavity loses one of `n` photons, `C n`. -/
def cavityLoss (C : ℝ) (n : ℕ) : ℝ := C * n

/-! ### The distribution -/

/-- The unnormalized probability `x^n / ((s+1) ⋯ (s+n))`. -/
noncomputable def lambWeight (x s : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, x / (s + k + 1)

variable {x s : ℝ} {n : ℕ}

@[simp]
theorem lambWeight_zero : lambWeight x s 0 = 1 := prod_range_zero _

theorem lambWeight_succ (n : ℕ) :
    lambWeight x s (n + 1) = lambWeight x s n * (x / (s + n + 1)) := prod_range_succ _ _

theorem lambWeight_nonneg (hx : 0 ≤ x) (hs : 0 ≤ s) (n : ℕ) : 0 ≤ lambWeight x s n :=
  prod_nonneg fun k _ => div_nonneg hx (by positivity)

/-- The weights fall faster than any geometric sequence: the second moment is finite. -/
theorem summable_sq_mul_lambWeight (hx : 0 ≤ x) (hs : 0 ≤ s) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * lambWeight x s n := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop ⌈8 * x⌉₊] with n hn
  have h8 : 8 * x ≤ n := Nat.ceil_le.1 hn
  have hw := lambWeight_nonneg hx hs n
  have hden : 0 < s + n + 1 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (lambWeight_nonneg hx hs _)),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw), lambWeight_succ]
  have hq : x / (s + n + 1) ≤ 1 / 8 := by
    rw [div_le_iff₀ hden]
    linarith
  have h2 : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (lambWeight x s n * (x / (s + n + 1)))
      ≤ 4 * ((n : ℝ) + 1) ^ 2 * (lambWeight x s n * (1 / 8)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left hq hw)
          (mul_nonneg hw (div_nonneg hx hden.le)) (by positivity)
    _ = 1 / 2 * (((n : ℝ) + 1) ^ 2 * lambWeight x s n) := by ring

theorem summable_lambWeight (hx : 0 ≤ x) (hs : 0 ≤ s) : Summable (lambWeight x s) := by
  refine (summable_sq_mul_lambWeight hx hs).of_nonneg_of_le (lambWeight_nonneg hx hs) fun n => ?_
  refine le_mul_of_one_le_left (lambWeight_nonneg hx hs n) (one_le_pow₀ ?_)
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- The normalization `Z = ∑ x^n / ((s+1) ⋯ (s+n))`. -/
noncomputable def lambSum (x s : ℝ) : ℝ := ∑' n, lambWeight x s n

theorem one_le_lambSum (hx : 0 ≤ x) (hs : 0 ≤ s) : 1 ≤ lambSum x s := by
  have := (summable_lambWeight hx hs).le_tsum 0 fun n _ => lambWeight_nonneg hx hs n
  rwa [lambWeight_zero] at this

theorem lambSum_pos (hx : 0 ≤ x) (hs : 0 ≤ s) : 0 < lambSum x s :=
  one_pos.trans_le (one_le_lambSum hx hs)

/-- **The photon statistics of the laser**, `p_n = x^n / ((s+1) ⋯ (s+n)) / Z`. -/
noncomputable def lambStatistics (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) : PhotonStatistics where
  prob n := lambWeight x s n / lambSum x s
  prob_nonneg n := div_nonneg (lambWeight_nonneg hx hs n) (lambSum_pos hx hs).le
  hasSum_prob := by
    have := (summable_lambWeight hx hs).hasSum.div_const (lambSum x s)
    rwa [← lambSum, div_self (lambSum_pos hx hs).ne'] at this
  summable_sq := by
    refine (((summable_sq_mul_lambWeight hx hs).div_const (lambSum x s))).of_nonneg_of_le
      (fun n => mul_nonneg (sq_nonneg _)
        (div_nonneg (lambWeight_nonneg hx hs n) (lambSum_pos hx hs).le)) fun n => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (div_nonneg (lambWeight_nonneg hx hs n) (lambSum_pos hx hs).le)
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) 2

theorem lambStatistics_prob (hx : 0 ≤ x) (hs : 0 ≤ s) (n : ℕ) :
    (lambStatistics x s hx hs).prob n = lambWeight x s n / lambSum x s := rfl

/-- The probability of the state without photons is `p₀ = 1/Z`. -/
theorem lambStatistics_prob_zero (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (lambStatistics x s hx hs).prob 0 = (lambSum x s)⁻¹ := by
  rw [lambStatistics_prob, lambWeight_zero, one_div]

/-- The recursion `(n + 1 + s) p_{n+1} = x p_n`. -/
theorem lambStatistics_prob_succ (hx : 0 ≤ x) (hs : 0 ≤ s) (n : ℕ) :
    ((n : ℝ) + 1 + s) * (lambStatistics x s hx hs).prob (n + 1)
      = x * (lambStatistics x s hx hs).prob n := by
  have h : s + n + 1 ≠ 0 := by positivity
  rw [lambStatistics_prob, lambStatistics_prob, lambWeight_succ]
  field_simp
  ring

/-! ### The stationary distribution -/

/-- The flux of the saturated gain vanishes exactly for the recursion. -/
private theorem flux_saturated_iff {A C s p q : ℝ} (hC : 0 < C) (hs : 0 < s) (n : ℕ) :
    saturatedGain A s n * p = cavityLoss C (n + 1) * q ↔ ((n : ℝ) + 1 + s) * q = A * s / C * p := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 + s ≠ 0 := by positivity
  have e : saturatedGain A s n = (n + 1) * (A * s) / (n + 1 + s) := by
    rw [saturatedGain]
    have := hs.ne'
    field_simp
    ring
  rw [e, cavityLoss, Nat.cast_succ, div_mul_eq_mul_div, div_eq_iff h2,
    show C * ((n : ℝ) + 1) * q * (n + 1 + s) = ((n : ℝ) + 1) * (C * ((n + 1 + s) * q)) by ring,
    mul_assoc, mul_right_inj' h1, div_mul_eq_mul_div, eq_div_iff hC.ne', mul_comm C]
  exact eq_comm

/-- **The laser has exactly one stationary distribution**, for every gain, loss and saturation:
`p` with `∑ p = 1` is stationary exactly if it is `lambStatistics (A s/C) s`. -/
theorem isStationaryPhotons_saturated_iff {A C s : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hs : 0 < s)
    {p : ℕ → ℝ} (hp : HasSum p 1) :
    IsStationaryPhotons (saturatedGain A s) (cavityLoss C) p ↔
      p = (lambStatistics (A * s / C) s (div_nonneg (mul_nonneg hA hs.le) hC.le) hs.le).prob := by
  set x := A * s / C with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hA hs.le) hC.le
  rw [isStationaryPhotons_iff_flux]
  simp only [flux_saturated_iff hC hs, ← hx]
  constructor
  · intro h
    have key : ∀ n, p n = p 0 * lambWeight x s n := fun n => by
      induction n with
      | zero => rw [lambWeight_zero, mul_one]
      | succ n ih =>
        have hd : s + n + 1 ≠ 0 := by positivity
        rw [lambWeight_succ, ← mul_assoc, ← ih, mul_div_assoc', eq_div_iff hd]
        linear_combination h n
    have h0 : p 0 * lambSum x s = 1 :=
      (((summable_lambWeight hx0 hs.le).hasSum.mul_left (p 0)).congr_fun key).unique hp
    funext n
    rw [lambStatistics_prob, key n, eq_div_iff (lambSum_pos hx0 hs.le).ne', mul_right_comm, h0,
      one_mul]
  · rintro rfl n
    exact lambStatistics_prob_succ hx0 hs.le n

/-! ### Without saturation -/

private theorem flux_linear_iff {A C p q : ℝ} (hC : 0 < C) (n : ℕ) :
    A * ((n : ℝ) + 1) * p = cavityLoss C (n + 1) * q ↔ q = A / C * p := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [cavityLoss, Nat.cast_succ, mul_right_comm A, mul_right_comm C, mul_left_inj' h1,
    div_mul_eq_mul_div, eq_div_iff hC.ne', mul_comm C]
  exact eq_comm

/-- Without saturation the stationary solutions are geometric with the ratio `A/C`. -/
private theorem eq_geometric_of_isStationaryPhotons {A C : ℝ} (hC : 0 < C) {p : ℕ → ℝ}
    (h : IsStationaryPhotons (fun n => A * (n + 1)) (cavityLoss C) p) (n : ℕ) :
    p n = p 0 * (A / C) ^ n := by
  rw [isStationaryPhotons_iff_flux] at h
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ n ih => rw [(flux_linear_iff hC n).1 (h n), ih, pow_succ]; ring

/-- **Below threshold and without saturation the light is thermal**: for `A < C` the only
stationary distribution is that of thermal light with the Boltzmann factor `A/C`. -/
theorem isStationaryPhotons_linear_iff {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hAC : A < C)
    {p : ℕ → ℝ} (hp : HasSum p 1) :
    IsStationaryPhotons (fun n => A * (n + 1)) (cavityLoss C) p ↔
      p = (thermalStatistics (div_nonneg hA hC.le) ((div_lt_one hC).2 hAC)).prob := by
  have h0 : 0 ≤ A / C := div_nonneg hA hC.le
  have h1 : A / C < 1 := (div_lt_one hC).2 hAC
  have hg : (thermalStatistics h0 h1).prob = fun n => (1 - A / C) * (A / C) ^ n := rfl
  rw [hg]
  constructor
  · intro h
    have key := eq_geometric_of_isStationaryPhotons hC h
    have hsum : p 0 * (1 - A / C)⁻¹ = 1 :=
      (((hasSum_geometric_of_lt_one h0 h1).mul_left (p 0)).congr_fun key).unique hp
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (sub_ne_zero.2 h1.ne')] at hsum
    funext n
    rw [key n, hsum]
  · rintro rfl
    rw [isStationaryPhotons_iff_flux]
    intro n
    rw [flux_linear_iff hC]
    ring

/-- **Above threshold there is no stationary distribution without saturation.** -/
theorem not_isStationaryPhotons_linear {A C : ℝ} (hC : 0 < C) (hAC : C ≤ A) {p : ℕ → ℝ}
    (hp : HasSum p 1) : ¬IsStationaryPhotons (fun n => A * (n + 1)) (cavityLoss C) p := by
  intro h
  have key := eq_geometric_of_isStationaryPhotons hC h
  have h1 : 1 ≤ A / C := (one_le_div hC).2 hAC
  have h0 : p 0 = 0 := by
    have hlim : Tendsto (fun n => |p n|) atTop (𝓝 0) := by
      simpa using hp.summable.tendsto_atTop_zero.abs
    have : |p 0| ≤ 0 := ge_of_tendsto' hlim fun n => by
      rw [key n, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans h1) n)]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h1)
    exact abs_nonpos_iff.1 this
  have : p = 0 := funext fun n => by rw [key n, h0, zero_mul, Pi.zero_apply]
  rw [this] at hp
  exact one_ne_zero (hp.unique hasSum_zero)

/-- The stationary light below threshold without saturation is that of a mode at the effective
temperature `ħω/log (C/A)`: its Boltzmann factor `e^{-ħω/T}` is `A/C`. -/
theorem exp_neg_quantum_div_effectiveTemperature {A C q : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hq : q ≠ 0) : exp (-(q / (q / log (C / A)))) = A / C := by
  rw [div_div_cancel₀ hq, exp_neg, exp_log (div_pos hC hA), inv_div]

/-! ### The moments -/

/-- **The mean photon number** is exactly `⟨n⟩ = x - s + s p₀`. -/
theorem meanPhotonNumber_lambStatistics (hx : 0 ≤ x) (hs : 0 ≤ s) :
    meanPhotonNumber (lambStatistics x s hx hs)
      = x - s + s * (lambStatistics x s hx hs).prob 0 := by
  set P := lambStatistics x s hx hs with hP
  have hm : HasSum (fun n : ℕ => (n : ℝ) * P.prob n) (meanPhotonNumber P) :=
    (summable_mean P).hasSum
  have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * P.prob (n + 1)) (meanPhotonNumber P) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * P.prob n) 1).2 hm
    simpa using this
  have h2 : HasSum (fun n => P.prob (n + 1)) (1 - P.prob 0) := by
    have := (hasSum_nat_add_iff' (f := P.prob) 1).2 P.hasSum_prob
    simpa using this
  have h3 := (h1.add (h2.mul_left s)).unique ((P.hasSum_prob.mul_left x).congr_fun fun n => by
    rw [← lambStatistics_prob_succ hx hs n, ← hP]
    push_cast
    ring)
  linear_combination h3

/-- **The variance of the photon number** is exactly `Var n = x - s p₀ ⟨n⟩`. -/
theorem photonVariance_lambStatistics (hx : 0 ≤ x) (hs : 0 ≤ s) :
    photonVariance (lambStatistics x s hx hs)
      = x - s * (lambStatistics x s hx hs).prob 0
          * meanPhotonNumber (lambStatistics x s hx hs) := by
  have hmean := meanPhotonNumber_lambStatistics hx hs
  set P := lambStatistics x s hx hs with hP
  have hm : HasSum (fun n : ℕ => (n : ℝ) * P.prob n) (meanPhotonNumber P) :=
    (summable_mean P).hasSum
  have hq : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * P.prob n)
      (∑' n : ℕ, (n : ℝ) ^ 2 * P.prob n) := P.summable_sq.hasSum
  have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * P.prob (n + 1))
      (∑' n : ℕ, (n : ℝ) ^ 2 * P.prob n) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) ^ 2 * P.prob n) 1).2 hq
    simpa using this
  have h2 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * P.prob (n + 1)) (meanPhotonNumber P) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * P.prob n) 1).2 hm
    simpa using this
  have h3 := (h1.add (h2.mul_left s)).unique
    (((hm.add P.hasSum_prob).mul_left x).congr_fun fun n => by
      have := lambStatistics_prob_succ hx hs n
      rw [← hP] at this
      push_cast
      linear_combination ((n : ℝ) + 1) * this)
  have h4 : pairMoment P = ∑' n : ℕ, (n : ℝ) ^ 2 * P.prob n - meanPhotonNumber P :=
    ((hq.sub hm).congr_fun fun n => by ring).tsum_eq
  rw [photonVariance_eq, h4]
  linear_combination h3 - meanPhotonNumber P * hmean

/-- **The second order coherence** of the laser. -/
theorem secondOrderCoherence_lambStatistics (hx : 0 < x) (hs : 0 ≤ s) :
    secondOrderCoherence (lambStatistics x s hx.le hs)
      = 1 + (x - s * (lambStatistics x s hx.le hs).prob 0
            * meanPhotonNumber (lambStatistics x s hx.le hs)
          - meanPhotonNumber (lambStatistics x s hx.le hs))
          / meanPhotonNumber (lambStatistics x s hx.le hs) ^ 2 := by
  have h1 : 0 < (lambStatistics x s hx.le hs).prob 1 := by
    have h := lambStatistics_prob_succ hx.le hs 0
    rw [lambStatistics_prob_zero, Nat.cast_zero, zero_add, zero_add] at h
    exact pos_of_mul_pos_right (h ▸ mul_pos hx (inv_pos.2 (lambSum_pos hx.le hs)))
      (by positivity)
  have hm : meanPhotonNumber (lambStatistics x s hx.le hs) ≠ 0 := by
    refine (h1.trans_le ?_).ne'
    have := (summable_mean (lambStatistics x s hx.le hs)).le_tsum 1 fun n _ =>
      mul_nonneg (Nat.cast_nonneg n) ((lambStatistics x s hx.le hs).prob_nonneg n)
    rwa [Nat.cast_one, one_mul] at this
  rw [← photonVariance_lambStatistics, secondOrderCoherence, photonVariance_eq]
  field_simp
  ring

end PhysicsMath.Optics.Lasers
