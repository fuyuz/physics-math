module

public import Mathlib.Analysis.Normed.Group.Tannery
public import PhysicsMath.Mathematics.RisingProductSum
public import PhysicsMath.Optics.Lasers.PhotonBirthDeath

/-!
# The laser threshold as a phase transition

For the stationary photons of `PhotonBirthDeath.lean` the number of photons `s` that saturates the
gain plays the part of the size of the system. Let `s → ∞` at a fixed ratio `r = A/C` of gain to
loss. Then `⟨n⟩/s → max (r - 1) 0`: an order parameter that vanishes below threshold. Below it
`⟨n⟩` stays finite, `r/(1 - r)`, and `g² → 2` as for thermal light; above it `g² → 1` as for
coherent light, and `Var n/⟨n⟩ → r/(r - 1)`; at threshold `⟨n⟩/√s → √(2/π)`. A sharp transition
exists only in the limit `s → ∞`.

## Physical assumptions
The rates of `PhotonBirthDeath.lean` (an input). `C > 0`. The hypothesis `hP` of the theorems says
that `P s` is a stationary distribution for the gain `A = r C` and the saturation number `s`; there
is exactly one (`isStationaryPhotons_saturated_iff`).

## Main results
- `tendsto_meanPhotonNumber_div`: **the order parameter**
- `tendsto_meanPhotonNumber_below`, `tendsto_secondOrderCoherence_below`
- `tendsto_secondOrderCoherence_above`, `tendsto_fanoFactor_above`
- `tendsto_meanPhotonNumber_threshold`

## Not covered
The width of the region of the transition and the distribution in it; the limit of the whole
distribution above threshold; times of relaxation.

## References
- M. O. Scully, W. E. Lamb, *Quantum Theory of an Optical Maser. I. General Theory*, Phys. Rev.
  159, 208 (1967)
- V. DeGiorgio, M. O. Scully, *Analogy between the Laser Threshold Region and a Second-Order Phase
  Transition*, Phys. Rev. A 2, 1170 (1970)
- R. Graham, H. Haken, *Laserlight — first example of a second-order phase transition far away
  from thermal equilibrium*, Z. Phys. 237, 31 (1970)
-/

@[expose] public section

open Real Filter Finset PhysicsMath.Optics.QuantumOptics PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Optics.Lasers

variable {r C : ℝ} {P : ℝ → PhotonStatistics}

/-! ### The weights for `x = r s` -/

private theorem lambWeight_le_pow (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    lambWeight (r * s) s n ≤ r ^ n := by
  refine (prod_le_prod₀ (fun k _ => div_nonneg (mul_nonneg hr hs) (by positivity))
    fun k _ => ?_).trans_eq (by rw [prod_const, card_range])
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hr

private theorem tendsto_lambWeight (r : ℝ) (n : ℕ) :
    Tendsto (fun s => lambWeight (r * s) s n) atTop (𝓝 (r ^ n)) := by
  have h : ∀ k : ℕ, Tendsto (fun s : ℝ => r * s / (s + k + 1)) atTop (𝓝 r) := fun k => by
    have h1 : Tendsto (fun s : ℝ => r / (1 + (k + 1) / s)) atTop (𝓝 (r / (1 + 0))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop tendsto_id).const_add 1)
        (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := hs.ne'
    field_simp
    ring
  have := tendsto_finsetProd (range n) fun k _ => h k
  rwa [prod_const, card_range] at this

/-- Below threshold a sum over the weights tends to the sum for thermal light. -/
private theorem tendsto_tsum_mul_lambWeight (hr : 0 ≤ r) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsum : Summable fun n => f n * r ^ n) :
    Tendsto (fun s => ∑' n, f n * lambWeight (r * s) s n) atTop (𝓝 (∑' n, f n * r ^ n)) := by
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun n => (tendsto_lambWeight r n).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs n
  have hw := lambWeight_nonneg (mul_nonneg hr hs) hs n
  rw [norm_of_nonneg (mul_nonneg (hf n) hw)]
  exact mul_le_mul_of_nonneg_left (lambWeight_le_pow hr hs n) (hf n)

/-- At and above threshold the normalization grows without bound. -/
private theorem tendsto_lambSum_atTop (hr : 1 ≤ r) :
    Tendsto (fun s => lambSum (r * s) s) atTop atTop := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine tendsto_atTop.2 fun M => ?_
  have h : Tendsto (fun s => ∑ n ∈ range (⌈M⌉₊ + 1), lambWeight (r * s) s n) atTop
      (𝓝 (∑ n ∈ range (⌈M⌉₊ + 1), r ^ n)) :=
    tendsto_finsetSum _ fun n _ => tendsto_lambWeight r n
  have hM : M < ∑ n ∈ range (⌈M⌉₊ + 1), r ^ n := by
    refine (Nat.le_ceil M).trans_lt ((Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le ?_)
    have := sum_le_sum (s := range (⌈M⌉₊ + 1)) (f := fun _ => (1 : ℝ)) (g := fun n => r ^ n)
      fun n _ => one_le_pow₀ hr
    simpa using this
  filter_upwards [h.eventually_const_lt hM, eventually_ge_atTop 0] with s hs hs0
  exact hs.le.trans ((summable_lambWeight (mul_nonneg hr0 hs0) hs0).sum_le_tsum _
    fun n _ => lambWeight_nonneg (mul_nonneg hr0 hs0) hs0 n)

/-- The probability of the dark state tends to `max (1 - r) 0`. -/
private theorem tendsto_inv_lambSum (hr : 0 ≤ r) :
    Tendsto (fun s => (lambSum (r * s) s)⁻¹) atTop (𝓝 (max (1 - r) 0)) := by
  rcases lt_or_ge r 1 with h | h
  · rw [max_eq_left (sub_nonneg.2 h.le)]
    have := tendsto_tsum_mul_lambWeight hr (f := fun _ => 1) (fun _ => zero_le_one)
      (by simpa using summable_geometric_of_lt_one hr h)
    simp only [one_mul] at this
    rw [tsum_geometric_of_lt_one hr h] at this
    have := this.inv₀ (inv_ne_zero (sub_pos.2 h).ne')
    rwa [inv_inv] at this
  · rw [max_eq_right (sub_nonpos.2 h)]
    exact (tendsto_lambSum_atTop h).inv_tendsto_atTop

/-- Above threshold the dark state is exponentially improbable: `s p₀ → 0`. -/
private theorem tendsto_mul_inv_lambSum (hr : 1 < r) :
    Tendsto (fun s => s * (lambSum (r * s) s)⁻¹) atTop (𝓝 0) := by
  set ε : ℝ := (r - 1) / 2 with hε
  have hε0 : 0 < ε := by positivity
  set q := r / (1 + ε) with hq
  have hq1 : 1 < q := by
    rw [hq, one_lt_div (by positivity)]
    linarith
  have hq0 : 0 < q := one_pos.trans hq1
  have hb : 0 < ε * log q := mul_pos hε0 (log_pos hq1)
  have hlim : Tendsto (fun s => q * (s * exp (-(ε * log q) * s))) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb).const_mul q
    simpa only [rpow_one, mul_zero] using this
  have hbound : ∀ s, 0 < s → s * (lambSum (r * s) s)⁻¹ ≤ q * (s * exp (-(ε * log q) * s)) := by
    intro s hs
    have hr0 : 0 ≤ r := zero_le_one.trans hr.le
    have hx : 0 ≤ r * s := mul_nonneg hr0 hs.le
    set m := ⌊ε * s⌋₊ with hm
    have hms : (m : ℝ) ≤ ε * s := Nat.floor_le (mul_nonneg hε0.le hs.le)
    have h1 : q ^ m ≤ lambWeight (r * s) s m := by
      refine (by rw [prod_const, card_range] : q ^ m = ∏ _k ∈ range m, q).trans_le
        (prod_le_prod₀ (fun _ _ => hq0.le) fun k hk => ?_)
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hk
      rw [hq, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hr0
    have h2 : q ^ m ≤ lambSum (r * s) s :=
      h1.trans ((summable_lambWeight hx hs.le).le_tsum m
        fun n _ => lambWeight_nonneg hx hs.le n)
    have h3 : exp (ε * log q * s) ≤ q * q ^ m := by
      rw [← pow_succ', ← rpow_natCast, rpow_def_of_pos hq0]
      refine exp_le_exp.2 ?_
      have := (Nat.lt_floor_add_one (ε * s)).le
      rw [← hm] at this
      push_cast
      nlinarith [log_pos hq1]
    have h4 : (lambSum (r * s) s)⁻¹ ≤ q * exp (-(ε * log q) * s) := by
      rw [neg_mul, exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (lambSum_pos hx hs.le)
        (div_pos hq0 (exp_pos _)), inv_div, div_le_iff₀ hq0]
      exact (h3.trans (mul_le_mul_of_nonneg_left h2 hq0.le)).trans_eq (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_left h4 hs.le).trans_eq (by ring)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_nonneg hs.le (inv_nonneg.2
      (lambSum_pos (mul_nonneg (zero_le_one.trans hr.le) hs.le) hs.le).le)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact hbound s hs

/-! ### The stationary statistics for large `s` -/

/-- The stationary distribution of the laser with `A = r C`. -/
private theorem prob_eq (hr : 0 ≤ r) (hC : 0 < C) {s : ℝ} (hs : 0 < s)
    (h : IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    (P s).prob = (lambStatistics (r * s) s (mul_nonneg hr hs.le) hs.le).prob := by
  have hx : r * C * s / C = r * s := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ hC.ne']
  rw [(isStationaryPhotons_saturated_iff (mul_nonneg hr hC.le) hC hs (P s).hasSum_prob).1 h]
  funext n
  simp only [lambStatistics_prob, hx]

/-- The mean photon number for large `s`. -/
private theorem eventually_mean_eq (hr : 0 ≤ r) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    ∀ᶠ s in atTop, 0 < s
      ∧ meanPhotonNumber (P s) = r * s - s + s * (lambSum (r * s) s)⁻¹
      ∧ photonVariance (P s) = r * s - s * (lambSum (r * s) s)⁻¹ * meanPhotonNumber (P s) := by
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hx : 0 ≤ r * s := mul_nonneg hr hs.le
  have e := prob_eq hr hC hs (hP s hs)
  have hm : meanPhotonNumber (P s) = meanPhotonNumber (lambStatistics (r * s) s hx hs.le) := by
    simp only [meanPhotonNumber, e]
  have hv : photonVariance (P s) = photonVariance (lambStatistics (r * s) s hx hs.le) := by
    simp only [photonVariance, hm, e]
  refine ⟨hs, ?_, ?_⟩
  · rw [hm, meanPhotonNumber_lambStatistics, lambStatistics_prob_zero]
  · rw [hv, photonVariance_lambStatistics, lambStatistics_prob_zero, hm]

/-- **The order parameter**: `⟨n⟩/s → max (r - 1) 0`. -/
theorem tendsto_meanPhotonNumber_div (hr : 0 ≤ r) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => meanPhotonNumber (P s) / s) atTop (𝓝 (max (r - 1) 0)) := by
  have e : max (r - 1) 0 = r - 1 + max (1 - r) 0 := by
    rcases le_total r 1 with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), add_zero]
  rw [e]
  refine ((tendsto_inv_lambSum hr).const_add (r - 1)).congr' ?_
  filter_upwards [eventually_mean_eq hr hC hP] with s ⟨hs, hm, _⟩
  have := hs.ne'
  rw [hm]
  field_simp

/-- The first two moments below threshold tend to those of thermal light. -/
private theorem tendsto_moments_below (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => meanPhotonNumber (P s)) atTop (𝓝 (r / (1 - r)))
      ∧ Tendsto (fun s => pairMoment (P s)) atTop (𝓝 (2 * (r / (1 - r)) ^ 2)) := by
  have hg := hasSum_geometric_descFactorial hr hr1
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  have hZ : Tendsto (fun s => (lambSum (r * s) s)⁻¹) atTop (𝓝 (1 - r)) := by
    have := tendsto_inv_lambSum hr
    rwa [max_eq_left (sub_nonneg.2 hr1.le)] at this
  -- a moment `⟨f(n)⟩` tends to the thermal one
  have key : ∀ (f : ℕ → ℝ) (v : ℝ), (∀ n, 0 ≤ f n) →
      HasSum (fun n => f n * ((1 - r) * r ^ n)) v →
      Tendsto (fun s => ∑' n, f n * (P s).prob n) atTop (𝓝 v) := by
    intro f v hf hv
    have hv' : HasSum (fun n => f n * r ^ n) (v / (1 - r)) := by
      refine (hv.div_const (1 - r)).congr_fun fun n => ?_
      field_simp
    have := (tendsto_tsum_mul_lambWeight hr hf hv'.summable).mul hZ
    rw [hv'.tsum_eq, div_mul_cancel₀ _ h1r] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [← tsum_mul_right, prob_eq hr hC hs (hP s hs)]
    exact tsum_congr fun n => by rw [lambStatistics_prob, mul_assoc, ← div_eq_mul_inv]
  refine ⟨key _ _ (fun n => Nat.cast_nonneg n) hg.2.1,
    key _ _ (fun n => ?_) hg.2.2⟩
  rcases n with _ | n
  · simp
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith

/-- **Below threshold** the mean number of photons stays finite, `⟨n⟩ → r/(1 - r)`. -/
theorem tendsto_meanPhotonNumber_below (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => meanPhotonNumber (P s)) atTop (𝓝 (r / (1 - r))) :=
  (tendsto_moments_below hr hr1 hC hP).1

/-- **Below threshold the light is thermal**: `g² → 2`. -/
theorem tendsto_secondOrderCoherence_below (hr : 0 < r) (hr1 : r < 1) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => secondOrderCoherence (P s)) atTop (𝓝 2) := by
  have h := tendsto_moments_below hr.le hr1 hC hP
  have hm : r / (1 - r) ≠ 0 := (div_pos hr (sub_pos.2 hr1)).ne'
  have := h.2.div (h.1.pow 2) (pow_ne_zero 2 hm)
  rwa [mul_div_assoc, div_self (pow_ne_zero 2 hm), mul_one] at this

private theorem tendsto_meanPhotonNumber_above (hr : 1 < r) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => meanPhotonNumber (P s)) atTop atTop := by
  have h := tendsto_meanPhotonNumber_div (zero_le_one.trans hr.le) hC hP
  rw [max_eq_left (sub_nonneg.2 hr.le)] at h
  refine (tendsto_id.atTop_mul_pos (sub_pos.2 hr) h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [id_eq, mul_div_cancel₀ _ hs.ne']

/-- **Above threshold** the ratio of the variance to the mean is `r/(r - 1)`. -/
theorem tendsto_fanoFactor_above (hr : 1 < r) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => photonVariance (P s) / meanPhotonNumber (P s)) atTop
      (𝓝 (r / (r - 1))) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have h := tendsto_meanPhotonNumber_div hr0 hC hP
  rw [max_eq_left (sub_nonneg.2 hr.le)] at h
  have := ((tendsto_const_nhds (x := r)).div h (sub_pos.2 hr).ne').sub
    (tendsto_mul_inv_lambSum hr)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_mean_eq hr0 hC hP,
    (tendsto_meanPhotonNumber_above hr hC hP).eventually_gt_atTop 0] with s ⟨hs, _, hv⟩ hm
  have := hs.ne'
  have := hm.ne'
  simp only [Pi.div_apply]
  rw [hv]
  field_simp

/-- **Above threshold the light is coherent** in the second order: `g² → 1`. -/
theorem tendsto_secondOrderCoherence_above (hr : 1 < r) (hC : 0 < C)
    (hP : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (r * C) s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => secondOrderCoherence (P s)) atTop (𝓝 1) := by
  have hm := tendsto_meanPhotonNumber_above hr hC hP
  have h := (((tendsto_fanoFactor_above hr hC hP).sub_const 1).mul
    hm.inv_tendsto_atTop).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with s hs
  have := hs.ne'
  rw [secondOrderCoherence, Pi.inv_apply, photonVariance_eq]
  field_simp
  ring

/-- **At threshold** the number of photons grows like the square root of `s`,
`⟨n⟩/√s → √(2/π)`. -/
theorem tendsto_meanPhotonNumber_threshold (hC : 0 < C)
    (hP : ∀ s, 0 < s → IsStationaryPhotons (saturatedGain C s) (cavityLoss C) (P s).prob) :
    Tendsto (fun s => meanPhotonNumber (P s) / √s) atTop (𝓝 √(2 / π)) := by
  have hP' : ∀ s, 0 < s →
      IsStationaryPhotons (saturatedGain (1 * C) s) (cavityLoss C) (P s).prob := by
    simpa only [one_mul] using hP
  have h := tendsto_tsum_risingRatio_div_sqrt.inv₀
    (sqrt_pos.2 (div_pos pi_pos two_pos)).ne'
  rw [← sqrt_inv, inv_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_mean_eq zero_le_one hC hP'] with s ⟨hs, hm, _⟩
  have e : lambSum (1 * s) s = ∑' n : ℕ, ∏ k ∈ range n, s / (s + k + 1) := by
    simp only [lambSum, lambWeight, one_mul]
  simp only [one_mul, sub_self, zero_add] at hm e
  rw [hm, inv_div, e]
  have h1 : (√s) ^ 2 = s := sq_sqrt hs.le
  have h2 : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  generalize (∑' n : ℕ, ∏ k ∈ range n, s / (s + k + 1)) = Z
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv s, div_sqrt]

end PhysicsMath.Optics.Lasers
