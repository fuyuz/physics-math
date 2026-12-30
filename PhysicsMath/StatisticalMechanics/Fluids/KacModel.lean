module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.StatisticalMechanics.Fluids.Tonks

/-!
# Hard rods with an attraction of infinite range

Tonks' gas of `Tonks.lean` with an additional energy `-α N²/L` for `N` rods on a segment of length
`L`: every rod attracts every other one equally, weakly in a long segment. The grand partition
function is `Ξ_L = ∑ z^N Q_N e^{βαN²/L}/N!`, and
`(1/L) log Ξ_L → sup_{0 < ρ < 1/a} G(ρ)`, with
`G(ρ) = ρ log z + ρ log ((1 - aρ)/ρ) + ρ + βαρ²`. Without attraction the limit is the pressure of
Tonks' gas, `P e^{aP} = z`.

The limit is exact for this model. The model itself is a simplification: the attraction of equal
strength at all distances stands for an attraction of very long range (Kac, Uhlenbeck and Hemmer
take that limit of a potential `-α γ e^{-γ|x|}/2`; this limit is not proved here).

## Physical assumptions
- Hard rods of length `a`.
- The attraction `-α N²/L` (inputs that describe the system).

## Main definitions
- `kacPartitionSum`: `Ξ_L`
- `kacFunctional`: `G`

## Main results
- `tendsto_log_kacPartitionSum_div`: `(1/L) log Ξ_L → sup G`
- `tendsto_log_partitionSum_rods_div`: without attraction, `(1/L) log Ξ_L → P` with
  `P e^{aP} = z`

## Not covered
The limit of an attraction of finite range `1/γ` as `γ → 0`; higher dimensions.

## References
- M. Kac, G. E. Uhlenbeck, P. C. Hemmer, *On the van der Waals Theory of the Vapor-Liquid
  Equilibrium. I. Discussion of a One-Dimensional Model*, J. Math. Phys. **4**, 216 (1963)
- J. L. Lebowitz, O. Penrose, *Rigorous Treatment of the Van Der Waals-Maxwell Theory of the
  Liquid-Vapor Transition*, J. Math. Phys. **7**, 98 (1966)
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {a α β z L ρ : ℝ}

/-- The grand partition function `Ξ_L = ∑ z^N Q_N e^{βαN²/L}/N!` of rods of length `a` on a segment
of length `L` with the energy `-α N²/L`. -/
noncomputable def kacPartitionSum (a α β z L : ℝ) : ℝ :=
  ∑' N : ℕ, z ^ N / N ! * configIntegral (volume.restrict (Icc 0 L)) (hardSphereFactor a) N
    * exp (β * α * N ^ 2 / L)

/-- `G(ρ) = ρ log z + ρ log ((1 - aρ)/ρ) + ρ + βαρ²`, the function of the density whose supremum
gives the pressure. It is meant for `0 < ρ < 1/a`. -/
noncomputable def kacFunctional (a α β z ρ : ℝ) : ℝ :=
  ρ * log z + ρ * log ((1 - a * ρ) / ρ) + ρ + β * α * ρ ^ 2

theorem kacPartitionSum_zero_attraction (a β z L : ℝ) :
    kacPartitionSum a 0 β z L
      = partitionSum (volume.restrict (Icc 0 L)) (hardSphereFactor a) z := by
  simp [kacPartitionSum, partitionSum]

private theorem one_sub_mul_pos (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) : 0 < 1 - a * ρ := by
  have := mul_lt_mul_of_pos_left h.2 ha
  rw [mul_inv_cancel₀ ha.ne'] at this
  linarith

/-- The values of `G` on the densities are bounded above. -/
theorem bddAbove_kacFunctional (ha : 0 < a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℝ) :
    BddAbove (kacFunctional a α β z '' Ioo 0 a⁻¹) := by
  refine ⟨a⁻¹ * |log z| + 1 + a⁻¹ + β * α * a⁻¹ ^ 2, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have h1 := one_sub_mul_pos ha hρ
  have h2 : ρ * log z ≤ a⁻¹ * |log z| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hρ.1.le).trans
      (mul_le_mul_of_nonneg_right hρ.2.le (abs_nonneg _))
  have h3 : ρ * log ((1 - a * ρ) / ρ) ≤ 1 := by
    have h4 := log_le_sub_one_of_pos (div_pos h1 hρ.1)
    have h5 := mul_le_mul_of_nonneg_left h4 hρ.1.le
    rw [mul_sub, mul_div_cancel₀ _ hρ.1.ne'] at h5
    linarith [mul_pos ha hρ.1, hρ.1]
  have h6 : β * α * ρ ^ 2 ≤ β * α * a⁻¹ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le hρ.2.le 2) (mul_nonneg hβ hα)
  simp only [kacFunctional]
  linarith [hρ.2]

/-- `G(ρ) → 0` for `ρ → 0`: hence the supremum is not negative. -/
private theorem sSup_kacFunctional_nonneg (ha : 0 < a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℝ) :
    0 ≤ sSup (kacFunctional a α β z '' Ioo 0 a⁻¹) := by
  set g : ℝ → ℝ := fun ρ => ρ * log z + (ρ * log (1 - a * ρ) + negMulLog ρ) + ρ + β * α * ρ ^ 2
    with hg
  have hcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun ρ : ℝ => log (1 - a * ρ)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have h2 : ContinuousAt negMulLog 0 := continuous_negMulLog.continuousAt
    simp only [hg]
    fun_prop
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 : g 0 = 0 := by simp [hg]
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 ha)] with ρ hρ
  refine le_csSup (bddAbove_kacFunctional ha hα hβ z) ⟨ρ, hρ, ?_⟩
  simp only [kacFunctional, hg, log_div (one_sub_mul_pos ha hρ).ne' hρ.1.ne', negMulLog_def]
  ring

/-- The terms of `Ξ_L`. -/
private noncomputable def kacTerm (a α β z L : ℝ) (N : ℕ) : ℝ :=
  z ^ N / N ! * configIntegral (volume.restrict (Icc 0 L)) (hardSphereFactor a) N
    * exp (β * α * N ^ 2 / L)

private theorem kacTerm_nonneg (hz : 0 ≤ z) (N : ℕ) : 0 ≤ kacTerm a α β z L N :=
  mul_nonneg (mul_nonneg (by positivity) (configIntegral_nonneg (isStableFactor_rods a).nonneg))
    (exp_pos _).le

/-- The rods do not fit if `N` is large. -/
private theorem kacTerm_eq_zero (ha : 0 < a) (hL : 0 ≤ L) {N : ℕ} (hN : ⌊L / a⌋₊ + 2 ≤ N) :
    kacTerm a α β z L N = 0 := by
  have h1 : L / a < (N : ℝ) - 1 := by
    have h2 := Nat.lt_floor_add_one (L / a)
    have h3 : ((⌊L / a⌋₊ : ℝ)) + 2 ≤ N := by exact_mod_cast hN
    linarith
  have h4 : ¬((N : ℝ) - 1) * a ≤ L := by
    rw [not_le]
    rwa [div_lt_iff₀ ha] at h1
  rw [kacTerm, configIntegral_rods ha hL, ite_eq_right h4, mul_zero, zero_mul]

private theorem kacPartitionSum_eq_sum (ha : 0 < a) (hL : 0 ≤ L) :
    kacPartitionSum a α β z L = ∑ N ∈ Finset.range (⌊L / a⌋₊ + 2), kacTerm a α β z L N :=
  tsum_eq_sum fun _ hN => kacTerm_eq_zero ha hL (not_lt.1 (mt Finset.mem_range.2 hN))

private theorem one_le_kacPartitionSum (ha : 0 < a) (hz : 0 ≤ z) (hL : 0 ≤ L) :
    1 ≤ kacPartitionSum a α β z L := by
  rw [kacPartitionSum_eq_sum ha hL]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun N _ => kacTerm_nonneg hz N)
    (Finset.mem_range.2 (Nat.succ_pos (⌊L / a⌋₊ + 1))))
  simp [kacTerm, configIntegral_zero]

/-- Every term is at most `exp (L' sup G + 2βα/a)`, with `L' = L + a`. -/
private theorem kacTerm_le (ha : 0 < a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hz : 0 < z) (haL : a ≤ L)
    (N : ℕ) :
    kacTerm a α β z L N
      ≤ exp ((L + a) * sSup (kacFunctional a α β z '' Ioo 0 a⁻¹) + 2 * (β * α) / a) := by
  set S := sSup (kacFunctional a α β z '' Ioo 0 a⁻¹) with hS
  have hL : 0 < L := ha.trans_le haL
  have hS0 : 0 ≤ S := sSup_kacFunctional_nonneg ha hα hβ z
  have hb : 0 ≤ β * α := mul_nonneg hβ hα
  have hrhs : 0 ≤ (L + a) * S + 2 * (β * α) / a :=
    add_nonneg (mul_nonneg (by linarith) hS0) (div_nonneg (by linarith) ha.le)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [kacTerm, configIntegral_zero] using hrhs
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [kacTerm, configIntegral_rods ha hL.le]
  split_ifs with hfit
  swap
  · rw [mul_zero, zero_mul]; exact (exp_pos _).le
  set ℓ := L - ((N : ℝ) - 1) * a with hℓ
  rcases (show 0 ≤ ℓ by linarith).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow hN.ne', mul_zero, zero_mul]; exact (exp_pos _).le
  set ρ := (N : ℝ) / (L + a) with hρ
  have hLa : 0 < L + a := by linarith
  have hρ0 : 0 < ρ := div_pos hN' hLa
  have h1 : 1 - a * ρ = ℓ / (L + a) := by
    rw [hρ, hℓ]; field_simp; ring
  have hρ1 : ρ < a⁻¹ := by
    have h2 : 0 < 1 - a * ρ := h1 ▸ div_pos h0 hLa
    rw [inv_eq_one_div, lt_div_iff₀ ha]
    linarith
  have hG : kacFunctional a α β z ρ ≤ S :=
    le_csSup (bddAbove_kacFunctional ha hα hβ z) ⟨ρ, ⟨hρ0, hρ1⟩, rfl⟩
  -- `1/N! ≤ e^N/N^N`
  have hfac : z ^ N / N ! * ℓ ^ N ≤ exp (N * (log z + log (ℓ / N) + 1)) := by
    have h2 : (N : ℝ) ^ N / N ! ≤ exp N := pow_div_factorial_le_exp _ hN'.le N
    have h3 : z ^ N / N ! * ℓ ^ N = (z * (ℓ / N)) ^ N * ((N : ℝ) ^ N / N !) := by
      rw [mul_pow, div_pow]
      have := pow_ne_zero N hN'.ne'
      field_simp
    have h4 : exp (N * (log z + log (ℓ / N) + 1)) = (z * (ℓ / N)) ^ N * exp N := by
      rw [← log_mul hz.ne' (div_pos h0 hN').ne', mul_add, mul_one, exp_add, exp_natCast_mul,
        exp_log (mul_pos hz (div_pos h0 hN'))]
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (mul_pos hz (div_pos h0 hN')).le _)
  refine (mul_le_mul_of_nonneg_right hfac (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h5 : ℓ / N = (1 - a * ρ) / ρ := by
    rw [h1, hρ]; field_simp
  have h6 : (N : ℝ) * (log z + log (ℓ / N) + 1) + β * α * N ^ 2 / L
      = (L + a) * kacFunctional a α β z ρ + β * α * (N ^ 2 * a / (L * (L + a))) := by
    have h7 : (N : ℝ) = (L + a) * ρ := by rw [hρ]; field_simp
    rw [h5, kacFunctional, h7]
    field_simp
    ring
  have h8 : (N : ℝ) ^ 2 * a / (L * (L + a)) ≤ 2 / a := by
    have h9 : (N : ℝ) * a ≤ L + a := by
      have := sub_nonneg.2 hfit
      linarith
    rw [div_le_div_iff₀ (mul_pos hL hLa) ha]
    have h10 := pow_le_pow_left₀ (mul_nonneg hN'.le ha.le) h9 2
    nlinarith [mul_le_mul_of_nonneg_right (show L + a ≤ 2 * L by linarith) hLa.le]
  have h11 := mul_le_mul_of_nonneg_left h8 hb
  have h12 := mul_le_mul_of_nonneg_left hG hLa.le
  rw [h6]
  refine add_le_add h12 (h11.trans_eq ?_)
  ring

/-- The logarithm of the term with `N ≈ ρL` rods, divided by `L`, tends to `G(ρ)`. -/
private theorem tendsto_log_kacTerm_div (ha : 0 < a) (hz : 0 < z) (hρ : ρ ∈ Ioo 0 a⁻¹) :
    Tendsto (fun L => log (kacTerm a α β z L ⌊ρ * L⌋₊) / L) atTop
      (𝓝 (kacFunctional a α β z ρ)) := by
  have h1 := one_sub_mul_pos ha hρ
  have hρ0 := hρ.1
  set N : ℝ → ℕ := fun L => ⌊ρ * L⌋₊ with hNdef
  have hq : Tendsto (fun L => (N L : ℝ) / L) atTop (𝓝 ρ) :=
    tendsto_nat_floor_mul_div_atTop hρ0.le
  have hNt : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hρ0)
  -- the error of Stirling's formula
  set err : ℝ → ℝ := fun L => (log (N L)! - (N L * log (N L) - N L)) / L with herr
  have herr0 : Tendsto err atTop (𝓝 0) := by
    set c := log (Stirling.stirlingSeq 1) + log 2 with hc
    have hb : Tendsto (fun L : ℝ => (c + log (ρ * L + 1)) / L) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h3 : Tendsto (fun L : ℝ => ρ * L + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hρ0)
      have h4 : Tendsto (fun L : ℝ => ρ + L⁻¹) atTop (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      have h5 := (h2.comp h3).mul h4
      rw [zero_mul] at h5
      have h6 : Tendsto (fun L : ℝ => c / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h7 := h6.add h5
      rw [add_zero] at h7
      refine h7.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      have : ρ * L + 1 ≠ 0 := by positivity
      simp only [Function.comp_apply]
      field_simp
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [herr, Real.norm_eq_abs, abs_div, abs_of_pos hL]
    refine div_le_div_of_nonneg_right
      ((PhysicsMath.Mathematics.abs_log_factorial_sub_le (N L)).trans ?_) hL.le
    refine add_le_add_right (log_le_log (by positivity) ?_) _
    have := Nat.floor_le (mul_nonneg hρ0.le hL.le)
    linarith
  set F : ℝ → ℝ := fun L => (N L : ℝ) / L
      * (log z + log ((1 - a * ((N L : ℝ) / L) + a / L) / ((N L : ℝ) / L)) + 1)
    + β * α * ((N L : ℝ) / L) ^ 2 - err L with hF
  have hlim : Tendsto F atTop (𝓝 (kacFunctional a α β z ρ)) := by
    have h2 : Tendsto (fun L => (1 - a * ((N L : ℝ) / L) + a / L) / ((N L : ℝ) / L)) atTop
        (𝓝 ((1 - a * ρ) / ρ)) := by
      have h3 := ((hq.const_mul a).const_sub 1).add
        (tendsto_const_nhds (x := a).div_atTop tendsto_id)
      rw [add_zero] at h3
      exact h3.div hq hρ0.ne'
    have h4 := ((hq.mul (((h2.log (div_pos h1 hρ0).ne').const_add (log z)).add_const 1)).add
      ((hq.pow 2).const_mul (β * α))).sub herr0
    have h5 : ρ * (log z + log ((1 - a * ρ) / ρ) + 1) + β * α * ρ ^ 2 - 0
        = kacFunctional a α β z ρ := by
      rw [kacFunctional]; ring
    rwa [h5] at h4
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hNt.eventually_gt_atTop 0] with L hL hN
  have hN' : (0 : ℝ) < N L := Nat.cast_pos.2 hN
  have hNle : (N L : ℝ) ≤ ρ * L := Nat.floor_le (mul_nonneg hρ0.le hL.le)
  have hℓ : 0 < L - ((N L : ℝ) - 1) * a := by
    have h2 := mul_le_mul_of_nonneg_right hNle ha.le
    have h3 := mul_pos h1 hL
    nlinarith
  have hf : ((N L)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hz' := pow_ne_zero (N L) hz.ne'
  have h4 : (1 - a * ((N L : ℝ) / L) + a / L) / ((N L : ℝ) / L)
      = (L - ((N L : ℝ) - 1) * a) / N L := by
    have := hL.ne'
    field_simp
    ring
  change F L = log (kacTerm a α β z L (N L)) / L
  rw [kacTerm, configIntegral_rods ha hL.le, ite_eq_left (sub_pos.1 hℓ).le,
    log_mul (mul_ne_zero (div_ne_zero hz' hf) (pow_ne_zero _ hℓ.ne')) (exp_ne_zero _),
    log_mul (div_ne_zero hz' hf) (pow_ne_zero _ hℓ.ne'), log_div hz' hf, log_pow, log_pow,
    log_exp]
  simp only [hF, herr, h4]
  rw [log_div hℓ.ne' hN'.ne']
  have := hL.ne'
  field_simp
  ring

/-- **The pressure of the model**: `(1/L) log Ξ_L → sup_{0 < ρ < 1/a} G(ρ)`. -/
theorem tendsto_log_kacPartitionSum_div (ha : 0 < a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hz : 0 < z) :
    Tendsto (fun L => log (kacPartitionSum a α β z L) / L) atTop
      (𝓝 (sSup (kacFunctional a α β z '' Ioo 0 a⁻¹))) := by
  set S := sSup (kacFunctional a α β z '' Ioo 0 a⁻¹) with hS
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- the lower bound: one term
    have hne : (kacFunctional a α β z '' Ioo 0 a⁻¹).Nonempty :=
      (nonempty_Ioo.2 (inv_pos.2 ha)).image _
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, hcρ⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [(tendsto_log_kacTerm_div (α := α) (β := β) ha hz hρ).eventually
        (eventually_gt_nhds hcρ), eventually_gt_atTop 0,
      (tendsto_id.const_mul_atTop hρ.1).eventually_ge_atTop 1] with L h1 hL hρL
    refine h1.trans_le (div_le_div_of_nonneg_right ?_ hL.le)
    have hN : 0 < ⌊ρ * L⌋₊ := Nat.floor_pos.2 hρL
    have hfit : ((⌊ρ * L⌋₊ : ℝ) - 1) * a < L := by
      have h2 := Nat.floor_le (mul_nonneg hρ.1.le hL.le)
      have h3 := mul_le_mul_of_nonneg_right h2 ha.le
      have h4 := mul_pos (one_sub_mul_pos ha hρ) hL
      nlinarith
    have hpos : 0 < kacTerm a α β z L ⌊ρ * L⌋₊ := by
      rw [kacTerm, configIntegral_rods ha hL.le, ite_eq_left hfit.le]
      exact mul_pos (mul_pos (div_pos (pow_pos hz _) (Nat.cast_pos.2 (Nat.factorial_pos _)))
        (pow_pos (sub_pos.2 hfit) _)) (exp_pos _)
    refine log_le_log hpos ?_
    rw [kacPartitionSum_eq_sum ha hL.le]
    refine Finset.single_le_sum (fun N _ => kacTerm_nonneg hz.le N) (Finset.mem_range.2 ?_)
    by_contra h
    exact hpos.ne' (kacTerm_eq_zero ha hL.le (not_lt.1 h))
  · -- the upper bound: the number of terms times the largest one
    set C := a * S + 2 * (β * α) / a with hC
    have hlim : Tendsto (fun L => log (L / a + 2) / L + S + C / L) atTop (𝓝 (0 + S + 0)) := by
      refine (Tendsto.add_const _ ?_).add (tendsto_const_nhds.div_atTop tendsto_id)
      have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun L : ℝ => L / a + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const ha)
      have h3 : Tendsto (fun L : ℝ => a⁻¹ + 2 * L⁻¹) atTop (𝓝 (a⁻¹ + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul 2)
      have h4 := (h1.comp h2).mul h3
      rw [zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      have : L / a + 2 ≠ 0 := by positivity
      simp only [Function.comp_apply]
      field_simp
    rw [zero_add, add_zero] at hlim
    filter_upwards [hlim.eventually (eventually_lt_nhds hc), eventually_ge_atTop a] with L h1 haL
    have hL : 0 < L := ha.trans_le haL
    refine lt_of_le_of_lt ?_ h1
    have h2 : kacPartitionSum a α β z L
        ≤ (L / a + 2) * exp ((L + a) * S + 2 * (β * α) / a) := by
      rw [kacPartitionSum_eq_sum ha hL.le]
      refine (Finset.sum_le_sum fun N _ => kacTerm_le ha hα hβ hz haL N).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_two]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (div_nonneg hL.le ha.le)) 2)
        (exp_pos _).le
    have h3 := log_le_log (zero_lt_one.trans_le (one_le_kacPartitionSum ha hz.le hL.le)) h2
    have h4 : (0 : ℝ) < L / a + 2 := by positivity
    rw [log_mul h4.ne' (exp_ne_zero _), log_exp] at h3
    refine (div_le_div_of_nonneg_right h3 hL.le).trans_eq ?_
    rw [hC]
    field_simp
    ring

/-! ### Tonks' gas at a given fugacity -/

/-- For `z > 0` there is a pressure `P > 0` with `P e^{aP} = z`. -/
theorem exists_mul_exp_eq (ha : 0 ≤ a) (hz : 0 < z) : ∃ P, 0 < P ∧ P * exp (a * P) = z := by
  have hc : Continuous fun P : ℝ => P * exp (a * P) := by fun_prop
  have h1 : z ≤ z * exp (a * z) :=
    le_mul_of_one_le_right hz.le (one_le_exp (mul_nonneg ha hz.le))
  have hmem : z ∈ Icc (0 * exp (a * 0)) (z * exp (a * z)) := ⟨by rw [zero_mul]; exact hz.le, h1⟩
  obtain ⟨P, hP, h⟩ := intermediate_value_Icc hz.le hc.continuousOn hmem
  refine ⟨P, hP.1.lt_of_ne fun h0 => ?_, h⟩
  simp only [← h0, zero_mul] at h
  exact hz.ne h

/-- The supremum of `G` without attraction is the solution of `P e^{aP} = z`. -/
theorem sSup_kacFunctional_zero {P : ℝ} (ha : 0 < a) (hP : 0 < P) (h : P * exp (a * P) = z)
    (β : ℝ) : sSup (kacFunctional a 0 β z '' Ioo 0 a⁻¹) = P := by
  have hlz : log z = log P + a * P := by rw [← h, log_mul hP.ne' (exp_ne_zero _), log_exp]
  have h1 : 0 < 1 + a * P := by positivity
  refine (IsGreatest.csSup_eq ⟨⟨P / (1 + a * P), ⟨div_pos hP h1, ?_⟩, ?_⟩, ?_⟩)
  · rw [inv_eq_one_div, div_lt_div_iff₀ h1 ha]
    linarith
  · have h2 : (1 - a * (P / (1 + a * P))) / (P / (1 + a * P)) = P⁻¹ := by
      field_simp
      ring
    rw [kacFunctional, h2, log_inv, hlz]
    field_simp
    ring
  · rintro _ ⟨ρ, hρ, rfl⟩
    have h2 := one_sub_mul_pos ha hρ
    have h3 := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (mul_pos hP h2) hρ.1)) hρ.1.le
    rw [mul_sub ρ, mul_div_cancel₀ _ hρ.1.ne', log_div (mul_pos hP h2).ne' hρ.1.ne',
      log_mul hP.ne' h2.ne'] at h3
    rw [kacFunctional, hlz, log_div h2.ne' hρ.1.ne']
    nlinarith

/-- **The pressure of Tonks' gas at the fugacity `z`**: `(1/L) log Ξ_L → P` with `P e^{aP} = z`. -/
theorem tendsto_log_partitionSum_rods_div {P : ℝ} (ha : 0 < a) (hP : 0 < P)
    (h : P * exp (a * P) = z) :
    Tendsto (fun L => log (partitionSum (volume.restrict (Icc 0 L)) (hardSphereFactor a) z) / L)
      atTop (𝓝 P) := by
  have hz : 0 < z := h ▸ mul_pos hP (exp_pos _)
  have := tendsto_log_kacPartitionSum_div (a := a) (α := 0) (β := 0) ha le_rfl le_rfl hz
  rw [sSup_kacFunctional_zero ha hP h] at this
  simpa only [kacPartitionSum_zero_attraction] using this

end PhysicsMath.StatisticalMechanics.Fluids
