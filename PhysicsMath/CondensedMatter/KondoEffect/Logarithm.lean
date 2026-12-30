module

public import PhysicsMath.CondensedMatter.KondoEffect.Scattering
public import PhysicsMath.Mathematics.MidpointSum
public import PhysicsMath.Mathematics.TanhIntegral

/-!
# Kondo's logarithm

A band of `K` filled levels `-(j + ½) δ` and `K` empty levels `(j + ½) δ`, `j < K`, with two
further empty levels at the Fermi energy `0`, which the scattered electron leaves and enters. On
`N` sites with `ρ` levels per unit energy and site, `δ = 1 / (ρ N)`, the half width is `D = K δ`,
and the exchange between two levels is `J / N = J ρ δ`.

* The second-order amplitude of the spin flip is the first-order one times
  `(J/N) ∑_{j<K} 1 / ((j + ½) δ)`, which is `ρ J (log (D/δ) + γ + 2 log 2 + o(1))`: **it grows
  without bound**.
* For a potential it vanishes.
* At the temperature `T` the levels of the band are occupied with the Fermi probabilities. For
  `N → ∞` the relative correction tends to `ρ J ∫₀^{D/2T} tanh x / x dx`, and for `T → 0` this is
  `ρ J log (2 e^γ D / (π T)) + o(1)` (`k_B = 1`): **for `J > 0` the scattering grows at low
  temperatures**, for `J < 0` it decreases.

## Physical assumptions
Those of `KondoEffect/Scattering.lean`; the Fermi distribution of the levels at the temperature
`T` is an input.

## Main definitions
- `bandLevel δ K`, `bandSea K`, `fermiOccupation T`

## Main results
- `kondo_band_second_order`, `tendsto_bandCorrection_sub_log`, `potential_band_eq_zero`
- `kondo_band_thermal`, `tendsto_thermalCorrection`, `tendsto_tanhIntegral_band_sub_log`

## References
- J. Kondo, *Resistance Minimum in Dilute Magnetic Alloys*, Prog. Theor. Phys. 32, 37 (1964)
-/

@[expose] public section

open Matrix Finset Filter Real
open scoped Topology

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {K : ℕ} {δ D J ρ T : ℝ}

/-- The levels of the band, and two levels at the energy `0`. -/
noncomputable def bandLevel (δ : ℝ) (K : ℕ) : Fin (K + K + 1 + 1) → ℝ :=
  Fin.snoc (Fin.snoc (Fin.append (fun j : Fin K => -((j + 1 / 2) * δ))
    (fun j : Fin K => (j + 1 / 2) * δ)) 0) 0

/-- The filled levels, the lower half of the band. -/
def bandSea (K : ℕ) : Finset (Fin (K + K + 1 + 1)) := univ.filter fun r => r.val < K

/-- The level of the incoming electron. -/
def bandIn (K : ℕ) : Fin (K + K + 1 + 1) := (Fin.last (K + K)).castSucc

/-- The level of the outgoing electron. -/
def bandOut (K : ℕ) : Fin (K + K + 1 + 1) := Fin.last (K + K + 1)

private theorem bandLevel_in : bandLevel δ K (bandIn K) = 0 := by
  rw [bandLevel, bandIn, Fin.snoc_castSucc, Fin.snoc_last]

private theorem bandLevel_out : bandLevel δ K (bandOut K) = 0 := by
  rw [bandLevel, bandOut, Fin.snoc_last]

private theorem bandIn_notMem : bandIn K ∉ bandSea K := by
  simp [bandIn, bandSea]

private theorem bandOut_notMem : bandOut K ∉ bandSea K := by
  simp only [bandOut, bandSea, mem_filter, mem_univ, true_and, Fin.val_last, not_lt]
  omega

private theorem bandIn_ne_bandOut : bandIn K ≠ bandOut K :=
  (Fin.castSucc_lt_last _).ne

/-- A sum over the levels, of a function of the energy and of the sign `±1` for filled and empty
levels that vanishes at the energy `0`. -/
private theorem sum_bandLevel (g : ℝ → ℝ → ℝ) (h0 : ∀ s, g 0 s = 0) :
    ∑ r, g (bandLevel δ K r) (if r ∈ bandSea K then 1 else -1)
      = ∑ j : Fin K, (g (-((j + 1 / 2) * δ)) 1 + g ((j + 1 / 2) * δ) (-1)) := by
  have hl : ∀ j : Fin K, (Fin.castAdd K j).castSucc.castSucc ∈ bandSea K := fun j => by
    simp [bandSea]
  have hr : ∀ j : Fin K, (Fin.natAdd K j).castSucc.castSucc ∉ bandSea K := fun j => by
    simp [bandSea]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_add, sum_add_distrib]
  simp only [bandLevel, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, h0,
    add_zero, ite_eq_left (hl _), ite_eq_right (hr _)]

private theorem level_pos (hδ : 0 < δ) (j : ℕ) : 0 < ((j : ℝ) + 1 / 2) * δ := by positivity

/-! ### Zero temperature -/

/-- The second-order amplitude of the spin flip in units of the first-order one. -/
noncomputable def bandCorrection (J δ : ℝ) (K : ℕ) : ℝ := J * ∑ j ∈ range K, 1 / ((j + 1 / 2) * δ)

/-- **The second-order amplitude in the band** is `bandCorrection` times the first-order one,
`J / 2`. -/
theorem kondo_band_second_order (hδ : 0 < δ) :
    star (scatteringState (bandSea K) (bandOut K, 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
        (reducedResolvent (bandLevel δ K) (levelEnergy (bandLevel δ K) (pairedSet (bandSea K))) *ᵥ
          (scatteringOp (kondoVertex J) *ᵥ scatteringState (bandSea K) (bandIn K, 1) 0)))
      = ((J / 2 * bandCorrection J δ K : ℝ) : ℂ) := by
  have h := kondo_second_order (ε := bandLevel δ K) (J := J) (bandIn_notMem (K := K))
    bandOut_notMem (bandLevel_out.trans bandLevel_in.symm)
  rw [bandLevel_in, add_zero] at h
  rw [h]
  congr 1
  rw [sum_bandLevel (fun x s => if x = 0 then 0 else s / (0 - x))
    (fun _ => ite_eq_left rfl), bandCorrection,
    ← Fin.sum_univ_eq_sum_range fun j => 1 / (((j : ℝ) + 1 / 2) * δ), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hx := (level_pos hδ j.val).ne'
  rw [ite_eq_right (neg_ne_zero.2 hx), ite_eq_right hx, zero_sub, neg_neg, zero_sub,
    neg_div_neg_eq]
  ring

/-- **For a potential the second order vanishes** in the symmetric band. -/
theorem potential_band_eq_zero (hδ : 0 < δ) (U : ℝ) :
    star (scatteringState (bandSea K) (bandOut K, 1) 0) ⬝ᵥ (scatteringOp (potentialVertex U) *ᵥ
        (reducedResolvent (bandLevel δ K) (levelEnergy (bandLevel δ K) (pairedSet (bandSea K))) *ᵥ
          (scatteringOp (potentialVertex U) *ᵥ scatteringState (bandSea K) (bandIn K, 1) 0)))
      = 0 := by
  have h := potential_second_order (ε := bandLevel δ K) (U := U) (bandIn_notMem (K := K))
    bandOut_notMem bandIn_ne_bandOut (bandLevel_out.trans bandLevel_in.symm) 0
  rw [bandLevel_in, add_zero] at h
  rw [h, sum_bandLevel (fun x _ => if x = 0 then 0 else (0 - x)⁻¹) (fun _ => ite_eq_left rfl),
    sum_eq_zero, mul_zero, Complex.ofReal_zero]
  intro j _
  have hx := (level_pos hδ j.val).ne'
  rw [ite_eq_right (neg_ne_zero.2 hx), ite_eq_right hx, zero_sub, zero_sub, neg_neg, inv_neg,
    add_neg_cancel]

private theorem sum_inv_add_half_eq (N : ℕ) :
    ∑ n ∈ range N, 1 / ((n : ℝ) + 1 / 2) = 2 * harmonic (2 * N) - harmonic N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [sum_range_succ, ih, h, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    field_simp
    ring

private theorem tendsto_sum_inv_add_half_sub_log :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, 1 / ((n : ℝ) + 1 / 2) - log N) atTop
      (𝓝 (eulerMascheroniConstant + 2 * log 2)) := by
  have h1 := tendsto_harmonic_sub_log
  have h2 := h1.comp (tendsto_id.const_mul_atTop' two_pos)
  have h := ((h2.const_mul 2).sub h1).add_const (2 * log 2)
  have e : 2 * eulerMascheroniConstant - eulerMascheroniConstant + 2 * log 2
      = eulerMascheroniConstant + 2 * log 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  simp only [Function.comp_apply, id]
  rw [sum_inv_add_half_eq, Nat.cast_mul, Nat.cast_ofNat, log_mul two_ne_zero hN']
  ring

/-- **Kondo's logarithm**: with `δ = D / K` and the exchange `J ρ δ` between two levels, the
relative correction is `ρ J (log (D/δ) + γ + 2 log 2 + o(1))`, where `D / δ = K`. -/
theorem tendsto_bandCorrection_sub_log (hD : D ≠ 0) :
    Tendsto (fun K : ℕ => bandCorrection (J * ρ * (D / K)) (D / K) K - ρ * J * log K) atTop
      (𝓝 (ρ * J * (eulerMascheroniConstant + 2 * log 2))) := by
  refine (tendsto_sum_inv_add_half_sub_log.const_mul (ρ * J)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hδ : D / (K : ℝ) ≠ 0 := div_ne_zero hD (Nat.cast_pos.2 hK).ne'
  have h : ∑ j ∈ range K, 1 / (((j : ℝ) + 1 / 2) * (D / K))
      = (∑ j ∈ range K, 1 / ((j : ℝ) + 1 / 2)) * (D / K)⁻¹ := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by simp only [one_div, mul_inv]
  have h' : J * ρ * (D / K) * (D / (K : ℝ))⁻¹ = ρ * J := by
    rw [mul_inv_cancel_right₀ hδ, mul_comm]
  rw [bandCorrection, h, mul_sub]
  linear_combination -(∑ j ∈ range K, 1 / ((j : ℝ) + 1 / 2)) * h'

/-! ### Nonzero temperature -/

/-- The Fermi probability `1 / (1 + e^{x/T})` that a level of the energy `x` is occupied. -/
noncomputable def fermiOccupation (T x : ℝ) : ℝ := (1 + exp (x / T))⁻¹

private theorem two_mul_fermiOccupation_sub_one (T x : ℝ) :
    2 * fermiOccupation T x - 1 = -Real.tanh (x / (2 * T)) := by
  have h : exp (x / T) = exp (x / (2 * T)) * exp (x / (2 * T)) := by
    rw [← exp_add]
    congr 1
    ring
  have ha := exp_pos (x / (2 * T))
  have h1 : (1 : ℝ) + exp (x / (2 * T)) * exp (x / (2 * T)) ≠ 0 := by positivity
  rw [fermiOccupation, h, Real.tanh_eq, exp_neg]
  field_simp
  ring

/-- The thermal average of the second-order amplitude in units of the first-order one. -/
noncomputable def thermalCorrection (J δ T : ℝ) (K : ℕ) : ℝ :=
  J * ∑ j ∈ range K, Real.tanh ((j + 1 / 2) * δ / (2 * T)) / ((j + 1 / 2) * δ)

/-- **The second-order amplitude at the temperature `T`**: the average over the fillings of the
band, the two levels at the Fermi energy being empty. -/
theorem kondo_band_thermal (hδ : 0 < δ) (T : ℝ) :
    let f : Fin (K + K + 1 + 1) → ℝ := fun r =>
      if bandLevel δ K r = 0 then 0 else fermiOccupation T (bandLevel δ K r)
    ∑ F : Finset (Fin (K + K + 1 + 1)), (((∏ r ∈ F, f r) * ∏ r ∈ Fᶜ, (1 - f r) : ℝ) : ℂ)
        * star (scatteringState F (bandOut K, 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
          (reducedResolvent (bandLevel δ K) (levelEnergy (bandLevel δ K) (pairedSet F)) *ᵥ
            (scatteringOp (kondoVertex J) *ᵥ scatteringState F (bandIn K, 1) 0)))
      = ((J / 2 * thermalCorrection J δ T K : ℝ) : ℂ) := by
  intro f
  have h := kondo_second_order_average (ε := bandLevel δ K) (J := J) (f := f) (k := bandIn K)
    (k' := bandOut K) (ite_eq_left bandLevel_in) (ite_eq_left bandLevel_out)
    (bandLevel_out.trans bandLevel_in.symm)
  simp only [bandLevel_in, add_zero] at h
  rw [h]
  congr 1
  have hf : ∀ r, (if bandLevel δ K r = 0 then 0 else (2 * f r - 1) / (0 - bandLevel δ K r))
      = if bandLevel δ K r = 0 then 0
          else Real.tanh (bandLevel δ K r / (2 * T)) / bandLevel δ K r := fun r => by
    split_ifs with h0
    · rfl
    rw [show f r = fermiOccupation T (bandLevel δ K r) from ite_eq_right h0,
      two_mul_fermiOccupation_sub_one, zero_sub, neg_div_neg_eq]
  rw [sum_congr rfl fun r _ => hf r,
    sum_bandLevel (fun x _ => if x = 0 then 0 else Real.tanh (x / (2 * T)) / x)
      (fun _ => ite_eq_left rfl), thermalCorrection,
    ← Fin.sum_univ_eq_sum_range
      fun j => Real.tanh (((j : ℝ) + 1 / 2) * δ / (2 * T)) / (((j : ℝ) + 1 / 2) * δ),
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hx := (level_pos hδ j.val).ne'
  rw [ite_eq_right (neg_ne_zero.2 hx), ite_eq_right hx, neg_div, Real.tanh_neg, neg_div_neg_eq]
  ring

/-- **The limit of many sites** at a fixed temperature. -/
theorem tendsto_thermalCorrection (hD : 0 < D) (hT : 0 < T) :
    Tendsto (fun K : ℕ => thermalCorrection (J * ρ * (D / K)) (D / K) T K) atTop
      (𝓝 (ρ * J * tanhIntegral (D / (2 * T)))) := by
  set g : ℝ → ℝ := fun t => tanhc (D / (2 * T) * t) / (2 * T) with hg
  have hgc : Continuous g := by
    have := continuous_tanhc
    fun_prop
  have hDT : D / (2 * T) ≠ 0 := (div_pos hD (by positivity)).ne'
  have hint : ∫ t in (0 : ℝ)..1, g t = tanhIntegral (D / (2 * T)) / D := by
    rw [hg, intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left _ hDT,
      mul_zero, mul_one, smul_eq_mul, tanhIntegral]
    field_simp
  have h := (tendsto_midpointSum hgc).const_mul (ρ * J * D)
  rw [hint] at h
  have e : ρ * J * D * (tanhIntegral (D / (2 * T)) / D) = ρ * J * tanhIntegral (D / (2 * T)) := by
    rw [mul_assoc, mul_div_cancel₀ _ hD.ne']
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [thermalCorrection,
    ← Fin.sum_univ_eq_sum_range
      fun j => Real.tanh (((j : ℝ) + 1 / 2) * (D / K) / (2 * T)) / (((j : ℝ) + 1 / 2) * (D / K)),
    sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hx := (level_pos (div_pos hD hK') j.val).ne'
  have harg : D / (2 * T) * ((2 * (j : ℝ) + 1) / (2 * K))
      = ((j : ℝ) + 1 / 2) * (D / K) / (2 * T) := by
    field_simp
  have hy : ((j : ℝ) + 1 / 2) * (D / K) / (2 * T) ≠ 0 := div_ne_zero hx (by positivity)
  rw [hg]
  dsimp only
  rw [harg, tanhc_of_ne_zero hy]
  have hj : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp

/-- **At low temperatures the relative correction is `ρ J log (2 e^γ D / (π T))`**, up to a term
that vanishes. -/
theorem tendsto_tanhIntegral_band_sub_log (hD : 0 < D) :
    Tendsto (fun T => ρ * J * tanhIntegral (D / (2 * T))
        - ρ * J * log (2 * exp eulerMascheroniConstant * D / (π * T))) (𝓝[>] 0) (𝓝 0) := by
  have hX : Tendsto (fun T : ℝ => D / (2 * T)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hD)).congr fun T => ?_
    ring
  have h := ((tendsto_tanhIntegral_sub_log.comp hX).sub_const
    (log (4 * exp eulerMascheroniConstant / π))).const_mul (ρ * J)
  rw [sub_self, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  have e : 2 * exp eulerMascheroniConstant * D / (π * T)
      = D / (2 * T) * (4 * exp eulerMascheroniConstant / π) := by
    field_simp
    ring
  rw [Function.comp_apply, e, log_mul (div_pos hD (by positivity)).ne' (by positivity)]
  ring

end PhysicsMath.CondensedMatter.KondoEffect
