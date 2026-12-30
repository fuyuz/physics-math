module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Coagulation: Smoluchowski's equations

Clusters of `k = 1, 2, …` units merge in pairs:
`ṅ_k = ½ ∑_{i+j=k} K_ij n_i n_j − n_k ∑_j K_kj n_j`.

## Physical assumptions
The rate equations with a given kernel `K` are an input: they describe a well mixed, dilute system
with binary mergers (a mean-field approximation). The solutions below are exact solutions of these
equations.

## Main definitions
- `IsSmoluchowskiSolution`, `constantKernelDensity`

## Main results
- `isSmoluchowskiSolution_constantKernel`: for `K = 2`, `n_k = t^{k−1}/(1+t)^{k+1}`, with only
  monomers at `t = 0`
- `hasSum_constantKernel_number`, `hasSum_constantKernel_mass`,
  `hasSum_constantKernel_secondMoment`: number `1/(1+t)`, mass `1`, `∑ k² n_k = 1 + 2t`
- `tendsto_constantKernelDensity`: scaling, `t² n_k → e^{−x}` for `k/t → x`

## Not covered
Existence and uniqueness of solutions for general kernels.

## References
- M. von Smoluchowski, *Drei Vorträge über Diffusion, Brownsche Bewegung und Koagulation von
  Kolloidteilchen*, Phys. Z. 17, 557 (1916)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The rate of change of the density of the clusters of size `k`: gain by mergers of two smaller
ones and loss by mergers with any other one. -/
noncomputable def coagulationRate (K : ℕ → ℕ → ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ p ∈ antidiagonal k, K p.1 p.2 * n p.1 * n p.2) / 2 - n k * ∑' j, K k j * n j

/-- `n k t` is the density of clusters of size `k` at time `t`; there are no clusters of size `0`,
the loss term converges, and Smoluchowski's equations hold on the set `s` of times. -/
structure IsSmoluchowskiSolution (K : ℕ → ℕ → ℝ) (n : ℕ → ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- There are no clusters of size `0`. -/
  zero : ∀ t, n 0 t = 0
  /-- The rate at which a cluster of size `k` merges is finite. -/
  summable : ∀ k, ∀ t ∈ s, Summable fun j => K k j * n j t
  /-- The equations of coagulation. -/
  hasDerivAt : ∀ k, 1 ≤ k → ∀ t ∈ s,
    HasDerivWithinAt (n k) (coagulationRate K (fun j => n j t) k) s t

/-- The solution `t^{k−1}/(1+t)^{k+1}` for a constant kernel. -/
noncomputable def constantKernelDensity (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 0 else t ^ (k - 1) / (1 + t) ^ (k + 1)

theorem constantKernelDensity_succ (k : ℕ) (t : ℝ) :
    constantKernelDensity (k + 1) t = t ^ k / (1 + t) ^ (k + 2) := by
  rw [constantKernelDensity, ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel]

/-- Only monomers at the start. -/
theorem constantKernelDensity_zero_time (k : ℕ) :
    constantKernelDensity k 0 = if k = 1 then 1 else 0 := by
  match k with
  | 0 => simp [constantKernelDensity]
  | 1 => simp [constantKernelDensity]
  | k + 2 => simp [constantKernelDensity]

private theorem ratio_lt_one {t : ℝ} (ht : 0 ≤ t) : ‖t / (1 + t)‖ < 1 := by
  rw [norm_of_nonneg (div_nonneg ht (by linarith)), div_lt_one (by linarith)]
  linarith

private theorem density_eq_geometric (t : ℝ) (k : ℕ) :
    constantKernelDensity (k + 1) t = (t / (1 + t)) ^ k / (1 + t) ^ 2 := by
  rw [constantKernelDensity_succ, div_pow, div_div, ← pow_add]

/-- The number of clusters is `1/(1+t)`. -/
theorem hasSum_constantKernel_number {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => constantKernelDensity k t) (1 / (1 + t)) := by
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_geometric_of_norm_lt_one (ratio_lt_one ht)).div_const ((1 + t) ^ 2)
  have e : (1 - t / (1 + t))⁻¹ / (1 + t) ^ 2
      = 1 / (1 + t) - ∑ i ∈ range 1, constantKernelDensity i t := by
    rw [sum_range_one, constantKernelDensity, ite_eq_left rfl, sub_zero, one_sub_div h1,
      add_sub_cancel_right, one_div, inv_inv]
    field_simp
  rw [e] at h
  exact h.congr_fun fun k => density_eq_geometric t k

/-- The mass is `1` at all times. -/
theorem hasSum_constantKernel_mass {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => k * constantKernelDensity k t) 1 := by
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  have hr := ratio_lt_one ht
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_norm_lt_one hr)).div_const ((1 + t) ^ 2)
  rw [← hasSum_nat_add_iff' 1]
  have e : (t / (1 + t) / (1 - t / (1 + t)) ^ 2 + (1 - t / (1 + t))⁻¹) / (1 + t) ^ 2
      = 1 - ∑ i ∈ range 1, (i : ℝ) * constantKernelDensity i t := by
    rw [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, one_sub_div h1, add_sub_cancel_right,
      one_div, inv_inv]
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun k => ?_
  rw [density_eq_geometric t]
  push_cast
  ring

/-- The second moment `∑ k² n_k` grows linearly, `1 + 2t`. -/
theorem hasSum_constantKernel_secondMoment {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * constantKernelDensity k t) (1 + 2 * t) := by
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  have hr := ratio_lt_one ht
  set r := t / (1 + t) with hrdef
  have hr1 : (1 : ℝ) - r = (1 + t)⁻¹ := by
    rw [hrdef, one_sub_div h1, add_sub_cancel_right, one_div]
  -- `∑ (k+1)² r^k` from the binomial series
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have h3 : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k)
      (2 * (1 / (1 - r) ^ (2 + 1)) - (r / (1 - r) ^ 2 + (1 - r)⁻¹)) := by
    refine ((h2.mul_left 2).sub ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
      (hasSum_geometric_of_norm_lt_one hr))).congr_fun fun k => ?_
    rw [Nat.cast_choose_two]
    push_cast
    ring
  rw [← hasSum_nat_add_iff' 1]
  have h := h3.div_const ((1 + t) ^ 2)
  have e : (2 * (1 / (1 - r) ^ (2 + 1)) - (r / (1 - r) ^ 2 + (1 - r)⁻¹)) / (1 + t) ^ 2
      = 1 + 2 * t - ∑ i ∈ range 1, (i : ℝ) ^ 2 * constantKernelDensity i t := by
    rw [sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, sub_zero, hr1, hrdef]
    simp only [inv_pow, inv_inv, div_inv_eq_mul]
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun k => ?_
  rw [density_eq_geometric t]
  push_cast
  ring

/-- **Smoluchowski's solution** for the constant kernel `K = 2`. -/
theorem isSmoluchowskiSolution_constantKernel :
    IsSmoluchowskiSolution (fun _ _ => 2) constantKernelDensity (Ici 0) := by
  refine ⟨fun t => ite_eq_left rfl, fun _ t ht => ?_, fun k hk t (ht : 0 ≤ t) => ?_⟩
  · exact (hasSum_constantKernel_number ht).summable.mul_left 2
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  have hgain : ∑ p ∈ antidiagonal k,
      2 * constantKernelDensity p.1 t * constantKernelDensity p.2 t
        = 2 * ((k - 1 : ℕ) * (t ^ (k - 2) / (1 + t) ^ (k + 2))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => 2 * constantKernelDensity i t * constantKernelDensity j t), sum_range_succ,
      sum_range_succ']
    have h0 : constantKernelDensity 0 t = 0 := ite_eq_left rfl
    simp only [Nat.sub_self, h0, mul_zero, zero_mul, add_zero]
    have hterm : ∀ i ∈ range m,
        2 * constantKernelDensity (i + 1) t * constantKernelDensity (m + 1 - (i + 1)) t
          = 2 * (t ^ (m + 1 - 2) / (1 + t) ^ (m + 1 + 2)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
      have e1 : i + j + 1 + 1 - (i + 1) = j + 1 := by omega
      have e2 : i + j + 1 + 1 - 2 = i + j := by omega
      have e3 : i + j + 1 + 1 + 2 = (i + 2) + (j + 2) := by omega
      rw [e1, e2, e3, constantKernelDensity_succ, constantKernelDensity_succ, pow_add t,
        pow_add (1 + t) (i + 2), mul_assoc, div_mul_div_comm]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have hloss : ∑' j, 2 * constantKernelDensity j t = 2 * (1 / (1 + t)) := by
    rw [tsum_mul_left, (hasSum_constantKernel_number ht).tsum_eq]
  rw [coagulationRate, hgain, hloss]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : (fun s => constantKernelDensity (m + 1) s) = fun s => s ^ m / (1 + s) ^ (m + 2) :=
    funext fun s => constantKernelDensity_succ m s
  change HasDerivWithinAt (fun s => constantKernelDensity (m + 1) s) _ _ _
  rw [e, constantKernelDensity_succ]
  refine (((hasDerivAt_pow m t).div (((hasDerivAt_id t).const_add 1).pow (m + 2))
    (pow_ne_zero _ h1)).congr_deriv ?_).hasDerivWithinAt
  simp only [id_eq, Pi.pow_apply]
  match m with
  | 0 =>
    norm_num
    field_simp
  | m + 1 =>
    have e1 : m + 1 + 1 - 1 = m + 1 := rfl
    have e2 : m + 1 + 1 - 2 = m := by omega
    have e3 : m + 1 + 2 - 1 = m + 2 := by omega
    rw [e1, e2, e3, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **Scaling**: for large times, clusters of size `k ≈ x t` have the density `e^{−x}/t²`. -/
theorem tendsto_constantKernelDensity {x : ℝ} (hx : 0 < x) {k : ℝ → ℕ}
    (hk : Tendsto (fun t => (k t : ℝ) / t) atTop (𝓝 x)) :
    Tendsto (fun t => t ^ 2 * constantKernelDensity (k t) t) atTop (𝓝 (exp (-x))) := by
  have hlog : Tendsto (fun t : ℝ => t * log (1 + 1 / t)) atTop (𝓝 1) :=
    Real.tendsto_mul_log_one_add_div_atTop 1
  have h1 : Tendsto (fun t : ℝ => ((k t : ℝ) + 1) / t) atTop (𝓝 (x + 0)) := by
    refine (hk.add (tendsto_inv_atTop_zero (𝕜 := ℝ))).congr fun t => ?_
    rw [add_div, one_div]
  rw [add_zero] at h1
  have h2 := ((h1.mul hlog).neg).rexp
  rw [mul_one] at h2
  refine h2.congr' ?_
  have hk1 : ∀ᶠ t in atTop, k t ≠ 0 := by
    filter_upwards [hk.eventually_const_lt hx] with t ht h0
    rw [h0, Nat.cast_zero, zero_div] at ht
    exact ht.false
  filter_upwards [hk1, eventually_gt_atTop 0] with t hkt ht
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkt
  have h1t : (0 : ℝ) < 1 + 1 / t := by positivity
  have e1 : -(((k t : ℝ) + 1) / t * (t * log (1 + 1 / t)))
      = -((m + 2 : ℕ) * log (1 + 1 / t)) := by
    rw [hm]
    push_cast
    field_simp
    ring
  have e2 : 1 + 1 / t = (1 + t) / t := by
    field_simp
    ring
  rw [e1, exp_neg, exp_natCast_mul, exp_log h1t, hm, Nat.succ_eq_add_one,
    constantKernelDensity_succ, e2, div_pow, inv_div, pow_add]
  ring

end PhysicsMath.StatisticalMechanics.Nucleation
