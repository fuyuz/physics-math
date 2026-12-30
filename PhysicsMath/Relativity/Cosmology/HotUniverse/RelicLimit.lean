module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Relativity.Cosmology.HotUniverse.Relics

/-!
# The amount of relic particles for weak interaction

The number `Y_∞` of particles that is left over, see `Relics.lean`, satisfies `λ Y_∞/log λ → 1`
for `λ → ∞`: freeze-out happens at `x_f` near `log λ`.

## Physical assumptions
- None beyond the equation of the number of particles.

## Main results
- `tendsto_relic_abundance`

## References
- B. W. Lee, S. Weinberg, *Cosmological Lower Bound on Heavy-Neutrino Masses*, Phys. Rev. Lett. 39,
  165 (1977)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {A x₀ : ℝ}

/-- `λ Y_eq` at `x = κ log λ`. -/
private theorem mul_equilibriumAbundance_mul_log {κ lam : ℝ} (A : ℝ) (hκ : 0 < κ)
    (hlam : 1 < lam) : lam * equilibriumAbundance A (κ * log lam)
      = A * κ ^ (3 / 2 : ℝ) * (log lam ^ (3 / 2 : ℝ) * lam ^ (1 - κ)) := by
  have hl : 0 < log lam := log_pos hlam
  have h0 : 0 < lam := one_pos.trans hlam
  have e : exp (-(κ * log lam)) = lam ^ (-κ) := by
    rw [rpow_def_of_pos h0]
    congr 1
    ring
  rw [equilibriumAbundance, mul_rpow hκ.le hl.le, e, sub_eq_add_neg, rpow_add h0, rpow_one]
  ring

/-- The upper bound `Y_∞ ≤ x₁/λ + Y_eq(x₁)` at `x₁ = (1 + δ) log λ` for large `λ`. -/
private theorem eventually_abundance_lt {Lf : ℝ → ℝ} {δ ε : ℝ} (hδ0 : 0 < δ) (hδε : δ < ε)
    (hb : ∀ lam, 0 < lam → ∀ x₁, x₀ ≤ x₁ → Lf lam ≤ x₁ / lam + equilibriumAbundance A x₁) :
    ∀ᶠ lam in atTop, lam * Lf lam / log lam < 1 + ε := by
  have hlarge : ∀ κ : ℝ, 0 < κ → ∀ᶠ lam in atTop, x₀ ≤ κ * log lam := fun κ hκ =>
    (tendsto_log_atTop.const_mul_atTop hκ).eventually_ge_atTop x₀
  have hratio : ∀ r s : ℝ, 0 < s → Tendsto (fun lam => log lam ^ r / lam ^ s) atTop (𝓝 0) :=
    fun r s hs => (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
  have hκ : 0 < 1 + δ := by linarith
  have hT : Tendsto (fun lam => (1 + δ) + A * (1 + δ) ^ (3 / 2 : ℝ)
      * (log lam ^ (1 / 2 : ℝ) / lam ^ δ)) atTop (𝓝 ((1 + δ) + A * (1 + δ) ^ (3 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hratio _ _ hδ0))
  rw [mul_zero, add_zero] at hT
  filter_upwards [hT.eventually_lt_const (show 1 + δ < 1 + ε by linarith), hlarge _ hκ,
    eventually_gt_atTop 1] with lam h1 h2 h3
  have hlam : 0 < lam := one_pos.trans h3
  have hl : 0 < log lam := log_pos h3
  refine lt_of_le_of_lt ?_ h1
  rw [div_le_iff₀ hl]
  have h4 := mul_le_mul_of_nonneg_left (hb lam hlam _ h2) hlam.le
  rw [mul_add, mul_div_cancel₀ _ hlam.ne', mul_equilibriumAbundance_mul_log A hκ h3] at h4
  refine h4.trans (le_of_eq ?_)
  have e : log lam ^ (3 / 2 : ℝ) = log lam ^ (1 / 2 : ℝ) * log lam := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hl, rpow_one]
  rw [e, show 1 - (1 + δ) = -δ by ring, rpow_neg hlam.le]
  ring
/-- The lower bound at `x₁ = (1 - δ) log λ` for large `λ`. -/
private theorem eventually_lt_abundance {Lf : ℝ → ℝ} {δ ε : ℝ} (hA : 0 < A) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hδε : δ < ε)
    (hb : ∀ lam, 0 < lam → ∀ x₁, x₀ ≤ x₁ →
      (1 / equilibriumAbundance A x₁ + lam / x₁)⁻¹ ≤ Lf lam) :
    ∀ᶠ lam in atTop, 1 - ε < lam * Lf lam / log lam := by
  have hlarge : ∀ κ : ℝ, 0 < κ → ∀ᶠ lam in atTop, x₀ ≤ κ * log lam := fun κ hκ =>
    (tendsto_log_atTop.const_mul_atTop hκ).eventually_ge_atTop x₀
  have hratio : ∀ r s : ℝ, 0 < s → Tendsto (fun lam => log lam ^ r / lam ^ s) atTop (𝓝 0) :=
    fun r s hs => (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
  have hκ : 0 < 1 - δ := by linarith
  have hT : Tendsto (fun lam => ((A * (1 - δ) ^ (3 / 2 : ℝ))⁻¹
      * (log lam ^ (-(1 / 2) : ℝ) / lam ^ δ) + (1 - δ)⁻¹)⁻¹) atTop
      (𝓝 (((A * (1 - δ) ^ (3 / 2 : ℝ))⁻¹ * 0 + (1 - δ)⁻¹)⁻¹)) := by
    refine ((tendsto_const_nhds.mul (hratio _ _ hδ0)).add tendsto_const_nhds).inv₀ ?_
    rw [mul_zero, zero_add]
    exact inv_ne_zero hκ.ne'
  rw [mul_zero, zero_add, inv_inv] at hT
  filter_upwards [hT.eventually_const_lt (show 1 - ε < 1 - δ by linarith), hlarge _ hκ,
    eventually_gt_atTop 1] with lam h1 h2 h3
  have hlam : 0 < lam := one_pos.trans h3
  have hl : 0 < log lam := log_pos h3
  refine h1.trans_le ?_
  have h4 := hb lam hlam _ h2
  set c := equilibriumAbundance A ((1 - δ) * log lam) with hc
  have hc0 : 0 < c := equilibriumAbundance_pos hA (mul_pos hκ hl)
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hlam hl).le
  rw [div_mul_eq_mul_div lam (log lam) (Lf lam)] at h5
  refine le_trans (le_of_eq ?_) h5
  have e : log lam ^ (3 / 2 : ℝ) = log lam / log lam ^ (-(1 / 2) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 - -(1 / 2) by norm_num, rpow_sub hl, rpow_one]
  have h6 := mul_equilibriumAbundance_mul_log A hκ h3
  rw [← hc, e, show 1 - (1 - δ) = δ by ring] at h6
  have hr : 0 < log lam ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hl _
  have hs : 0 < lam ^ δ := rpow_pos_of_pos hlam _
  have hk : 0 < (1 - δ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hκ _
  have h7 : (A * (1 - δ) ^ (3 / 2 : ℝ))⁻¹ * (log lam ^ (-(1 / 2) : ℝ) / lam ^ δ)
      = log lam / (lam * c) := by
    rw [h6]
    field_simp
  rw [h7]
  have := hl.ne'
  have := hc0.ne'
  have := hlam.ne'
  have := hκ.ne'
  have h8 : 0 < log lam / (lam * c) + (1 - δ)⁻¹ := by positivity
  have h9 : 0 < 1 / c + lam / ((1 - δ) * log lam) := by positivity
  field_simp

/-- **The weaker the interaction, the more is left** (Lee and Weinberg): `λ Y_∞/log λ → 1` as
`λ → ∞`, for solutions that start at `x₀` at or above equilibrium. -/
theorem tendsto_relic_abundance {Yf : ℝ → ℝ → ℝ} {Lf : ℝ → ℝ} (hA : 0 < A) (hx₀ : 3 / 2 ≤ x₀)
    (h : ∀ lam, 0 < lam → IsRelicSolution lam A x₀ (Yf lam))
    (h0 : ∀ lam, 0 < lam → equilibriumAbundance A x₀ ≤ Yf lam x₀)
    (hL : ∀ lam, 0 < lam → Tendsto (Yf lam) atTop (𝓝 (Lf lam))) :
    Tendsto (fun lam => lam * Lf lam / log lam) atTop (𝓝 1) := by
  have hbounds : ∀ lam, 0 < lam → ∀ x₁, x₀ ≤ x₁ →
      (1 / equilibriumAbundance A x₁ + lam / x₁)⁻¹ ≤ Lf lam ∧
        Lf lam ≤ x₁ / lam + equilibriumAbundance A x₁ := fun lam hlam => by
    obtain ⟨L', hL', -, hb⟩ := (h lam hlam).exists_tendsto hlam hA hx₀ (h0 lam hlam)
    obtain rfl := tendsto_nhds_unique (hL lam hlam) hL'
    exact hb
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hup := eventually_abundance_lt (A := A) (x₀ := x₀) (Lf := Lf) hδ0 hδε
    fun lam hlam x₁ hx₁ => (hbounds lam hlam x₁ hx₁).2
  have hdown := eventually_lt_abundance (x₀ := x₀) (Lf := Lf) hA hδ0 hδ1 hδε
    fun lam hlam x₁ hx₁ => (hbounds lam hlam x₁ hx₁).1
  filter_upwards [hup, hdown] with lam h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end PhysicsMath.Relativity.Cosmology
