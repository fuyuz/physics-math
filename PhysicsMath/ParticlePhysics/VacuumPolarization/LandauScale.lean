module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.VacuumPolarization.BetaFunction

/-!
# Landau's scale

For every coupling `α > 0` there is exactly one momentum `Q_L` with `Π̂(-Q_L²) = 1`, where the
running charge of the chain of loops diverges. For `α → 0`, `Q_L / m ≈ e^{3π/(2α) + 5/6}`; for
`α = 1/137.036` it exceeds `10^280 m`.

This is a statement about the sum of the chain of one-loop bubbles. Near `Q_L` the coupling is
large and the approximation is not valid; nothing is claimed about quantum electrodynamics there.

## Physical assumptions
Those of `RunningCharge.lean`; no postulate is added.

## Main results
- `existsUnique_landauScale`
- `tendsto_runningCharge_landauScale`
- `log_landauScale_mem`, `tendsto_landauScale`
- `pow_mul_lt_landauScale`

## References
- M. Gell-Mann, F. E. Low, *Quantum Electrodynamics at Small Distances*, Phys. Rev. 95, 1300
  (1954)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Filter Set
open scoped Real Topology

variable {α m Q : ℝ}

/-- At the momentum `m e^{3π/(2α) + 5/6}` the denominator has already changed sign. -/
private theorem inv_le_vacuumShift_exp (hα : 0 < α) (hm : m ≠ 0) :
    α⁻¹ ≤ vacuumShift m (|m| * Real.exp (3 * π / (2 * α) + 5 / 6)) := by
  set Q := |m| * Real.exp (3 * π / (2 * α) + 5 / 6) with hQ
  have hQ0 : Q ≠ 0 := mul_ne_zero (abs_ne_zero.2 hm) (Real.exp_pos _).ne'
  have h := (vacuumShift_sub_log_mem hm hQ0).1
  have e : Real.log (Q ^ 2 / m ^ 2) = 2 * (3 * π / (2 * α) + 5 / 6) := by
    have e1 : Q ^ 2 / m ^ 2 = Real.exp (3 * π / (2 * α) + 5 / 6) ^ 2 := by
      rw [hQ, mul_pow, sq_abs]
      field_simp
    rw [e1, Real.log_pow, Real.log_exp]
    norm_num
  have e2 : 1 / (3 * π) * (2 * (3 * π / (2 * α) + 5 / 6) - 5 / 3) = α⁻¹ := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [e, e2] at h
  linarith

/-- **Landau's scale exists and is unique**: there is exactly one `Q > 0` with `Π̂(-Q²) = 1`. -/
theorem existsUnique_landauScale (hα : 0 < α) (hm : m ≠ 0) :
    ∃! Q : ℝ, 0 < Q ∧ renormalizedPolarization α m (-Q ^ 2) = 1 := by
  simp only [renormalizedPolarization_neg_sq]
  have hπ := Real.pi_pos
  have hm2 : 0 < m ^ 2 := by positivity
  set Q₁ := √(15 * π * m ^ 2 / α) with hQ₁
  set Q₂ := |m| * Real.exp (3 * π / (2 * α) + 5 / 6) with hQ₂
  have hQ₁0 : 0 < Q₁ := Real.sqrt_pos.2 (by positivity)
  have hQ₂0 : 0 < Q₂ := mul_pos (abs_pos.2 hm) (Real.exp_pos _)
  have h1 : vacuumShift m Q₁ ≤ α⁻¹ := by
    refine (vacuumShift_le m Q₁).trans_eq ?_
    rw [hQ₁, Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : α⁻¹ ≤ vacuumShift m Q₂ := inv_le_vacuumShift_exp hα hm
  have hcont : ContinuousOn (vacuumShift m) (uIcc Q₁ Q₂) := fun Q hQ => by
    have hQ0 : 0 < Q := (lt_min hQ₁0 hQ₂0).trans_le hQ.1
    exact (hasDerivAt_vacuumShift hm hQ0.ne').continuousAt.continuousWithinAt
  obtain ⟨Q, hQ, he⟩ := intermediate_value_uIcc hcont
    (Icc_subset_uIcc ⟨h1, h2⟩ : α⁻¹ ∈ uIcc (vacuumShift m Q₁) (vacuumShift m Q₂))
  have hQ0 : 0 < Q := (lt_min hQ₁0 hQ₂0).trans_le hQ.1
  refine ⟨Q, ⟨hQ0, by rw [he, mul_inv_cancel₀ hα.ne']⟩, fun P ⟨hP0, hP⟩ => ?_⟩
  refine (strictMonoOn_vacuumShift hm).injOn hP0.le hQ0.le ?_
  rw [he]
  exact eq_inv_of_mul_eq_one_right hP

/-- **The running charge diverges at Landau's scale.** -/
theorem tendsto_runningCharge_landauScale (hα : 0 < α) (hm : m ≠ 0) (hQ : 0 < Q)
    (h : renormalizedPolarization α m (-Q ^ 2) = 1) :
    Tendsto (runningCharge α m) (𝓝[<] Q) atTop := by
  rw [renormalizedPolarization_neg_sq] at h
  have hden : Tendsto (fun P => 1 - α * vacuumShift m P) (𝓝[<] Q) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := ((hasDerivAt_vacuumShift hm hQ.ne').continuousAt.const_mul α).const_sub 1
      have : Tendsto (fun P => 1 - α * vacuumShift m P) (𝓝 Q)
          (𝓝 (1 - α * vacuumShift m Q)) := hc
      rw [h, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hQ] with P hP
      have := mul_lt_mul_of_pos_left (strictMonoOn_vacuumShift hm hP.1.le hQ.le hP.2) hα
      exact sub_pos.2 (h ▸ this)
  have := hden.inv_tendsto_nhdsGT_zero.const_mul_atTop hα
  refine this.congr fun P => ?_
  rw [runningCharge_eq, div_eq_mul_inv, Pi.inv_apply]

/-- **The position of Landau's scale**:
`-α/(5π) ≤ log (Q_L/m) - 3π/(2α) - 5/6 ≤ 0`. -/
theorem log_landauScale_mem (hα : 0 < α) (hm : 0 < m) (hQ : 0 < Q)
    (h : renormalizedPolarization α m (-Q ^ 2) = 1) :
    Real.log (Q / m) - 3 * π / (2 * α) - 5 / 6 ∈ Icc (-(α / (5 * π))) 0 := by
  rw [renormalizedPolarization_neg_sq] at h
  have hπ := Real.pi_pos
  have hV : vacuumShift m Q = α⁻¹ := eq_inv_of_mul_eq_one_right h
  have hsq : 15 * π * m ^ 2 ≤ α * Q ^ 2 := by
    have h1 := hV ▸ vacuumShift_le m Q
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hα] at h1
    exact h1
  have hmem := vacuumShift_sub_log_mem hm.ne' hQ.ne'
  have el : Real.log (Q ^ 2 / m ^ 2) = 2 * Real.log (Q / m) := by
    rw [← div_pow, Real.log_pow]
    norm_num
  set L := Real.log (Q / m) - 3 * π / (2 * α) - 5 / 6 with hL
  have e : vacuumShift m Q - 1 / (3 * π) * (Real.log (Q ^ 2 / m ^ 2) - 5 / 3)
      = -(2 / (3 * π) * L) := by
    rw [hV, el, hL]
    field_simp
    ring
  rw [e] at hmem
  have h1 : L ≤ 0 := by
    have h0 : 0 ≤ 2 / (3 * π) * -L := by
      rw [mul_neg]
      exact hmem.1
    have := nonneg_of_mul_nonneg_right h0 (by positivity)
    linarith
  refine ⟨?_, h1⟩
  have h2 : 2 * m ^ 2 / (π * Q ^ 2) ≤ 2 / (3 * π) * (α / (5 * π)) := by
    have e2 : 2 / (3 * π) * (α / (5 * π)) = 2 * α / (15 * π ^ 2) := by
      field_simp
      ring
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * π)]
  have h3 : 2 / (3 * π) * -L ≤ 2 / (3 * π) * (α / (5 * π)) := by
    rw [mul_neg]
    exact hmem.2.trans h2
  have := le_of_mul_le_mul_left h3 (by positivity)
  linarith

/-- **`Q_L e^{-3π/(2α) - 5/6}/m → 1`** as `α → 0`, for any choice `Q α` of Landau's scales. -/
theorem tendsto_landauScale (hm : 0 < m) {Q : ℝ → ℝ}
    (hQ : ∀ α, 0 < α → 0 < Q α ∧ renormalizedPolarization α m (-Q α ^ 2) = 1) :
    Tendsto (fun α => Q α * Real.exp (-(3 * π / (2 * α)) - 5 / 6) / m) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun α => Real.log (Q α / m) - 3 * π / (2 * α) - 5 / 6) (𝓝[>] 0) (𝓝 0) := by
    have hlo : Tendsto (fun α : ℝ => -(α / (5 * π))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun α : ℝ => -(α / (5 * π)) := by fun_prop
      have := hc.tendsto 0
      rw [zero_div, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    · exact (log_landauScale_mem hα hm (hQ α hα).1 (hQ α hα).2).1
    · exact (log_landauScale_mem hα hm (hQ α hα).1 (hQ α hα).2).2
  have h1 := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have e : Real.log (Q α / m) - 3 * π / (2 * α) - 5 / 6
      = Real.log (Q α / m) + (-(3 * π / (2 * α)) - 5 / 6) := by ring
  rw [Function.comp_apply, e, Real.exp_add, Real.exp_log (div_pos (hQ α hα).1 hm),
    div_mul_eq_mul_div]

/-- **For `α = 1/137.036` Landau's scale exceeds `10^280` electron masses.** -/
theorem pow_mul_lt_landauScale (hm : 0 < m) (hQ : 0 < Q)
    (h : renormalizedPolarization (1 / 137.036) m (-Q ^ 2) = 1) : 10 ^ 280 * m < Q := by
  have h1 := (log_landauScale_mem (by norm_num) hm hQ h).1
  have h10 : Real.log 10 ≤ 196 / 59 * Real.log 2 := by
    have e : (10 : ℝ) ^ 59 ≤ 2 ^ 196 := by norm_num
    have := Real.log_le_log (by positivity) e
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have h2 := Real.log_two_lt_d9
  have e1 : 3 * π / (2 * (1 / 137.036)) = 205.554 * π := by ring
  have e2 : (1 / 137.036 : ℝ) / (5 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_trans (by norm_num : (1 / 137.036 : ℝ) ≤ 5 * 3.14) (by linarith)
  rw [e1] at h1
  have h3 : Real.log (10 ^ 280) < Real.log (Q / m) := by
    rw [Real.log_pow]
    push_cast
    linarith
  rw [← lt_div_iff₀ hm]
  exact (Real.log_lt_log_iff (by positivity) (div_pos hQ hm)).1 h3

end PhysicsMath.ParticlePhysics.VacuumPolarization
