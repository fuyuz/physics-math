module

public import PhysicsMath.Mathematics.ExhaustingCutoff
public import PhysicsMath.Mathematics.ProductRule
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PhysicsMath.Electromagnetism.Electrostatics.Poisson

/-!
# The electrostatic energy

The energy `½ ∫ ρ φ` of the charges equals the energy `½ ∫ |E|²` of their field.

## Physical assumptions
- Poisson's equation, through its solution `Electrostatics/Poisson.lean`.
- The charge density is `C²` and has compact support.

## Main results
- `integrable_field_sq`: the field has finite energy
- `energy_charges_eq_energy_field`: `½ ∫ ρ φ = ½ ∫ |E|²`

## References
- J. D. Jackson, *Classical Electrodynamics*, §1.11
-/

@[expose] public section

open MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Electrostatics

variable {ρ : Space → ℝ}

/-- A continuous function that is `O(‖x‖⁻⁴)` at infinity is integrable in three dimensions. -/
theorem integrable_of_norm_le_rpow_neg_four {f : Space → ℝ} (hf : Continuous f) {C R : ℝ}
    (hb : ∀ x, R ≤ ‖x‖ → ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-4 : ℝ)) : Integrable f := by
  have hg : Integrable fun x : Space => C * (1 + ‖x‖) ^ (-4 : ℝ) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul C
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hi : Integrable ((Metric.closedBall (0 : Space) R).indicator fun _ => M) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (hg.norm.add hi.norm).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]
  rcases le_or_gt R ‖x‖ with h | h
  · exact ((hb x h).trans (Real.le_norm_self _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hx : x ∈ Metric.closedBall (0 : Space) R := mem_closedBall_zero_iff.2 h.le
    rw [indicator_of_mem hx]
    exact ((hM x hx).trans (Real.le_norm_self _)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem inv_pow_four_le {t : ℝ} (ht : 1 ≤ t) : (t ^ 4)⁻¹ ≤ 16 * (1 + t) ^ (-4 : ℝ) := by
  have h0 : 0 < t := one_pos.trans_le ht
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (1 + t) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = 16 * t ^ 4 := by ring

/-- The decay of the potential and of the field of a compactly supported charge. -/
theorem exists_decay (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ x : Space, R ≤ ‖x‖ →
      |newtonPotential ρ x| ≤ C / ‖x‖ ∧
        ∀ i, |partialDeriv i (newtonPotential ρ) x| ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨R, hR0, hR⟩ := hρs.exists_supportedInRadius
  have hQ : 0 ≤ ∫ y, |ρ y| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨∫ y, |ρ y|, max (2 * R + 1) 1, hQ, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hx0 : 0 < ‖x‖ := one_pos.trans_le hx1
  have hxr : ‖x‖ ≤ radius x := norm_le_radius x
  have hx2 : 2 * R < radius x :=
    lt_of_lt_of_le (lt_add_one _) (((le_max_left _ _).trans hx).trans hxr)
  have hr0 : 0 < radius x := hx0.trans_le hxr
  have hπ := Real.two_le_pi
  have hπ0 := Real.pi_pos
  constructor
  · refine (abs_newtonPotential_le hρ.continuous hρs hR hx2.le hr0).trans ?_
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hx0 (hxr.trans ?_)) hQ
    exact le_mul_of_one_le_left hr0.le (by linarith)
  · intro i
    refine (abs_partialDeriv_newtonPotential_le (hρ.of_le one_le_two) hρs hR hR0.le hx2 i).trans ?_
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) hQ
    exact (pow_le_pow_left₀ hx0.le hxr 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))

/-- The field of a compactly supported charge is square integrable. -/
theorem integrable_field_sq (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) (i : Fin 3) :
    Integrable fun x => partialDeriv i (newtonPotential ρ) x ^ 2 := by
  obtain ⟨C, R, hC, hR, hd⟩ := exists_decay hρ hρs
  have hφ := contDiff_coulombSolution hρ hρs
  refine integrable_of_norm_le_rpow_neg_four
    ((continuous_partialDeriv (hφ.of_le one_le_two)).pow 2) (C := C ^ 2 * 16) (R := R)
    fun x hx => ?_
  have h1 := (hd x hx).2 i
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, div_pow, ← pow_mul, div_eq_mul_inv] at h2
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left (inv_pow_four_le (hR.trans hx)) (sq_nonneg _))

/-- Green's identity with a cut-off `g`:
`∫ g |∇φ|² = ∫ g ρ φ - Σ ∫ φ ∂ᵢg ∂ᵢφ` for the potential `φ` of the charge `ρ`. -/
private theorem integral_cutoff_mul_sum_sq (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    {g : Space → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ x, g x * ∑ i, partialDeriv i (newtonPotential ρ) x ^ 2
      = (∫ x, g x * (ρ x * newtonPotential ρ x))
        - ∑ i, ∫ x, newtonPotential ρ x
          * (partialDeriv i g x * partialDeriv i (newtonPotential ρ) x) := by
  set φ := newtonPotential ρ with hφdef
  have hφ : ContDiff ℝ 2 φ := contDiff_coulombSolution hρ hρs
  have hdφ : ∀ i, ContDiff ℝ 1 (partialDeriv i φ) := fun i => contDiff_partialDeriv (n := 1) hφ
  have hi1 : ∀ i, Integrable fun x => g x * partialDeriv i φ x ^ 2 := fun i =>
    (hg.continuous.mul ((hdφ i).continuous.pow 2)).integrable_of_hasCompactSupport hgs.mul_right
  have hi2 : ∀ i, Integrable fun x => φ x * (partialDeriv i g x * partialDeriv i φ x) := fun i =>
    (hφ.continuous.mul ((continuous_partialDeriv hg).mul
      (hdφ i).continuous)).integrable_of_hasCompactSupport
      ((hasCompactSupport_partialDeriv hgs).mul_right.mul_left)
  have hi3 : ∀ i, Integrable fun x => partialDeriv i (partialDeriv i φ) x * (g x * φ x) :=
    fun i => ((continuous_partialDeriv (hdφ i)).mul (hg.continuous.mul
      hφ.continuous)).integrable_of_hasCompactSupport hgs.mul_right.mul_left
  have hparts : ∀ i, ∫ x, g x * partialDeriv i φ x ^ 2
      = -(∫ x, partialDeriv i (partialDeriv i φ) x * (g x * φ x))
        - ∫ x, φ x * (partialDeriv i g x * partialDeriv i φ x) := by
    intro i
    have h := integral_mul_partialDeriv (f := partialDeriv i φ) (g := fun x => g x * φ x)
      (hdφ i) (hg.mul (hφ.of_le one_le_two)) hgs.mul_right i
    have hprod : ∀ x, partialDeriv i φ x * partialDeriv i (fun y => g y * φ y) x
        = g x * partialDeriv i φ x ^ 2
          + φ x * (partialDeriv i g x * partialDeriv i φ x) := by
      intro x
      rw [partialDeriv_mul (hg.differentiable one_ne_zero x) (hφ.differentiable two_ne_zero x)]
      ring
    rw [integral_congr_ae (ae_of_all _ hprod), integral_add (hi1 i) (hi2 i)] at h
    linarith
  have h1 : ∫ x, g x * ∑ i, partialDeriv i φ x ^ 2
      = ∑ i, ∫ x, g x * partialDeriv i φ x ^ 2 := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hi1 i
  have h2 : ∫ x, g x * (ρ x * φ x)
      = -∑ i, ∫ x, partialDeriv i (partialDeriv i φ) x * (g x * φ x) := by
    rw [← integral_finsetSum _ fun i _ => hi3 i, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h3 : ∑ i, partialDeriv i (partialDeriv i φ) x = -ρ x :=
      laplacian_newtonPotential hρ hρs x
    simp only [← Finset.sum_mul, h3]
    ring
  rw [h1, h2, Finset.sum_congr rfl fun i _ => hparts i, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]

/-- The term of Green's identity with the derivative of the cut-off vanishes as the cut-off
exhausts the space. -/
private theorem tendsto_integral_potential_mul_cutoff (hρ : ContDiff ℝ 2 ρ)
    (hρs : HasCompactSupport ρ) {g : ℕ → Space → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hgd : ∀ n, ContDiff ℝ 1 (g n)) (i : Fin 3)
    (hdgb : ∀ n x, ‖x‖ ≠ 0 → |partialDeriv i (g n) x| ≤ M / ‖x‖)
    (hdg0 : ∀ (n : ℕ) x, ‖x‖ < n + 1 → partialDeriv i (g n) x = 0) :
    Tendsto (fun n => ∫ x, newtonPotential ρ x
      * (partialDeriv i (g n) x * partialDeriv i (newtonPotential ρ) x)) atTop (𝓝 0) := by
  obtain ⟨C, R, hC, hR, hd⟩ := exists_decay hρ hρs
  set φ := newtonPotential ρ with hφdef
  have hφ : ContDiff ℝ 2 φ := contDiff_coulombSolution hρ hρs
  have hdφ : ContDiff ℝ 1 (partialDeriv i φ) := contDiff_partialDeriv (n := 1) hφ
  have hbd : Integrable fun x : Space => ‖φ x * partialDeriv i φ x‖ * (M / max ‖x‖ R) := by
    have hc : Continuous fun x : Space => ‖φ x * partialDeriv i φ x‖ * (M / max ‖x‖ R) :=
      (hφ.continuous.mul hdφ.continuous).norm.mul (continuous_const.div
        (continuous_norm.max continuous_const)
        fun x => (one_pos.trans_le (hR.trans (le_max_right _ _))).ne')
    refine integrable_of_norm_le_rpow_neg_four hc (C := C * C * M * 16) (R := R) fun x hx => ?_
    have hx0 : 0 < ‖x‖ := one_pos.trans_le (hR.trans hx)
    have h1 := (hd x hx).1
    have h2 := (hd x hx).2 i
    rw [max_eq_left hx, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul]
    calc |φ x| * |partialDeriv i φ x| * (M / ‖x‖)
        ≤ C / ‖x‖ * (C / ‖x‖ ^ 2) * (M / ‖x‖) := by gcongr
      _ = C * C * M * (‖x‖ ^ 4)⁻¹ := by
        have := hx0.ne'
        field_simp
      _ ≤ C * C * M * (16 * (1 + ‖x‖) ^ (-4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_pow_four_le (hR.trans hx)) (by positivity)
      _ = C * C * M * 16 * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun n x => φ x * (partialDeriv i (g n) x * partialDeriv i φ x))
    (f := fun _ => (0 : ℝ)) (fun x => ‖φ x * partialDeriv i φ x‖ * (M / max ‖x‖ R))
    (Eventually.of_forall fun n => (hφ.continuous.mul ((continuous_partialDeriv (hgd n)).mul
      hdφ.continuous)).aestronglyMeasurable) ?_ hbd (ae_of_all _ fun x => ?_)
  · simpa using hlim
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn
    refine ae_of_all _ fun x => ?_
    rw [mul_left_comm, norm_mul, mul_comm ‖φ x * partialDeriv i φ x‖]
    rcases lt_or_ge ‖x‖ R with h | h
    · rw [hdg0 n x (h.trans_le (hn.trans (le_add_of_nonneg_right zero_le_one))), norm_zero,
        zero_mul]
      have : 0 < max ‖x‖ R := one_pos.trans_le (hR.trans (le_max_right _ _))
      positivity
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [max_eq_left h, Real.norm_eq_abs]
      exact hdgb n x (one_pos.trans_le (hR.trans h)).ne'
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    rw [hdg0 n x (hn.trans_lt (lt_add_one _)), zero_mul, mul_zero]

/-- **The energy of a charge distribution is the energy of its field**:
`½ ∫ ρ φ = ½ ∫ |E|²`. -/
theorem energy_charges_eq_energy_field (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) :
    1 / 2 * ∫ x, ρ x * newtonPotential ρ x
      = 1 / 2 * ∫ x, ∑ i, negGrad (newtonPotential ρ) x i ^ 2 := by
  congr 1
  obtain ⟨g, M, hM0, hgd, hgs, hgle, hglim, hdgb, hdg0⟩ := exists_exhaustingCutoff (d := 3)
  have hφ : ContDiff ℝ 2 (newtonPotential ρ) := contDiff_coulombSolution hρ hρs
  have hsq : Integrable fun x => ∑ i, partialDeriv i (newtonPotential ρ) x ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_field_sq hρ hρs i
  have hρφ : Integrable fun x => ρ x * newtonPotential ρ x :=
    (hρ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hρs.mul_right
  have hcut := fun (f : Space → ℝ) (hf : Integrable f) =>
    tendsto_integral_mul_of_eventually_eq_one
      (fun n => (hgd n).continuous.aestronglyMeasurable) hgle hglim hf
  have h1 := hcut _ hsq
  have h2 := (hcut _ hρφ).sub (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_integral_potential_mul_cutoff hρ hρs hM0 hgd i (fun n => hdgb n i)
      fun n => hdg0 n i)
  rw [Finset.sum_const_zero, sub_zero] at h2
  have h3 := tendsto_nhds_unique h1 (h2.congr fun n =>
    (integral_cutoff_mul_sum_sq hρ hρs (hgd n) (hgs n)).symm)
  simp only [negGrad, neg_sq]
  exact h3.symm

end PhysicsMath.Electromagnetism.Electrostatics
