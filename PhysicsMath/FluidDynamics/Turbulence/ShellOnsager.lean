module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.FluidDynamics.Turbulence.ShellModel

/-!
# The threshold of Onsager in the model of the cascade

Onsager conjectured that a flow without viscosity conserves its energy if its velocity is Hölder
continuous with an exponent above `1/3`, and need not otherwise. Both parts have been proved for
the equations of Euler (Constantin, E and Titi; Isett), but not in this library. In the model of
`ShellModel.lean` the corresponding statement is: if without friction `λ^{j/3} a_j(t) → 0` for
`j → ∞`, uniformly in the time, then the energy `½ Σ a_j²` changes only by the work of the force,
so it is conserved without a force. The state of Kolmogorov shows that the exponent `1/3` cannot be
lowered: there `λ^{j/3} a_j` is constant, the energy does not change, and the force does work.

## Physical assumptions
Those of `ShellModel.lean` with `ν = 0`: the model of the cascade, an input.

## Main definitions
- `totalEnergy`

## Main results
- `IsShellSolution.totalEnergy_sub`: `E(T) - E(0) = ∫₀ᵀ f a_0` under the decay above
- `IsShellSolution.totalEnergy_eq`: conservation of energy without force
- `kolmogorovState_violates_balance`: the exponent `1/3` is sharp for the balance with a force

## Not covered
Whether the exponent is sharp for solutions without a force. The two theorems for the equations of
Euler.

## References
- L. Onsager, *Statistical hydrodynamics*, Nuovo Cimento **6**, 279 (1949)
- P. Constantin, W. E, E. S. Titi, *Onsager's conjecture on the energy conservation for solutions of
  Euler's equation*, Commun. Math. Phys. **165**, 207 (1994)
- P. Isett, *A proof of Onsager's conjecture*, Ann. of Math. **188**, 871 (2018)
- A. Cheskidov, S. Friedlander, N. Pavlović, *Inviscid dyadic model of turbulence: The fixed
  point and Onsager's conjecture*, J. Math. Phys. **48**, 065503 (2007)
-/

@[expose] public section

open Filter Real MeasureTheory Set
open scoped Topology

namespace PhysicsMath.FluidDynamics.Turbulence

/-- The energy `½ Σ a_j²` of all levels. It is meant for states where the series converges: the
Lean sum of a divergent series is zero. -/
noncomputable def totalEnergy (a : ℕ → ℝ) : ℝ := (∑' j, a j ^ 2) / 2

variable {lam f T : ℝ}

theorem rpow_natCast_div_three (hlam : 0 < lam) (j : ℕ) :
    lam ^ ((j : ℝ) / 3) = (cascadeRatio lam ^ j)⁻¹ := by
  rw [cascadeRatio, ← rpow_natCast, ← rpow_mul hlam.le, ← rpow_neg hlam.le]
  congr 1
  ring

theorem cascadeRatio_lt_one (hlam : 1 < lam) : cascadeRatio lam < 1 :=
  rpow_lt_one_of_one_lt_of_neg hlam (by norm_num)

/-- If `|a_j| ≤ λ^{-j/3}` from some level on, the energy of the levels up to `J` tends to the
total energy. -/
theorem tendsto_shellEnergy (hlam : 1 < lam) {a : ℕ → ℝ} {J₀ : ℕ}
    (h : ∀ j, J₀ ≤ j → |a j| ≤ cascadeRatio lam ^ j) :
    Summable (fun j => a j ^ 2) ∧
      Tendsto (fun J => shellEnergy J a) atTop (𝓝 (totalEnergy a)) := by
  have hr := cascadeRatio_pos (one_pos.trans hlam)
  have hr1 := cascadeRatio_lt_one hlam
  have hs : Summable fun j => a j ^ 2 := by
    refine (summable_nat_add_iff J₀).1 (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun j => ?_) ((summable_nat_add_iff J₀).2 (summable_geometric_of_lt_one
        (sq_nonneg (cascadeRatio lam)) (pow_lt_one₀ hr.le hr1 two_ne_zero))))
    rw [← pow_mul, mul_comm, pow_mul, ← sq_abs (a _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _ (Nat.le_add_left _ _)) 2
  exact ⟨hs, ((hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const 2)⟩

/-- **The balance of energy without friction** (Onsager's threshold in the model): if
`λ^{j/3} |a_j(t)| → 0` uniformly for `0 ≤ t ≤ T`, no energy is lost to the small scales: the
total energy changes by the work of the force. -/
theorem IsShellSolution.totalEnergy_sub (hlam : 1 < lam) {a : ℕ → ℝ → ℝ}
    (h : IsShellSolution lam 0 f a) (hT : 0 ≤ T)
    (hdecay : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 T, lam ^ ((j : ℝ) / 3) * |a j t| ≤ ε) :
    totalEnergy (fun j => a j T) - totalEnergy (fun j => a j 0) = ∫ t in (0)..T, f * a 0 t := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hr := cascadeRatio_pos hlam0
  have hbound : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 T,
      |a j t| ≤ ε * cascadeRatio lam ^ j := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hdecay ε hε
    refine ⟨J, fun j hj t ht => ?_⟩
    have := hJ j hj t ht
    rwa [rpow_natCast_div_three hlam0, inv_mul_le_iff₀ (pow_pos hr j), mul_comm] at this
  have hE : ∀ t ∈ Icc 0 T,
      Tendsto (fun J => shellEnergy J fun j => a j t) atTop (𝓝 (totalEnergy fun j => a j t)) := by
    intro t ht
    obtain ⟨J, hJ⟩ := hbound 1 one_pos
    exact (tendsto_shellEnergy hlam (J₀ := J) fun j hj => by simpa using hJ j hj t ht).2
  have hcont : ∀ j, ContinuousOn (a j) (uIcc 0 T) := by
    intro j t ht
    rw [uIcc_of_le hT] at ht
    exact (h j t ht.1).continuousAt.continuousWithinAt
  have hflux : ∀ J, ContinuousOn (fun t => shellFlux lam J fun j => a j t) (uIcc 0 T) :=
    fun J => (continuousOn_const.mul ((hcont J).pow 2)).mul (hcont (J + 1))
  have hwork : IntervalIntegrable (fun t => f * a 0 t) volume 0 T :=
    (continuousOn_const.mul (hcont 0)).intervalIntegrable
  have hJ : ∀ J, shellEnergy J (fun j => a j T) - shellEnergy J (fun j => a j 0)
      = (∫ t in (0)..T, f * a 0 t) - ∫ t in (0)..T, shellFlux lam J fun j => a j t := by
    intro J
    rw [← intervalIntegral.integral_sub hwork (hflux J).intervalIntegrable]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => shellEnergy J fun j => a j s) (fun t ht => ?_)
      (hwork.sub (hflux J).intervalIntegrable)).symm
    rw [uIcc_of_le hT] at ht
    simpa using h.hasDerivAt_shellEnergy J ht.1
  have hzero : Tendsto (fun J => ∫ t in (0)..T, shellFlux lam J fun j => a j t) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun δ hδ => ?_
    have hK : 0 < lam * cascadeRatio lam * T + 1 := by positivity
    set ε := min 1 (δ / (lam * cascadeRatio lam * T + 1)) with hε
    have hε0 : 0 < ε := lt_min one_pos (div_pos hδ hK)
    obtain ⟨J₀, hJ₀⟩ := hbound ε hε0
    refine ⟨J₀, fun J hJ' => ?_⟩
    have hle : ∀ t ∈ uIoc 0 T, ‖shellFlux lam J fun j => a j t‖
        ≤ ε ^ 3 * (lam * cascadeRatio lam) := by
      intro t ht
      rw [uIoc_of_le hT] at ht
      have htI := Ioc_subset_Icc_self ht
      have h1 := hJ₀ J hJ' t htI
      have h2 := hJ₀ (J + 1) (by lia) t htI
      have h3 : (lam * cascadeRatio lam ^ 3) ^ J = 1 := by
        rw [mul_cascadeRatio_pow_three hlam0, one_pow]
      have e : ε ^ 3 * (lam * cascadeRatio lam)
          = lam ^ (J + 1) * (ε * cascadeRatio lam ^ J) ^ 2 * (ε * cascadeRatio lam ^ (J + 1)) := by
        calc ε ^ 3 * (lam * cascadeRatio lam)
            = ε ^ 3 * (lam * cascadeRatio lam) * (lam * cascadeRatio lam ^ 3) ^ J := by
              rw [h3, mul_one]
          _ = _ := by ring
      rw [e, shellFlux, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hlam0.le]
      simp only [Real.norm_eq_abs]
      gcongr
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [dist_zero_right]
    refine hb.trans_lt ?_
    rw [sub_zero, abs_of_nonneg hT]
    have hε3 : ε ^ 3 ≤ ε := pow_le_of_le_one hε0.le (min_le_left _ _) three_ne_zero
    calc ε ^ 3 * (lam * cascadeRatio lam) * T
        ≤ ε * (lam * cascadeRatio lam * T) := by
          rw [mul_assoc]
          gcongr
      _ < ε * (lam * cascadeRatio lam * T + 1) := by
          gcongr
          exact lt_add_one _
      _ ≤ δ := (le_div_iff₀ hK).1 (min_le_right _ _)
  have hlim := (hE T (right_mem_Icc.2 hT)).sub (hE 0 (left_mem_Icc.2 hT))
  have hlim' : Tendsto (fun J => shellEnergy J (fun j => a j T)
      - shellEnergy J (fun j => a j 0)) atTop (𝓝 ((∫ t in (0)..T, f * a 0 t) - 0)) := by
    simp only [hJ]
    exact hzero.const_sub _
  rw [sub_zero] at hlim'
  exact tendsto_nhds_unique hlim hlim'

/-- **Conservation of energy**: without friction and force, a solution with
`λ^{j/3} |a_j(t)| → 0` uniformly in the time keeps its energy. -/
theorem IsShellSolution.totalEnergy_eq (hlam : 1 < lam) {a : ℕ → ℝ → ℝ}
    (h : IsShellSolution lam 0 0 a) (hT : 0 ≤ T)
    (hdecay : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 T, lam ^ ((j : ℝ) / 3) * |a j t| ≤ ε) :
    totalEnergy (fun j => a j T) = totalEnergy fun j => a j 0 := by
  have := h.totalEnergy_sub hlam hT hdecay
  simp only [zero_mul, intervalIntegral.integral_zero] at this
  exact sub_eq_zero.1 this

/-- **The exponent `1/3` cannot be lowered**: in the state of Kolmogorov `λ^{j/3} a_j` is the same
on all levels, so `λ^{αj} a_j → 0` for every `α < 1/3`; the state is a solution without friction,
and its energy does not change although the force does work. -/
theorem kolmogorovState_violates_balance (hlam : 1 < lam) (hf : 0 < f) (hT : 0 < T) :
    (∀ j : ℕ, lam ^ ((j : ℝ) / 3) * kolmogorovState lam f j = √f * cascadeRatio lam) ∧
      (∀ α < (1 : ℝ) / 3, Tendsto (fun j : ℕ => lam ^ (α * j) * kolmogorovState lam f j)
        atTop (𝓝 0)) ∧
      totalEnergy (kolmogorovState lam f) - totalEnergy (kolmogorovState lam f)
        ≠ ∫ _ in (0)..T, f * kolmogorovState lam f 0 := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hr := cascadeRatio_pos hlam0
  have h1 : ∀ j : ℕ, lam ^ ((j : ℝ) / 3) * kolmogorovState lam f j = √f * cascadeRatio lam := by
    intro j
    rw [rpow_natCast_div_three hlam0, kolmogorovState, pow_succ]
    field_simp
  refine ⟨h1, fun α hα => ?_, ?_⟩
  · have hq : lam ^ (α - 1 / 3) < 1 := rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (rpow_nonneg hlam0.le _) hq).mul_const
      (√f * cascadeRatio lam)
    rw [zero_mul] at h
    refine h.congr fun j => ?_
    have e : lam ^ (α * j) = (lam ^ (α - 1 / 3)) ^ j * lam ^ ((j : ℝ) / 3) := by
      rw [← rpow_natCast, ← rpow_mul hlam0.le, ← rpow_add hlam0]
      congr 1
      ring
    rw [e, mul_assoc, h1]
  · rw [sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_pos hT (mul_pos hf (kolmogorovState_pos hlam0 hf 0))).ne

end PhysicsMath.FluidDynamics.Turbulence
