module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Reactions at electrodes: Butler and Volmer, Marcus, Hush and Chidsey

The current at an electrode as a function of the overpotential `η` (in units of `k_B T / e`):
the law of Butler and Volmer, `i = i₀ (e^{(1-α)η} - e^{-αη})`, and the rates of electron transfer
with Marcus's theory when the electron comes from, or goes to, any level of the metal,
`k_red(η) = A ∫ f(ε) e^{-(λ + η - ε)²/4λ} dε`, `k_ox(η) = A ∫ (1 - f(ε)) e^{-(λ - η + ε)²/4λ} dε`
(energies in units of `T`, `f` Fermi's distribution). Exactly, `k_ox / k_red = e^η` and
`k_ox(η) = k_red(-η)`, so that the slope of `ln k_red` at `η = 0` is `-1/2` for every `λ`; and the
rate tends to the finite limit `A √(4πλ)`: there is no law of Tafel for ever.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Butler and Volmer**: two thermally activated rates whose barriers depend linearly on the
  overpotential (an empirical **approximation**, `butlerVolmer`).
- **Marcus, Hush, Chidsey**: each level `ε` of the metal reacts with Marcus's rate, filled with
  the probability `f(ε)`; the density of levels and the coupling are constant (an
  **approximation**), and the electrons of the metal are in equilibrium.

## Main definitions
- `butlerVolmer`, `reductionRate`, `oxidationRate`

## Main results
- `strictMono_butlerVolmer`, `butlerVolmer_eq_zero_iff`, `hasDerivAt_butlerVolmer_zero`,
  `tendsto_log_butlerVolmer_div` (Tafel), `tendsto_butlerVolmer_atBot`
- `oxidationRate_eq_reductionRate_neg`, `oxidationRate_eq_exp_mul`: **detailed balance**
- `hasDerivAt_log_reductionRate_zero`: **the slope is exactly `-1/2`**
- `strictAnti_reductionRate`, `tendsto_reductionRate_atBot`: **the limiting rate**

## References
- T. Erdey-Grúz, M. Volmer, *Zur Theorie der Wasserstoffüberspannung*, Z. Phys. Chem. **150A**,
  203 (1930), doi 10.1515/zpch-1930-15020
- R. A. Marcus, *On the Theory of Electron-Transfer Reactions. VI. Unified Treatment for
  Homogeneous and Electrode Reactions*, J. Chem. Phys. **43**, 679 (1965),
  doi 10.1063/1.1696792
- C. E. D. Chidsey, *Free Energy and Temperature Dependence of Electron Transfer at the
  Metal-Electrolyte Interface*, Science **251**, 919 (1991), doi 10.1126/science.251.4996.919
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ElectronTransfer

variable {i₀ α η A lam : ℝ}

/-! ### Butler and Volmer -/

/-- **The current of Butler and Volmer** `i₀ (e^{(1-α)η} - e^{-αη})`. -/
noncomputable def butlerVolmer (i₀ α η : ℝ) : ℝ :=
  i₀ * (exp ((1 - α) * η) - exp (-(α * η)))

/-- There is no current without overpotential. -/
theorem butlerVolmer_zero (i₀ α : ℝ) : butlerVolmer i₀ α 0 = 0 := by simp [butlerVolmer]

/-- The current grows with the overpotential. -/
theorem strictMono_butlerVolmer (hi : 0 < i₀) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    StrictMono (butlerVolmer i₀ α) := fun a b h => by
  refine mul_lt_mul_of_pos_left ?_ hi
  have ha : exp ((1 - α) * a) ≤ exp ((1 - α) * b) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1))
  have hc : exp (-(α * b)) ≤ exp (-(α * a)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h.le h0))
  rcases h1.lt_or_eq with h1 | rfl
  · have := exp_lt_exp.2 (mul_lt_mul_of_pos_left h (sub_pos.2 h1))
    linarith
  · have := exp_lt_exp.2 (show -(1 * b) < -(1 * a) by linarith)
    linarith

/-- There is no current only without overpotential. -/
theorem butlerVolmer_eq_zero_iff (hi : 0 < i₀) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    butlerVolmer i₀ α η = 0 ↔ η = 0 := by
  have h := (strictMono_butlerVolmer hi h0 h1).injective.eq_iff (a := η) (b := 0)
  rwa [butlerVolmer_zero] at h

/-- **The slope at equilibrium** is `i₀`: the resistance of the electrode is `k_B T / (e i₀)`. -/
theorem hasDerivAt_butlerVolmer_zero (i₀ α : ℝ) : HasDerivAt (butlerVolmer i₀ α) i₀ 0 := by
  refine ((((hasDerivAt_id (0 : ℝ)).const_mul (1 - α)).exp.sub
    ((hasDerivAt_id (0 : ℝ)).const_mul α).neg.exp).const_mul i₀).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, mul_zero, neg_zero, exp_zero]
  ring

/-- **Tafel's law**: `ln i / η → 1 - α` for large overpotentials. -/
theorem tendsto_log_butlerVolmer_div (hi : 0 < i₀) (α : ℝ) :
    Tendsto (fun η => log (butlerVolmer i₀ α η) / η) atTop (𝓝 (1 - α)) := by
  have h : Tendsto (fun η : ℝ => (log i₀ + log (1 - exp (-η))) / η + (1 - α)) atTop
      (𝓝 (0 + (1 - α))) := by
    refine Tendsto.add_const (1 - α) (Tendsto.div_atTop (a := log i₀ + log (1 - 0)) ?_ tendsto_id)
    exact (((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).log (by norm_num)).const_add _)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have h1 : 0 < 1 - exp (-η) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_iff_pos.2 hη))
  have e : butlerVolmer i₀ α η = i₀ * (exp ((1 - α) * η) * (1 - exp (-η))) := by
    rw [butlerVolmer, mul_sub (exp _), mul_one, ← exp_add]
    ring_nf
  rw [e, log_mul hi.ne' (mul_ne_zero (exp_ne_zero _) h1.ne'), log_mul (exp_ne_zero _) h1.ne',
    log_exp]
  field_simp
  ring

/-- Butler and Volmer's cathodic current grows without bound. -/
theorem tendsto_butlerVolmer_atBot (hi : 0 < i₀) (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (butlerVolmer i₀ α) atBot atBot := by
  have ha : Tendsto (fun η => exp ((1 - α) * η)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (sub_pos.2 h1))
  have hb : Tendsto (fun η => exp (-(α * η))) atBot atTop :=
    tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot h0))
  have h := ha.add_atBot (tendsto_neg_atTop_atBot.comp hb)
  exact (h.const_mul_atBot hi).congr fun η => by
    rw [butlerVolmer, Function.comp_apply, ← sub_eq_add_neg]

/-! ### Electrons from all levels of the metal -/

/-- **The rate of reduction**: an electron from the level `ε`, filled with the probability
`f(ε)`, is transferred with Marcus's rate. -/
noncomputable def reductionRate (A lam η : ℝ) : ℝ :=
  A * ∫ ε, fermi ε * exp (-(lam + η - ε) ^ 2 / (4 * lam))

/-- **The rate of oxidation**: the electron goes to an empty level. -/
noncomputable def oxidationRate (A lam η : ℝ) : ℝ :=
  A * ∫ ε, (1 - fermi ε) * exp (-(lam - η + ε) ^ 2 / (4 * lam))

/-- `k_ox(η) = k_red(-η)`. -/
theorem oxidationRate_eq_reductionRate_neg (A lam η : ℝ) :
    oxidationRate A lam η = reductionRate A lam (-η) := by
  rw [oxidationRate, reductionRate, ← integral_neg_eq_self]
  congr 2
  funext ε
  rw [fermi_neg, sub_sub_cancel]
  congr 2

/-- **Detailed balance**: `k_ox / k_red = e^η`, exactly. -/
theorem oxidationRate_eq_exp_mul (A η : ℝ) (hlam : lam ≠ 0) :
    oxidationRate A lam η = exp η * reductionRate A lam η := by
  have h : ∀ ε, (1 - fermi ε) * exp (-(lam - η + ε) ^ 2 / (4 * lam))
      = exp η * (fermi ε * exp (-(lam + η - ε) ^ 2 / (4 * lam))) := fun ε => by
    have e1 : 1 - fermi ε = exp ε * fermi ε := by
      unfold fermi
      have : exp ε + 1 ≠ 0 := (add_pos (exp_pos ε) one_pos).ne'
      field_simp
      ring
    have e2 : exp ε * exp (-(lam - η + ε) ^ 2 / (4 * lam))
        = exp η * exp (-(lam + η - ε) ^ 2 / (4 * lam)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    rw [e1]
    linear_combination fermi ε * e2
  simp only [oxidationRate, reductionRate, h, integral_const_mul]
  ring

private theorem integrable_levelWeight (hlam : 0 < lam) :
    Integrable fun u : ℝ => exp (-(lam - u) ^ 2 / (4 * lam)) := by
  refine ((integrable_exp_neg_mul_sq (b := (4 * lam)⁻¹) (by positivity)).comp_sub_left
    lam).congr (ae_of_all _ fun u => ?_)
  simp only
  congr 1
  ring

private theorem integral_levelWeight (hlam : 0 < lam) :
    ∫ u : ℝ, exp (-(lam - u) ^ 2 / (4 * lam)) = √(4 * π * lam) := by
  have h : ∀ u : ℝ, exp (-(lam - u) ^ 2 / (4 * lam)) = exp (-(4 * lam)⁻¹ * (lam - u) ^ 2) :=
    fun u => by
      congr 1
      ring
  simp only [h]
  rw [integral_sub_left_eq_self (fun u => exp (-(4 * lam)⁻¹ * u ^ 2)), integral_gaussian]
  congr 1
  field_simp

/-- In terms of `u = ε - η` the overpotential enters only the filling of the levels. -/
private theorem reductionRate_eq_shift (A lam η : ℝ) :
    reductionRate A lam η = A * ∫ u, fermi (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)) := by
  rw [reductionRate, ← integral_add_right_eq_self (fun ε => fermi ε
    * exp (-(lam + η - ε) ^ 2 / (4 * lam))) η]
  congr 2
  funext u
  congr 2
  ring

private theorem integrable_fermi_shift (hlam : 0 < lam) (η : ℝ) :
    Integrable fun u => fermi (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)) := by
  refine (integrable_levelWeight hlam).bdd_mul (c := 1)
    (continuous_fermi.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [norm_of_nonneg (fermi_pos _).le]
  exact fermi_le_one _

private theorem hasDerivAt_reductionRate (A : ℝ) (hlam : 0 < lam) (η : ℝ) :
    HasDerivAt (reductionRate A lam)
      (A * ∫ u, -fermiWeight (u + η) * exp (-(lam - u) ^ 2 / (4 * lam))) η := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := η)
    (F := fun η u => fermi (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)))
    (F' := fun η u => -fermiWeight (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)))
    (bound := fun u => exp (-(lam - u) ^ 2 / (4 * lam))) (s := univ) univ_mem
    (Eventually.of_forall fun x => (integrable_fermi_shift hlam x).aestronglyMeasurable)
    (integrable_fermi_shift hlam η)
    (((continuous_fermiWeight.comp (continuous_id.add continuous_const)).neg.mul
      (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun u x _ => by
      rw [norm_mul, norm_neg, norm_of_nonneg (fermiWeight_pos _).le,
        norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (exp_pos _).le
        ((fermiWeight_le_exp_neg_abs _).trans (exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)))))
    (integrable_levelWeight hlam)
    (ae_of_all _ fun u x _ => by
      refine HasDerivAt.mul_const ?_ _
      exact (hasDerivAt_fermi (u + x)).comp_const_add u x)
  have e : reductionRate A lam
      = fun η => A * ∫ u, fermi (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)) :=
    funext (reductionRate_eq_shift A lam)
  rw [e]
  exact h.2.const_mul A

/-- The rate is positive. -/
theorem reductionRate_pos (hA : 0 < A) (hlam : 0 < lam) (η : ℝ) : 0 < reductionRate A lam η := by
  rw [reductionRate_eq_shift]
  refine mul_pos hA (integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_
    (integrable_fermi_shift hlam η) (fun u => (mul_pos (fermi_pos _) (exp_pos _)).le)
    (mul_pos (fermi_pos _) (exp_pos _)).ne')
  exact (continuous_fermi.comp (continuous_id.add continuous_const)).mul (by fun_prop)

/-- **The rate of reduction falls as the overpotential grows.** -/
theorem strictAnti_reductionRate (hA : 0 < A) (hlam : 0 < lam) :
    StrictAnti (reductionRate A lam) := by
  refine strictAnti_of_deriv_neg fun η => ?_
  rw [(hasDerivAt_reductionRate A hlam η).deriv]
  refine mul_neg_of_pos_of_neg hA ?_
  simp only [neg_mul, integral_neg, neg_lt_zero]
  have hc : Continuous fun u => fermiWeight (u + η) * exp (-(lam - u) ^ 2 / (4 * lam)) :=
    (continuous_fermiWeight.comp (continuous_id.add continuous_const)).mul (by fun_prop)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc ?_
    (fun u => (mul_pos (fermiWeight_pos _) (exp_pos _)).le)
    (mul_pos (fermiWeight_pos _) (exp_pos _)).ne'
  refine (integrable_levelWeight hlam).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_of_nonneg (mul_pos (fermiWeight_pos _) (exp_pos _)).le]
  exact mul_le_of_le_one_left (exp_pos _).le
    ((fermiWeight_le_exp_neg_abs _).trans (exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))))

/-- **The slope at equilibrium is exactly `-1/2`**, whatever the reorganization energy: the
transfer coefficient is `1/2`. -/
theorem hasDerivAt_log_reductionRate_zero (hA : 0 < A) (hlam : 0 < lam) :
    HasDerivAt (fun η => log (reductionRate A lam η)) (-(1 / 2)) 0 := by
  have h := (hasDerivAt_reductionRate A hlam 0).log (reductionRate_pos hA hlam 0).ne'
  set d := (A * ∫ u, -fermiWeight (u + 0) * exp (-(lam - u) ^ 2 / (4 * lam)))
    / reductionRate A lam 0 with hd
  have e : (fun η => log (reductionRate A lam (-η)))
      = fun η => η + log (reductionRate A lam η) := by
    funext η
    rw [← oxidationRate_eq_reductionRate_neg, oxidationRate_eq_exp_mul A η hlam.ne',
      log_mul (exp_ne_zero _) (reductionRate_pos hA hlam η).ne', log_exp]
  have h1 : HasDerivAt (fun η => log (reductionRate A lam (-η))) (-d) 0 := by
    have h' : HasDerivAt (fun η => log (reductionRate A lam η)) d (-0) := by rwa [neg_zero]
    exact (h'.comp 0 (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  rw [e] at h1
  have h2 := h1.unique ((hasDerivAt_id (0 : ℝ)).add h)
  have h3 : d = -(1 / 2) := by linarith
  rwa [h3] at h

/-- **The rate has a finite limit** `A √(4πλ)` for large negative overpotentials: unlike the law
of Butler and Volmer, it does not grow for ever. -/
theorem tendsto_reductionRate_atBot (A : ℝ) (hlam : 0 < lam) :
    Tendsto (reductionRate A lam) atBot (𝓝 (A * √(4 * π * lam))) := by
  have hf : ∀ u : ℝ, Tendsto (fun η => fermi (u + η)) atBot (𝓝 1) := fun u => by
    have h : Tendsto (fun η => (exp (u + η) + 1)⁻¹) atBot (𝓝 ((0 + 1)⁻¹)) :=
      ((tendsto_exp_atBot.comp (tendsto_atBot_add_const_left atBot u tendsto_id)).add_const
        1).inv₀ (by norm_num)
    rw [zero_add, inv_one] at h
    exact h
  rw [← integral_levelWeight hlam]
  refine Tendsto.congr (fun η => (reductionRate_eq_shift A lam η).symm) (Tendsto.const_mul A ?_)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => exp (-(lam - u) ^ 2 / (4 * lam)))
    (Eventually.of_forall fun η => (integrable_fermi_shift hlam η).aestronglyMeasurable)
    (Eventually.of_forall fun η => ae_of_all _ fun u => ?_) (integrable_levelWeight hlam)
    (ae_of_all _ fun u => ?_)
  · rw [norm_mul, norm_of_nonneg (fermi_pos _).le, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (exp_pos _).le (fermi_le_one _)
  · simpa using (hf u).mul_const (exp (-(lam - u) ^ 2 / (4 * lam)))

end PhysicsMath.StatisticalMechanics.ElectronTransfer
