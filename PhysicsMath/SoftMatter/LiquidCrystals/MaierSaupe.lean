module

public import PhysicsMath.Mathematics.SphereQuadraticForm
public import PhysicsMath.SoftMatter.LiquidCrystals.Orientations
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# The theory of Maier and Saupe: order parameter and self-consistency

Each molecule of a nematic liquid crystal is oriented along a unit vector `n`, and molecules prefer
to be parallel. The free energy per molecule, divided by the temperature, of a distribution `ρ` of
orientations is `F_J[ρ] = ∫ ρ log (4πρ) - (J/2) ∬ P₂(n·n') ρ(n) ρ(n')`, where `J` is the strength of
the coupling divided by `T`.

With the order parameter `M = ∫ ρ (n nᵀ - 1/3)` the energy is `-(3J/4) tr M²`, and minimizing `F_J`
over `ρ` is the same as minimizing `Φ_J(B) = tr B²/(3J) - log ⟨e^{n·Bn}⟩` over symmetric traceless
matrices `B`, where `⟨·⟩` is the mean over the sphere. The minimizers are the distributions
`ρ ∝ e^{n·Bn}` with `B = (3J/2) M`.

## Physical assumptions
- The free energy `F_J` is an **input**, the mean field approximation of Maier and Saupe: the
  entropy of independent molecules and the mean of a pair energy `-J P₂(n·n')`. It is not derived
  from a Hamiltonian of interacting molecules. The equilibrium states are its minimizers.

## Main definitions
- `maierSaupe`: `F_J[ρ]`
- `orderMatrix`: `M`
- `IsOrderParameter`: symmetric traceless matrices
- `boltzmann B`: the density `∝ e^{n·Bn}`
- `landau`: `Φ_J(B)`
- `IsMinimizer`: equilibrium states

## Main results
- `maierSaupe_eq_orderMatrix`: the energy is `-(3J/4) tr M²`
- `maierSaupe_eq_relative`: `F_J[ρ]` as a relative entropy, `Φ_J(B)` and a square
- `IsMinimizer.ae_eq_boltzmann`: a minimizer is `∝ e^{n·Bn}` with `B = (3J/2) M`, and this `B`
  minimizes `Φ_J`
- `isMinimizer_boltzmann`: a minimizer `B` of `Φ_J` gives a minimizer of `F_J` with the same value,
  and `B = (3J/2) M`
- `exists_isMinimizer_landau`, `exists_isMinimizer`: minimizers exist

## Not covered
Positional order (smectic and crystalline phases), the shape of the molecules and the density,
spatial variation of the order, dynamics.

## References
- W. Maier, A. Saupe, *Eine einfache molekulare Theorie des nematischen kristallinflüssigen
  Zustandes*, Z. Naturforsch. A **13**, 564 (1958)
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {J : ℝ} {ρ σ : Space3 → ℝ} {B C : Matrix (Fin 3) (Fin 3) ℝ}

/-- The free energy per molecule over `T` of Maier and Saupe,
`∫ ρ log (4πρ) - (J/2) ∬ P₂(n·m) ρ(n) ρ(m)`. -/
noncomputable def maierSaupe (J : ℝ) (ρ : Space3 → ℝ) : ℝ :=
  alignmentCost ρ
    - J / 2 * ∫ n, ∫ m, legendreP2 (n ⬝ᵥ m) * ρ n * ρ m ∂sphereMeasure 3 ∂sphereMeasure 3

/-- The **order parameter** `M = ∫ ρ (n nᵀ - 1/3)`. -/
noncomputable def orderMatrix (ρ : Space3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ n, ρ n * (n i * n j - if i = j then 1 / 3 else 0) ∂sphereMeasure 3

/-- A possible value of an order parameter: a symmetric traceless matrix. -/
structure IsOrderParameter (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  isSymm : B.IsSymm
  trace_eq_zero : B.trace = 0

/-- The integral `∫ e^{n·Bn} dn`. -/
noncomputable def momentIntegral (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ n, exp (quadraticForm B n) ∂sphereMeasure 3

/-- `log ⟨e^{n·Bn}⟩`, with the mean over the sphere. -/
noncomputable def logMoment (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  log (momentIntegral B / (4 * π))

/-- The density `∝ e^{n·Bn}`: the canonical distribution of one molecule in the mean field `B`. -/
noncomputable def boltzmann (B : Matrix (Fin 3) (Fin 3) ℝ) (n : Space3) : ℝ :=
  exp (quadraticForm B n) / momentIntegral B

/-- The function `Φ_J(B) = tr B²/(3J) - log ⟨e^{n·Bn}⟩` of the mean field `B`. -/
noncomputable def landau (J : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobeniusSq B / (3 * J) - logMoment B

/-- An equilibrium state: a minimizer of the free energy among all orientation densities. -/
structure IsMinimizer (J : ℝ) (ρ : Space3 → ℝ) : Prop where
  isDensity : IsOrientationDensity ρ
  le : ∀ σ, IsOrientationDensity σ → maierSaupe J ρ ≤ maierSaupe J σ

/-! ### The density `∝ e^{n·Bn}` -/

theorem integrable_exp_quadraticForm (B : Matrix (Fin 3) (Fin 3) ℝ) :
    Integrable (fun n => exp (quadraticForm B n)) (sphereMeasure 3) :=
  integrable_sphereMeasure_of_continuous (by fun_prop)

instance : NeZero (sphereMeasure 3) := by
  refine ⟨Measure.measure_univ_ne_zero.1 ?_⟩
  rw [sphereMeasure_three_univ]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem momentIntegral_pos (B : Matrix (Fin 3) (Fin 3) ℝ) : 0 < momentIntegral B :=
  integral_exp_pos (integrable_exp_quadraticForm B)

theorem momentIntegral_zero : momentIntegral 0 = 4 * π := by
  simp only [momentIntegral, quadraticForm_zero, exp_zero]
  rw [integral_const, sphereMeasure_three_real_univ, smul_eq_mul, mul_one]

theorem logMoment_zero : logMoment 0 = 0 := by
  rw [logMoment, momentIntegral_zero, div_self (by positivity), log_one]

theorem boltzmann_zero : boltzmann 0 = isotropic := by
  funext n
  rw [boltzmann, quadraticForm_zero, exp_zero, momentIntegral_zero, one_div, isotropic]

theorem boltzmann_pos (B : Matrix (Fin 3) (Fin 3) ℝ) (n : Space3) : 0 < boltzmann B n :=
  div_pos (exp_pos _) (momentIntegral_pos B)

/-- It is the canonical density of the library for the energy `-n·Bn` of one molecule at `T = 1`. -/
theorem boltzmann_eq_gibbsDensity (B : Matrix (Fin 3) (Fin 3) ℝ) :
    boltzmann B = gibbsDensity (sphereMeasure 3) (fun n => -quadraticForm B n) 1 := by
  funext n
  simp only [boltzmann, gibbsDensity, statePartitionFunction, momentIntegral, neg_mul_neg,
    one_mul]

theorem continuous_boltzmann (B : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (boltzmann B) := by
  unfold boltzmann
  fun_prop

theorem isOrientationDensity_boltzmann (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsOrientationDensity (boltzmann B) := by
  have hc := continuous_boltzmann B
  refine ⟨fun n => (boltzmann_pos B n).le, integrable_sphereMeasure_of_continuous hc, ?_,
    integrable_sphereMeasure_of_continuous (continuous_negMulLog.comp hc)⟩
  simp only [boltzmann, integral_div]
  exact div_self (momentIntegral_pos B).ne'

private theorem log_boltzmann (B : Matrix (Fin 3) (Fin 3) ℝ) (n : Space3) :
    log (boltzmann B n) = quadraticForm B n - log (momentIntegral B) := by
  rw [boltzmann, log_div (exp_ne_zero _) (momentIntegral_pos B).ne', log_exp]

/-! ### The order parameter -/

private theorem continuous_entry (i j : Fin 3) :
    Continuous fun n : Space3 => n i * n j - if i = j then (1 : ℝ) / 3 else 0 := by
  fun_prop

theorem isOrderParameter_orderMatrix (h : IsOrientationDensity ρ) :
    IsOrderParameter (orderMatrix ρ) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [orderMatrix, eq_comm (a := j)]
    exact integral_congr_ae (ae_of_all _ fun n => by simp only [mul_comm (n j)])
  · simp only [Matrix.trace, Matrix.diag_apply, orderMatrix, ite_true]
    rw [← integral_finsetSum _ fun i _ => h.integrable_mul (continuous_entry i i |>.congr
      fun n => by rw [ite_eq_left rfl])]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    simp only [dotProduct] at hn
    simp only [Pi.zero_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hn]
    norm_num

/-- `tr (B M) = ∫ ρ n·Bn` for a traceless matrix `B`. -/
private theorem sum_mul_orderMatrix (h : IsOrientationDensity ρ) (hB : B.trace = 0) :
    ∑ i, ∑ j, B i j * orderMatrix ρ i j = ∫ n, ρ n * quadraticForm B n ∂sphereMeasure 3 := by
  have hi : ∀ i j, Integrable (fun n => B i j * (ρ n * (n i * n j - if i = j then 1 / 3 else 0)))
      (sphereMeasure 3) :=
    fun i j => (h.integrable_mul (continuous_entry i j)).const_mul _
  simp only [orderMatrix, ← integral_const_mul]
  simp only [← integral_finsetSum _ fun j _ => hi _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at hB
  simp only [quadraticForm, Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
  linear_combination (-(ρ n) / 3) * hB

/-- The interaction energy is determined by the order parameter:
`∬ P₂(n·m) ρ(n) ρ(m) = (3/2) tr M²`. -/
theorem integral_legendreP2_eq (h : IsOrientationDensity ρ) :
    ∫ n, ∫ m, legendreP2 (n ⬝ᵥ m) * ρ n * ρ m ∂sphereMeasure 3 ∂sphereMeasure 3
      = 3 / 2 * frobeniusSq (orderMatrix ρ) := by
  set a : Fin 3 → Fin 3 → Space3 → ℝ := fun i j n => n i * n j - if i = j then 1 / 3 else 0
    with ha
  have hi : ∀ i j, Integrable (fun n => ρ n * a i j n) (sphereMeasure 3) :=
    fun i j => h.integrable_mul (continuous_entry i j)
  have hM : ∀ i j, orderMatrix ρ i j = ∫ n, ρ n * a i j n ∂sphereMeasure 3 := fun i j => rfl
  have hinner : ∀ᵐ n ∂sphereMeasure 3,
      ∫ m, legendreP2 (n ⬝ᵥ m) * ρ n * ρ m ∂sphereMeasure 3
        = 3 / 2 * ∑ i, ∑ j, orderMatrix ρ i j * (ρ n * a i j n) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h1 : ∀ᵐ m ∂sphereMeasure 3, legendreP2 (n ⬝ᵥ m) * ρ n * ρ m
        = 3 / 2 * ∑ i, ∑ j, (ρ m * a i j m) * (ρ n * a i j n) := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
      simp only [dotProduct, Fin.sum_univ_three] at hn hm
      simp only [legendreP2, dotProduct, a, Fin.sum_univ_three, Fin.reduceEq, ite_true,
        ite_false]
      linear_combination (ρ n * ρ m / 2) * hn + (ρ n * ρ m / 2) * hm
    have h2 : ∀ i j, Integrable (fun m => (ρ m * a i j m) * (ρ n * a i j n)) (sphereMeasure 3) :=
      fun i j => (hi i j).mul_const _
    rw [integral_congr_ae h1, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h2 i j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, ← hM]
  have h3 : ∀ i j, Integrable (fun n => orderMatrix ρ i j * (ρ n * a i j n)) (sphereMeasure 3) :=
    fun i j => (hi i j).const_mul _
  rw [integral_congr_ae hinner, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h3 i j, frobeniusSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h3 i j]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, ← hM, sq]

/-- `F_J[ρ] = ∫ ρ log (4πρ) - (3J/4) tr M²`. -/
theorem maierSaupe_eq_orderMatrix (J : ℝ) (h : IsOrientationDensity ρ) :
    maierSaupe J ρ = alignmentCost ρ - 3 * J / 4 * frobeniusSq (orderMatrix ρ) := by
  rw [maierSaupe, integral_legendreP2_eq h]
  ring

theorem orderMatrix_isotropic : orderMatrix isotropic = 0 := by
  funext i j
  have hu := isOrientationDensity_isotropic
  have h : ∫ n : Space3, n i * n j - (if i = j then (1 : ℝ) / 3 else 0) ∂sphereMeasure 3 = 0 := by
    rw [integral_sub (integrable_sphereMeasure_mul i j) (integrable_const _),
      integral_sphereMeasure_mul, integral_const, sphereMeasure_three_real_univ, smul_eq_mul]
    split_ifs <;> ring
  simp only [orderMatrix, isotropic, integral_const_mul, h, mul_zero, Matrix.zero_apply]

theorem maierSaupe_isotropic (J : ℝ) : maierSaupe J isotropic = 0 := by
  rw [maierSaupe_eq_orderMatrix J isOrientationDensity_isotropic, alignmentCost_isotropic,
    orderMatrix_isotropic, (frobeniusSq_eq_zero).2 rfl]
  ring

/-! ### The variational principle -/

private theorem relative_boltzmann (h : IsOrientationDensity ρ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    Integrable (fun n => ρ n * (log (ρ n) - log (boltzmann B n))) (sphereMeasure 3) ∧
      ∫ n, ρ n * (log (ρ n) - log (boltzmann B n)) ∂sphereMeasure 3
        = ∫ n, ρ n * log (ρ n) ∂sphereMeasure 3
          - ∫ n, ρ n * quadraticForm B n ∂sphereMeasure 3 + log (momentIntegral B) := by
  have h1 := h.integrable_mul_log
  have h2 := h.integrable_mul (continuous_quadraticForm B)
  have h3 := h.integrable.mul_const (log (momentIntegral B))
  have he : ∀ n, ρ n * (log (ρ n) - log (boltzmann B n))
      = ρ n * log (ρ n) - ρ n * quadraticForm B n + ρ n * log (momentIntegral B) :=
    fun n => by rw [log_boltzmann]; ring
  simp only [he]
  refine ⟨(h1.sub h2).add h3, ?_⟩
  have h4 := integral_add (h1.sub h2) h3
  simp only [Pi.sub_apply] at h4
  rw [h4, integral_sub h1 h2, integral_mul_const, h.integral_eq_one, one_mul]

/-- **The free energy as a relative entropy**: for every symmetric traceless `B`,
`F_J[ρ] = ∫ ρ log (ρ/ρ_B) + Φ_J(B) - tr (B - (3J/2) M)²/(3J)`. -/
theorem maierSaupe_eq_relative (hJ : J ≠ 0) (h : IsOrientationDensity ρ) (hB : B.trace = 0) :
    maierSaupe J ρ
      = (∫ n, ρ n * (log (ρ n) - log (boltzmann B n)) ∂sphereMeasure 3) + landau J B
        - frobeniusSq (B - (3 * J / 2) • orderMatrix ρ) / (3 * J) := by
  have hsq : frobeniusSq (B - (3 * J / 2) • orderMatrix ρ)
      = frobeniusSq B - 3 * J * (∑ i, ∑ j, B i j * orderMatrix ρ i j)
        + 9 * J ^ 2 / 4 * frobeniusSq (orderMatrix ρ) := by
    simp only [frobeniusSq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcost : alignmentCost ρ = ∫ n, ρ n * log (ρ n) ∂sphereMeasure 3 + log (4 * π) := by
    have h1 : ∀ n, ρ n * log (4 * π * ρ n) = ρ n * log (ρ n) + ρ n * log (4 * π) := by
      intro n
      rcases eq_or_ne (ρ n) 0 with h0 | h0
      · simp [h0]
      rw [log_mul (by positivity) h0]
      ring
    simp only [alignmentCost, h1]
    rw [integral_add h.integrable_mul_log (h.integrable.mul_const _), integral_mul_const,
      h.integral_eq_one, one_mul]
  rw [maierSaupe_eq_orderMatrix J h, (relative_boltzmann h B).2, hsq, sum_mul_orderMatrix h hB,
    hcost, landau, logMoment, log_div (momentIntegral_pos B).ne' (by positivity)]
  field_simp
  ring

private theorem relative_nonneg (h : IsOrientationDensity ρ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ ∫ n, ρ n * (log (ρ n) - log (boltzmann B n)) ∂sphereMeasure 3 :=
  relativeEntropy_nonneg h.nonneg (boltzmann_pos B) h.integrable
    (isOrientationDensity_boltzmann B).integrable h.integral_eq_one
    (isOrientationDensity_boltzmann B).integral_eq_one (relative_boltzmann h B).1

theorem IsOrderParameter.smul (h : IsOrderParameter B) (c : ℝ) : IsOrderParameter (c • B) :=
  ⟨h.isSymm.smul c, by rw [trace_smul, h.trace_eq_zero, smul_zero]⟩

theorem isOrderParameter_zero : IsOrderParameter 0 := ⟨Matrix.isSymm_zero, trace_zero _ _⟩

/-- The free energy of a state is at least `Φ_J` at `B = (3J/2) M`. -/
theorem landau_le_maierSaupe (hJ : J ≠ 0) (h : IsOrientationDensity ρ) :
    landau J ((3 * J / 2) • orderMatrix ρ) ≤ maierSaupe J ρ := by
  have hB := (isOrderParameter_orderMatrix h).smul (3 * J / 2)
  rw [maierSaupe_eq_relative hJ h hB.trace_eq_zero, sub_self, (frobeniusSq_eq_zero).2 rfl,
    zero_div, sub_zero]
  exact le_add_of_nonneg_left (relative_nonneg h _)

/-- The free energy of the density `ρ_B` falls below `Φ_J(B)` by the failure of
self-consistency. -/
theorem maierSaupe_boltzmann (hJ : J ≠ 0) (hB : B.trace = 0) :
    maierSaupe J (boltzmann B)
      = landau J B - frobeniusSq (B - (3 * J / 2) • orderMatrix (boltzmann B)) / (3 * J) := by
  rw [maierSaupe_eq_relative hJ (isOrientationDensity_boltzmann B) hB]
  simp

theorem maierSaupe_boltzmann_le (hJ : 0 < J) (hB : B.trace = 0) :
    maierSaupe J (boltzmann B) ≤ landau J B := by
  rw [maierSaupe_boltzmann hJ.ne' hB]
  exact sub_le_self _ (div_nonneg (frobeniusSq_nonneg _) (by positivity))

/-! ### Existence of minimizers -/

/-- `log ⟨e^{n·Bn}⟩` changes at most by the norm of the change of `B`. -/
theorem logMoment_le_add (B C : Matrix (Fin 3) (Fin 3) ℝ) :
    logMoment B ≤ logMoment C + √(frobeniusSq (B - C)) := by
  have h : momentIntegral B ≤ exp (√(frobeniusSq (B - C))) * momentIntegral C := by
    rw [momentIntegral, momentIntegral, ← integral_const_mul]
    refine integral_mono_ae (integrable_exp_quadraticForm B)
      ((integrable_exp_quadraticForm C).const_mul _) ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 := (le_abs_self _).trans (abs_quadraticForm_le (B - C) hn)
    rw [quadraticForm_sub] at h1
    linarith
  have hB := momentIntegral_pos B
  have hC := momentIntegral_pos C
  have h1 := log_le_log hB h
  rw [log_mul (exp_ne_zero _) hC.ne', log_exp] at h1
  rw [logMoment, logMoment, log_div hB.ne' (by positivity), log_div hC.ne' (by positivity)]
  linarith

theorem continuous_logMoment : Continuous logMoment := by
  refine continuous_iff_continuousAt.2 fun C => ?_
  have hd : Filter.Tendsto (fun B => √(frobeniusSq (B - C))) (nhds C) (nhds 0) := by
    have hc : Continuous fun B : Matrix (Fin 3) (Fin 3) ℝ => √(frobeniusSq (B - C)) := by
      unfold frobeniusSq
      simp only [Matrix.sub_apply]
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_id.matrix_elem i j).sub continuous_const).pow 2).sqrt
    have := hc.tendsto C
    rwa [sub_self, (frobeniusSq_eq_zero).2 rfl, sqrt_zero] at this
  have hsymm : ∀ B, √(frobeniusSq (C - B)) = √(frobeniusSq (B - C)) := fun B => by
    rw [← neg_sub, ← neg_one_smul ℝ (B - C), frobeniusSq_smul, neg_one_sq, one_mul]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun B => ?_) hd)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h1 := logMoment_le_add B C
  have h2 := logMoment_le_add C B
  rw [hsymm] at h2
  exact ⟨by linarith, by linarith⟩

theorem continuous_landau (J : ℝ) : Continuous (landau J) := by
  refine Continuous.sub (Continuous.div_const ?_ _) continuous_logMoment
  unfold frobeniusSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

/-- The order parameters of bounded norm form a compact set. -/
theorem isCompact_orderParameters (a b : ℝ) :
    IsCompact {B | IsOrderParameter B ∧ a ≤ frobeniusSq B ∧ frobeniusSq B ≤ b} := by
  have hsq : Continuous (frobeniusSq : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
    unfold frobeniusSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_id.matrix_elem i j).pow 2
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
      Set.Icc (-√b) (√b)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun B hB i _ j _ => ?_
  · have h : {B | IsOrderParameter B ∧ a ≤ frobeniusSq B ∧ frobeniusSq B ≤ b}
        = {B | B.transpose = B} ∩ {B | B.trace = 0}
          ∩ ({B | a ≤ frobeniusSq B} ∩ {B | frobeniusSq B ≤ b}) := by
      ext B
      exact ⟨fun h => ⟨⟨h.1.isSymm, h.1.trace_eq_zero⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩⟩
    rw [h]
    exact ((isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq continuous_id.matrix_trace continuous_const)).inter
      ((isClosed_le continuous_const hsq).inter (isClosed_le hsq continuous_const))
  · exact abs_le.1 ((abs_apply_le_sqrt_frobeniusSq B i j).trans (sqrt_le_sqrt hB.2.2))

/-- `Φ_J` has a minimum on the order parameters. -/
theorem exists_isMinimizer_landau (hJ : 0 < J) :
    ∃ B, IsOrderParameter B ∧ ∀ C, IsOrderParameter C → landau J B ≤ landau J C := by
  set K := {B | IsOrderParameter B ∧ 0 ≤ frobeniusSq B ∧ frobeniusSq B ≤ (3 * J) ^ 2}
  have h0 : (0 : Matrix (Fin 3) (Fin 3) ℝ) ∈ K :=
    ⟨isOrderParameter_zero, frobeniusSq_nonneg _, by
      rw [(frobeniusSq_eq_zero).2 rfl]; positivity⟩
  obtain ⟨B, hB, hmin⟩ := (isCompact_orderParameters 0 ((3 * J) ^ 2)).exists_isMinOn ⟨0, h0⟩
    (continuous_landau J).continuousOn
  refine ⟨B, hB.1, fun C hC => ?_⟩
  by_cases h : frobeniusSq C ≤ (3 * J) ^ 2
  · exact hmin ⟨hC, frobeniusSq_nonneg _, h⟩
  refine (hmin h0).trans ?_
  have h1 : landau J 0 = 0 := by
    rw [landau, logMoment_zero, (frobeniusSq_eq_zero).2 rfl, zero_div, sub_zero]
  have h2 : 3 * J ≤ √(frobeniusSq C) := le_sqrt_of_sq_le (not_le.1 h).le
  have h3 : logMoment C ≤ √(frobeniusSq C) := by
    simpa [logMoment_zero] using logMoment_le_add C 0
  have h4 : √(frobeniusSq C) ≤ frobeniusSq C / (3 * J) := by
    rw [le_div_iff₀ (by positivity)]
    calc √(frobeniusSq C) * (3 * J) ≤ √(frobeniusSq C) * √(frobeniusSq C) := by gcongr
      _ = frobeniusSq C := mul_self_sqrt (frobeniusSq_nonneg _)
  rw [h1, landau]
  linarith

/-- **A minimizer of `Φ_J` gives an equilibrium state**: the density `∝ e^{n·Bn}` minimizes `F_J`,
with the same value, and it is self-consistent, `B = (3J/2) M`. -/
theorem isMinimizer_boltzmann (hJ : 0 < J) (hB : IsOrderParameter B)
    (hmin : ∀ C, IsOrderParameter C → landau J B ≤ landau J C) :
    IsMinimizer J (boltzmann B) ∧ maierSaupe J (boltzmann B) = landau J B
      ∧ B = (3 * J / 2) • orderMatrix (boltzmann B) := by
  have hle : ∀ σ, IsOrientationDensity σ → landau J B ≤ maierSaupe J σ := fun σ hσ =>
    (hmin _ ((isOrderParameter_orderMatrix hσ).smul _)).trans (landau_le_maierSaupe hJ.ne' hσ)
  have hρ := isOrientationDensity_boltzmann B
  have heq := le_antisymm (maierSaupe_boltzmann_le hJ hB.trace_eq_zero) (hle _ hρ)
  refine ⟨⟨hρ, fun σ hσ => heq ▸ hle σ hσ⟩, heq, ?_⟩
  have h := maierSaupe_boltzmann hJ.ne' hB.trace_eq_zero
  rw [heq, eq_comm, sub_eq_self, div_eq_zero_iff] at h
  exact sub_eq_zero.1 ((frobeniusSq_eq_zero).1 (h.resolve_right (by positivity)))

/-- **Equilibrium states exist.** -/
theorem exists_isMinimizer (hJ : 0 < J) : ∃ ρ, IsMinimizer J ρ := by
  obtain ⟨B, hB, hmin⟩ := exists_isMinimizer_landau hJ
  exact ⟨_, (isMinimizer_boltzmann hJ hB hmin).1⟩

/-- **Every equilibrium state is self-consistent**: it is the density `∝ e^{n·Bn}` with
`B = (3J/2) M`, this `B` minimizes `Φ_J`, and `F_J[ρ] = Φ_J(B)`. -/
theorem IsMinimizer.ae_eq_boltzmann (hJ : 0 < J) (h : IsMinimizer J ρ) :
    ρ =ᵐ[sphereMeasure 3] boltzmann ((3 * J / 2) • orderMatrix ρ)
      ∧ (∀ C, IsOrderParameter C → landau J ((3 * J / 2) • orderMatrix ρ) ≤ landau J C)
      ∧ maierSaupe J ρ = landau J ((3 * J / 2) • orderMatrix ρ) := by
  set B := (3 * J / 2) • orderMatrix ρ with hBdef
  have hB : IsOrderParameter B := (isOrderParameter_orderMatrix h.isDensity).smul _
  have hle : ∀ C, IsOrderParameter C → maierSaupe J ρ ≤ landau J C := fun C hC =>
    (h.le _ (isOrientationDensity_boltzmann C)).trans
      (maierSaupe_boltzmann_le hJ hC.trace_eq_zero)
  have hge := landau_le_maierSaupe hJ.ne' h.isDensity
  have heq := le_antisymm (hle B hB) hge
  refine ⟨?_, fun C hC => heq ▸ hle C hC, heq⟩
  have hrel := maierSaupe_eq_relative hJ.ne' h.isDensity hB.trace_eq_zero
  rw [← hBdef, sub_self, (frobeniusSq_eq_zero).2 rfl, zero_div, sub_zero, heq,
    right_eq_add] at hrel
  have hρB := isOrientationDensity_boltzmann B
  exact ae_eq_of_relativeEntropy_eq_zero h.isDensity.nonneg (boltzmann_pos B)
    h.isDensity.integrable hρB.integrable h.isDensity.integral_eq_one hρB.integral_eq_one
    (relative_boltzmann h.isDensity B).1 hrel

end PhysicsMath.SoftMatter.LiquidCrystals
