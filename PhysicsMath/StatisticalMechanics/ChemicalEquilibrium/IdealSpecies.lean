module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# A species of particles in the grand canonical ensemble

A classical gas of particles of mass `M` without interaction, with the internal energy `ε₀` and `g`
internal states each, exchanges energy and particles with a reservoir. A microstate is the number
`N` of particles together with a point of the phase space of `N` particles; the internal states are
counted by the factor `g ^ N` of the reference measure. The canonical density of `H - μ N` is a
maximum entropy state, `a = g V e^{(μ - ε₀)/T}/λ³` is the mean number of particles, and the
number of particles has Poisson's distribution. So the density is exactly
`n = g λ⁻³ e^{(μ - ε₀)/T}`.

Units with `k_B = 1`, `β = 1/T`.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).

## Inputs
Gases without interaction, the reference measure `dq dp/(N! h^{3N})` of `ClassicalGas.lean`, the
internal energy `ε₀` and the number `g` of internal states that are counted.

## Main definitions
- `speciesMeasure`, `speciesEnergy`, `speciesNumber`
- `speciesActivity`: `a = g V e^{β (μ - ε₀)}/λ³`
- `speciesDensity`: the grand canonical density

## Main results
- `isGibbsIntegrable_species`: `Ξ = exp a`
- `isEquilibrium_species`
- `numberProbability_species`: `p_N = e^{-a} a^N/N!`
- `meanNumber_species`: `⟨N⟩ = a`

## Not covered
Quantum statistics (`IdealGases/Fermions.lean`, `Bosons.lean`), interactions, excited states.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §35, §102
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.StatisticalMechanics.GrandCanonical
  PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

/-- The microstates: a number `N` of particles, and positions and momenta of `N` particles. -/
abbrev SpeciesState : Type :=
  Σ N : ℕ, Coordinates N × Coordinates N

variable {M h β ε₀ μ g : ℝ} {Λ : Set (Fin 3 → ℝ)}

/-- The reference measure: `g ^ N` times `dq dp/(N! h^{3N})` on the sector of `N` particles. -/
noncomputable def speciesMeasure (g h : ℝ) (Λ : Set (Fin 3 → ℝ)) : Measure SpeciesState :=
  Measure.sum fun N => (ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)

/-- The energy: kinetic energy, and `ε₀` for each particle. -/
noncomputable def speciesEnergy (M ε₀ : ℝ) (x : SpeciesState) : ℝ :=
  gasEnergy M x.2 + x.1 * ε₀

/-- The number of particles. -/
def speciesNumber (x : SpeciesState) : ℝ := x.1

/-- The canonical density of `H - μ N`: the grand canonical state. -/
noncomputable def speciesDensity (M h β ε₀ μ g : ℝ) (Λ : Set (Fin 3 → ℝ)) : SpeciesState → ℝ :=
  gibbsDensity (speciesMeasure g h Λ) (grandEnergy (speciesEnergy M ε₀) speciesNumber μ) β

/-- `a = g V e^{β (μ - ε₀)}/λ³`, the mean number of particles. -/
noncomputable def speciesActivity (M h β ε₀ μ g V : ℝ) : ℝ :=
  g * V * exp (β * (μ - ε₀)) / thermalWavelength M h β ^ 3

private theorem measurable_species {f : SpeciesState → ℝ}
    (hf : ∀ N, Measurable fun x => f ⟨N, x⟩) : Measurable f := by
  intro s hs
  change MeasurableSet[⨅ N, MeasurableSpace.map (Sigma.mk N) inferInstance] (f ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  exact fun N => hf N hs

private theorem integrable_sector {f : SpeciesState → ℝ} (hg : 0 ≤ g) (hfm : Measurable f)
    (N : ℕ) (hf : Integrable (fun x => f ⟨N, x⟩) (gasMeasure N h Λ)) :
    Integrable f ((ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)) ∧
      ∫ x, f x ∂(ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)
        = g ^ N * ∫ x, f ⟨N, x⟩ ∂gasMeasure N h Λ := by
  have hm : Measurable (Sigma.mk N : _ → SpeciesState) := fun s hs =>
    (MeasurableSpace.measurableSet_iInf.1 hs) N
  refine ⟨(integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable).2
    (hf.smul_measure ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hg N), smul_eq_mul]

/-- A function whose sectors have integrals of the absolute value with a finite sum is integrable,
and its integral is the sum over the sectors. -/
private theorem integrable_species {f : SpeciesState → ℝ} (hg : 0 ≤ g) (hfm : Measurable f)
    (hf : ∀ N, Integrable (fun x => f ⟨N, x⟩) (gasMeasure N h Λ)) {b : ℕ → ℝ} (hb : Summable b)
    (hle : ∀ N, g ^ N * ∫ x, |f ⟨N, x⟩| ∂gasMeasure N h Λ ≤ b N) :
    Integrable f (speciesMeasure g h Λ) ∧
      HasSum (fun N => g ^ N * ∫ x, f ⟨N, x⟩ ∂gasMeasure N h Λ)
        (∫ x, f x ∂speciesMeasure g h Λ) := by
  have h1 := fun N => integrable_sector hg hfm N (hf N)
  have h2 : ∀ N, ∫ x, ‖f x‖ ∂(ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)
      = g ^ N * ∫ x, |f ⟨N, x⟩| ∂gasMeasure N h Λ := fun N =>
    (integrable_sector (f := fun x => ‖f x‖) hg hfm.norm N (hf N).norm).2
  have hint : Integrable f (speciesMeasure g h Λ) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    have hsum : Summable fun N => g ^ N * ∫ x, |f ⟨N, x⟩| ∂gasMeasure N h Λ :=
      hb.of_nonneg_of_le
        (fun N => mul_nonneg (pow_nonneg hg N) (integral_nonneg fun _ => abs_nonneg _)) hle
    rw [hasFiniteIntegral_iff_eNorm, speciesMeasure, lintegral_sum_measure]
    have h3 : ∀ N, ∫⁻ x, ‖f x‖ₑ ∂(ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)
        = ENNReal.ofReal (g ^ N * ∫ x, |f ⟨N, x⟩| ∂gasMeasure N h Λ) := fun N => by
      rw [← h2 N, ofReal_integral_norm_eq_lintegral_eNorm (h1 N).1]
    simp only [h3]
    exact hsum.tsum_ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h4 := hasSum_integral_measure (μ := fun N =>
    (ENNReal.ofReal (g ^ N) • gasMeasure N h Λ).map (Sigma.mk N)) (f := f) hint
  simp only [(h1 _).2] at h4
  exact h4

private theorem neZero_of_statePartitionFunction_pos {Ω : Type*} [MeasurableSpace Ω]
    {m : Measure Ω} {H : Ω → ℝ} {β : ℝ} (h : 0 < statePartitionFunction m H β) : NeZero m :=
  ⟨fun hm => by simp [statePartitionFunction, hm] at h⟩

private theorem weight_eq (M β ε₀ μ : ℝ) (N : ℕ) (x : Coordinates N × Coordinates N) :
    exp (-β * grandEnergy (speciesEnergy M ε₀) speciesNumber μ ⟨N, x⟩)
      = exp (β * (μ - ε₀)) ^ N * exp (-β * gasEnergy M x) := by
  rw [← exp_natCast_mul, ← exp_add]
  simp only [grandEnergy, speciesEnergy, speciesNumber]
  congr 1
  ring

private theorem measurable_gasEnergy' (M : ℝ) (N : ℕ) :
    Measurable fun x : Coordinates N × Coordinates N => gasEnergy M x := by
  unfold gasEnergy
  fun_prop

private theorem measurable_grandEnergy_species (M ε₀ μ : ℝ) :
    Measurable (grandEnergy (speciesEnergy M ε₀) speciesNumber μ) := by
  refine measurable_species fun N => ?_
  simp only [grandEnergy, speciesEnergy, speciesNumber]
  exact ((measurable_gasEnergy' M N).add_const _).sub_const _

variable (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hg : 0 < g) (hV : volume Λ ≠ 0)
  (hΛ : volume Λ ≠ ⊤)

include hM hh hβ hV hΛ in
private theorem neZero_gas (N : ℕ) : NeZero (gasMeasure N h Λ) := by
  refine neZero_of_statePartitionFunction_pos (H := gasEnergy M) (β := β) ?_
  rw [← classicalPartitionFunction, classicalPartitionFunction_eq hM hh hβ hΛ]
  have := thermalWavelength_pos hM hh hβ
  have : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  positivity

include hM hh hβ hg hΛ in
/-- The integrals of the weight over the sectors, and their sum. -/
private theorem weight_sector (N : ℕ) :
    g ^ N * ∫ x, exp (-β * grandEnergy (speciesEnergy M ε₀) speciesNumber μ ⟨N, x⟩)
        ∂gasMeasure N h Λ
      = speciesActivity M h β ε₀ μ g (volume.real Λ) ^ N / N.factorial := by
  have hZ := classicalPartitionFunction_eq (N := N) hM hh hβ hΛ
  rw [classicalPartitionFunction, statePartitionFunction] at hZ
  simp only [weight_eq]
  have hl := (thermalWavelength_pos hM hh hβ).ne'
  rw [integral_const_mul, hZ, speciesActivity, div_pow, mul_pow, mul_pow, ← pow_mul]
  field_simp

include hM hh hβ hg hV hΛ in
/-- The grand canonical state exists, and **the partition function is `Ξ = exp a`** with
`a = g V e^{β (μ - ε₀)}/λ³`. -/
theorem isGibbsIntegrable_species :
    IsGibbsIntegrable (speciesMeasure g h Λ)
        (grandEnergy (speciesEnergy M ε₀) speciesNumber μ) β ∧
      statePartitionFunction (speciesMeasure g h Λ)
          (grandEnergy (speciesEnergy M ε₀) speciesNumber μ) β
        = exp (speciesActivity M h β ε₀ μ g (volume.real Λ)) := by
  set H := grandEnergy (speciesEnergy M ε₀) speciesNumber μ with hH
  set a := speciesActivity M h β ε₀ μ g (volume.real Λ) with ha
  have ha0 : 0 ≤ a := by
    have := thermalWavelength_pos hM hh hβ
    have : 0 ≤ volume.real Λ := measureReal_nonneg
    rw [ha, speciesActivity]
    positivity
  have hHm : Measurable H := measurable_grandEnergy_species M ε₀ μ
  have hwm : Measurable fun x => exp (-β * H x) := (hHm.const_mul _).exp
  -- integrability in each sector
  have hgas := fun N => isGibbsIntegrable_classicalGas (N := N) hM hh hβ hV hΛ
  have hw : ∀ N, Integrable (fun x => exp (-β * H ⟨N, x⟩)) (gasMeasure N h Λ) := fun N => by
    simp only [hH, weight_eq]
    exact (hgas N).integrable_weight.const_mul _
  have hexp := integrable_species (f := fun x => exp (-β * H x)) hg.le hwm hw
    (Real.summable_pow_div_factorial a) fun N => by
      simp only [abs_exp]
      exact (weight_sector hM hh hβ hg hΛ N).le
  have hsum : HasSum (fun N => a ^ N / N.factorial) (∫ x, exp (-β * H x) ∂speciesMeasure g h Λ) :=
    hexp.2.congr_fun fun N => (weight_sector hM hh hβ hg hΛ N).symm
  have hZ : statePartitionFunction (speciesMeasure g h Λ) H β = exp a := by
    rw [statePartitionFunction, ← hsum.tsum_eq, Real.exp_eq_exp_ℝ,
      NormedSpace.exp_eq_tsum_div]
  refine ⟨⟨hexp.1, ?_⟩, hZ⟩
  -- the mean energy
  set C := 3 / 2 * β⁻¹ + |ε₀ - μ| with hC
  have hEsec : ∀ N : ℕ, Integrable (fun x => exp (-β * H ⟨N, x⟩) * H ⟨N, x⟩) (gasMeasure N h Λ)
      ∧ g ^ N * ∫ x, |exp (-β * H ⟨N, x⟩) * H ⟨N, x⟩| ∂gasMeasure N h Λ
        ≤ C * (N * (a ^ N / N.factorial)) := by
    intro N
    have h1 : Integrable (fun x => exp (-β * gasEnergy M x) * gasEnergy M x)
        (gasMeasure N h Λ) := (hgas N).integrable_energy
    have h2 := (hgas N).integrable_weight
    have hHx : ∀ x : Coordinates N × Coordinates N,
        H ⟨N, x⟩ = gasEnergy M x + N * (ε₀ - μ) := fun x => by
      simp only [hH, grandEnergy, speciesEnergy, speciesNumber]
      ring
    have hk : ∀ x : Coordinates N × Coordinates N, 0 ≤ gasEnergy M x := fun x =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hf : Integrable (fun x => exp (-β * H ⟨N, x⟩) * H ⟨N, x⟩) (gasMeasure N h Λ) := by
      refine ((h1.const_mul (exp (β * (μ - ε₀)) ^ N)).add
        (h2.const_mul (exp (β * (μ - ε₀)) ^ N * (N * (ε₀ - μ))))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, hH, weight_eq]
      rw [← hH, hHx]
      ring
    refine ⟨hf, ?_⟩
    have hU : ∫ x, exp (-β * gasEnergy M x) * gasEnergy M x ∂gasMeasure N h Λ
        = 3 / 2 * N * β⁻¹ * ∫ x, exp (-β * gasEnergy M x) ∂gasMeasure N h Λ := by
      have hm := meanEnergy_classicalGas (N := N) hM hh hβ hV hΛ
      have := neZero_gas (N := N) hM hh hβ hV hΛ
      have hZpos := statePartitionFunction_pos (hgas N)
      have he : expectation (gasMeasure N h Λ) (gasDensity N M h β Λ) (gasEnergy M)
          = (∫ x, exp (-β * gasEnergy M x) * gasEnergy M x ∂gasMeasure N h Λ)
            / statePartitionFunction (gasMeasure N h Λ) (gasEnergy M) β := by
        rw [expectation, ← integral_div]
        exact integral_congr_ae (ae_of_all _ fun x => by
          simp only [gasDensity, gibbsDensity]
          ring)
      rw [he, div_eq_iff hZpos.ne', statePartitionFunction] at hm
      exact hm
    have hb : ∫ x, |exp (-β * H ⟨N, x⟩) * H ⟨N, x⟩| ∂gasMeasure N h Λ
        ≤ N * C * ∫ x, exp (-β * H ⟨N, x⟩) ∂gasMeasure N h Λ := by
      have hr : Integrable (fun x => exp (β * (μ - ε₀)) ^ N
          * (exp (-β * gasEnergy M x) * gasEnergy M x
            + N * |ε₀ - μ| * exp (-β * gasEnergy M x))) (gasMeasure N h Λ) :=
        (h1.add (h2.const_mul _)).const_mul _
      refine (integral_mono hf.abs hr fun x => ?_).trans_eq ?_
      · simp only [hH, weight_eq]
        rw [← hH, hHx, abs_mul, abs_of_pos (by positivity), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm (N * |ε₀ - μ|), ← mul_add]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) (exp_pos _).le
        rw [abs_of_nonneg (hk x), abs_mul, Nat.abs_cast]
      · simp only [hH, weight_eq]
        rw [integral_const_mul, integral_const_mul, integral_add h1 (h2.const_mul _),
          integral_const_mul, hU, hC]
        ring
    calc g ^ N * ∫ x, |exp (-β * H ⟨N, x⟩) * H ⟨N, x⟩| ∂gasMeasure N h Λ
        ≤ g ^ N * (N * C * ∫ x, exp (-β * H ⟨N, x⟩) ∂gasMeasure N h Λ) :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg hg.le N)
      _ = N * C * (g ^ N * ∫ x, exp (-β * H ⟨N, x⟩) ∂gasMeasure N h Λ) := by ring
      _ = C * (N * (a ^ N / N.factorial)) := by
          rw [weight_sector hM hh hβ hg hΛ N]
          ring
  have hsumN : Summable fun N : ℕ => (N : ℝ) * (a ^ N / N.factorial) := by
    refine (summable_nat_add_iff 1).1 (((Real.summable_pow_div_factorial a).mul_left a).congr
      fun n => ?_)
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  exact (integrable_species (f := fun x => exp (-β * H x) * H x) hg.le (hwm.mul hHm)
    (fun N => (hEsec N).1) (hsumN.mul_left C) fun N => (hEsec N).2).1

include hM hh hβ hg hV hΛ in
private theorem neZero_species : NeZero (speciesMeasure g h Λ) := by
  refine neZero_of_statePartitionFunction_pos
    (H := grandEnergy (speciesEnergy M 0) speciesNumber 0) (β := β) ?_
  rw [(isGibbsIntegrable_species hM hh hβ hg hV hΛ).2]
  exact exp_pos _

include hM hh hβ hg hV hΛ in
/-- **The grand canonical density is an equilibrium state.** -/
theorem isEquilibrium_species :
    IsEquilibrium (speciesMeasure g h Λ) (grandEnergy (speciesEnergy M ε₀) speciesNumber μ)
      (expectation (speciesMeasure g h Λ) (speciesDensity M h β ε₀ μ g Λ)
        (grandEnergy (speciesEnergy M ε₀) speciesNumber μ))
      (speciesDensity M h β ε₀ μ g Λ) := by
  have := neZero_species hM hh hβ hg hV hΛ
  exact isEquilibrium_gibbsDensity (isGibbsIntegrable_species hM hh hβ hg hV hΛ).1

include hM hh hβ hg hV hΛ in
/-- The density in the sector of `N` particles integrates to `e^{-a} a^N/N!`: **the number of
particles has Poisson's distribution**. -/
theorem numberProbability_species (N : ℕ) :
    g ^ N * ∫ x, speciesDensity M h β ε₀ μ g Λ ⟨N, x⟩ ∂gasMeasure N h Λ
      = exp (-speciesActivity M h β ε₀ μ g (volume.real Λ))
        * (speciesActivity M h β ε₀ μ g (volume.real Λ) ^ N / N.factorial) := by
  simp only [speciesDensity, gibbsDensity,
    (isGibbsIntegrable_species hM hh hβ hg hV hΛ).2]
  rw [integral_div, mul_div_assoc', weight_sector hM hh hβ hg hΛ N, exp_neg, div_eq_inv_mul]

include hM hh hβ hg hV hΛ in
/-- **The mean number of particles** is `⟨N⟩ = a = g V e^{β (μ - ε₀)}/λ³`: the density is
`n = g λ⁻³ e^{(μ - ε₀)/T}`. -/
theorem meanNumber_species :
    expectation (speciesMeasure g h Λ) (speciesDensity M h β ε₀ μ g Λ) speciesNumber
      = speciesActivity M h β ε₀ μ g (volume.real Λ) := by
  set a := speciesActivity M h β ε₀ μ g (volume.real Λ) with ha
  have hgib := (isGibbsIntegrable_species (ε₀ := ε₀) (μ := μ) hM hh hβ hg hV hΛ).1
  have := neZero_species hM hh hβ hg hV hΛ
  have hρm : Measurable (speciesDensity M h β ε₀ μ g Λ) := by
    unfold speciesDensity gibbsDensity
    exact ((measurable_grandEnergy_species M ε₀ μ).const_mul _).exp.div_const _
  have hNm : Measurable speciesNumber :=
    measurable_species fun N => by
      simp only [speciesNumber]
      exact measurable_const
  have hsec : ∀ N : ℕ, Integrable (fun x => speciesDensity M h β ε₀ μ g Λ ⟨N, x⟩)
      (gasMeasure N h Λ) := fun N => by
    simp only [speciesDensity, gibbsDensity, weight_eq]
    exact ((isGibbsIntegrable_classicalGas (N := N) hM hh hβ hV hΛ).integrable_weight.const_mul
      _).div_const _
  have hval : ∀ N : ℕ, g ^ N * ∫ x, speciesDensity M h β ε₀ μ g Λ ⟨N, x⟩ * N ∂gasMeasure N h Λ
      = exp (-a) * (N * (a ^ N / N.factorial)) := fun N => by
    rw [integral_mul_const, ← mul_assoc, numberProbability_species hM hh hβ hg hV hΛ N, ← ha]
    ring
  have hnonneg : ∀ x, 0 ≤ speciesDensity M h β ε₀ μ g Λ x * speciesNumber x := fun x =>
    mul_nonneg (gibbsDensity_pos hgib x).le (Nat.cast_nonneg _)
  have hsum : HasSum (fun N : ℕ => exp (-a) * (N * (a ^ N / N.factorial))) (exp (-a) * (a * exp a))
      := by
    refine HasSum.mul_left _ ((hasSum_nat_add_iff' 1).1 ?_)
    have h1 : HasSum (fun n : ℕ => a ^ n / n.factorial) (exp a) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp a
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (h1.mul_left a).congr_fun fun n => ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have h := (integrable_species (f := fun x => speciesDensity M h β ε₀ μ g Λ x * speciesNumber x)
    hg.le (hρm.mul hNm) (fun N => (hsec N).mul_const (N : ℝ)) hsum.summable fun N => by
      refine le_of_eq (Eq.trans ?_ (hval N))
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hnonneg _)))).2
  have h2 := (h.congr_fun fun N => (hval N).symm).unique hsum
  rw [expectation, h2, mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end PhysicsMath.StatisticalMechanics.ChemicalEquilibrium
