module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas
public import PhysicsMath.Thermodynamics.StateFunctions.IdealGas
public import PhysicsMath.Thermodynamics.StateFunctions.Radiation

/-!
# Thermodynamics of the classical ideal gas

The partition function `Z = V^N/(N! λ^{3N})` of the classical ideal gas (`ClassicalGas.lean`), as a
function of temperature `T > 0` and volume `V > 0`, gives a thermodynamic system. This derives the
equation of state that `Thermodynamics/StateFunctions/IdealGas.lean` assumes, with `n R = N`
(units with `k_B = 1`).

## Physical assumptions
- Those of `ClassicalGas.lean`.
- The pressure is `p = T ∂ log Z/∂V`.

## Main results
- `gasLogPartition_eq`: `log Z` above is that of the gas in a region of volume `V`
- `gasPressure_eq`: `p V = N T`
- `hasDerivAt_temperature_mul_gasLogPartition`: the entropy `S = U/T + log Z` is `-∂F/∂T`
- `isFundamentalRelation_classicalGas`: `dU = T dS - p dV`
- `classicalGas_equationOfState`, `classicalGas_heatCapacity_sub`: `p V = N T`, `C_p - C_V = N`
- `tendsto_entropy_per_particle`: the **Sackur–Tetrode formula**
  `S/N → log (v/λ³) + 5/2` for `N → ∞` at fixed volume per particle `v`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §42
-/

@[expose] public section

open Real MeasureTheory Filter Asymptotics
  PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.Thermodynamics.StateFunctions
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

open Mathematics

variable {N : ℕ} {M h β T V : ℝ} {Λ : Set (Fin 3 → ℝ)}

/-- `log Z` of the gas of `N` particles in the volume `V` at temperature `T`. -/
noncomputable def gasLogPartition (N : ℕ) (M h T V : ℝ) : ℝ :=
  log (V ^ N / (N.factorial * thermalWavelength M h T⁻¹ ^ (3 * N)))

/-- The pressure `p = T ∂ log Z/∂V`. -/
noncomputable def gasPressure (N : ℕ) (M h T V : ℝ) : ℝ :=
  T * deriv (gasLogPartition N M h T) V

/-- The internal energy `U = (3/2) N T`. -/
noncomputable def gasInternalEnergy (N : ℕ) (T : ℝ) : ℝ :=
  3 / 2 * N * T

/-- The entropy `S = U/T + log Z`. -/
noncomputable def gasEntropy (N : ℕ) (M h T V : ℝ) : ℝ :=
  3 / 2 * N + gasLogPartition N M h T V

/-- `gasLogPartition` is `log Z` of the gas in a region `Λ`, with `V` the volume of `Λ`. -/
theorem gasLogPartition_eq (hM : 0 < M) (hh : 0 < h) (hT : 0 < T) (hΛ : volume Λ ≠ ⊤) :
    log (classicalPartitionFunction N M h T⁻¹ Λ) = gasLogPartition N M h T (volume.real Λ) := by
  rw [classicalPartitionFunction_eq hM hh (inv_pos.mpr hT) hΛ, gasLogPartition]

/-- `gasEntropy` is the entropy of the canonical density of the gas, and `gasInternalEnergy` its
mean energy. -/
theorem stateEntropy_gasDensity (hM : 0 < M) (hh : 0 < h) (hT : 0 < T) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    stateEntropy (gasMeasure N h Λ) (gasDensity N M h T⁻¹ Λ)
        = gasEntropy N M h T (volume.real Λ) ∧
      expectation (gasMeasure N h Λ) (gasDensity N M h T⁻¹ Λ) (gasEnergy M)
        = gasInternalEnergy N T := by
  refine ⟨entropy_classicalGas hM hh (inv_pos.mpr hT) hV hΛ, ?_⟩
  rw [meanEnergy_classicalGas hM hh (inv_pos.mpr hT) hV hΛ, inv_inv, gasInternalEnergy]

/-- `log Z = N log V + (3N/2) log T + const`. -/
theorem gasLogPartition_expand (hM : 0 < M) (hh : 0 < h) (hT : 0 < T) (hV : 0 < V) :
    gasLogPartition N M h T V
      = N * log V + 3 / 2 * N * log T
        + (3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial) := by
  have hl : log (thermalWavelength M h T⁻¹) = log h - (log (2 * π * M) + log T) / 2 := by
    have h1 : 0 < 2 * π * M * T := by positivity
    rw [thermalWavelength, div_inv_eq_mul, log_div hh.ne' (sqrt_pos.mpr h1).ne', log_sqrt h1.le,
      log_mul (by positivity) hT.ne']
  have hlpos := thermalWavelength_pos hM hh (inv_pos.mpr hT)
  have hf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [gasLogPartition, log_div (pow_ne_zero _ hV.ne') (mul_ne_zero hf (pow_ne_zero _ hlpos.ne')),
    log_mul hf (pow_ne_zero _ hlpos.ne'), log_pow, log_pow, hl]
  push_cast
  ring

/-- **The equation of state of the ideal gas**: `p V = N T`. -/
theorem gasPressure_eq (hM : 0 < M) (hh : 0 < h) (hT : 0 < T) (hV : 0 < V) :
    gasPressure N M h T V * V = N * T := by
  have heq : gasLogPartition N M h T
      =ᶠ[𝓝 V] fun W => N * log W + 3 / 2 * N * log T
        + (3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial) := by
    filter_upwards [Ioi_mem_nhds hV] with W hW using gasLogPartition_expand hM hh hT hW
  have hd := (((hasDerivAt_log hV.ne').const_mul (N : ℝ)).add_const
    (3 / 2 * N * log T)).add_const
    (3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial)
  rw [gasPressure, heq.deriv_eq, hd.deriv]
  field_simp

/-- **The entropy is `-∂F/∂T`** for the free energy `F = -T log Z`. -/
theorem hasDerivAt_temperature_mul_gasLogPartition (hM : 0 < M) (hh : 0 < h) (hT : 0 < T)
    (hV : 0 < V) :
    HasDerivAt (fun τ => τ * gasLogPartition N M h τ V) (gasEntropy N M h T V) T := by
  have heq : (fun τ => τ * gasLogPartition N M h τ V)
      =ᶠ[𝓝 T] fun τ => τ * (N * log V + 3 / 2 * N * log τ
        + (3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial)) := by
    filter_upwards [Ioi_mem_nhds hT] with τ hτ
    rw [gasLogPartition_expand hM hh hτ hV]
  have hd := (hasDerivAt_id T).mul ((((hasDerivAt_log hT.ne').const_mul
    (3 / 2 * (N : ℝ))).const_add (N * log V)).add_const
    (3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [gasEntropy, gasLogPartition_expand hM hh hT hV]
  simp only [id_eq]
  have := hT.ne'
  field_simp
  ring

/-- **The classical ideal gas is a thermodynamic system** on the states `T, V > 0`: temperature,
pressure, volume, entropy and internal energy satisfy `dU = T dS - p dV`. -/
theorem isFundamentalRelation_classicalGas (N : ℕ) (hM : 0 < M) (hh : 0 < h) :
    IsFundamentalRelation positiveQuadrant Prod.fst (fun x => gasPressure N M h x.1 x.2) Prod.snd
      (fun x => gasEntropy N M h x.1 x.2) (fun x => gasInternalEnergy N x.1) := by
  set C := 3 / 2 * N * log (2 * π * M) - 3 * N * log h - log N.factorial with hC
  have hp : Set.EqOn (fun x : ℝ × ℝ => gasPressure N M h x.1 x.2) (fun x => N * x.1 * x.2⁻¹)
      positiveQuadrant := fun x hx => by
    have h1 := gasPressure_eq (N := N) hM hh hx.1 hx.2
    have h2 : (0 : ℝ) < x.2 := hx.2
    simp only
    rw [← h1, mul_inv_cancel_right₀ h2.ne']
  have hS : Set.EqOn (fun x : ℝ × ℝ => gasEntropy N M h x.1 x.2)
      (fun x => 3 / 2 * N + (N * log x.2 + 3 / 2 * N * log x.1 + C)) positiveQuadrant :=
    fun x hx => by simp only [gasEntropy, gasLogPartition_expand hM hh hx.1 hx.2, ← hC]
  have hfst : ∀ x ∈ positiveQuadrant, x.1 ≠ 0 := fun x hx => ne_of_gt hx.1
  have hsnd : ∀ x ∈ positiveQuadrant, x.2 ≠ 0 := fun x hx => ne_of_gt hx.2
  refine ⟨isOpen_positiveQuadrant, contDiffOn_fst, ?_, contDiffOn_snd, ?_, fun x hx => ?_⟩
  · exact ((contDiffOn_const.mul contDiffOn_fst).mul (contDiffOn_snd.inv hsnd)).congr hp
  · exact (contDiffOn_const.add (((contDiffOn_const.mul (contDiffOn_snd.log hsnd)).add
      (contDiffOn_const.mul (contDiffOn_fst.log hfst))).add contDiffOn_const)).congr hS
  · have hmem := isOpen_positiveQuadrant.mem_nhds hx
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).log (hsnd x hx)
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).log (hfst x hx)
    have hd := (((h1.const_mul (N : ℝ)).add (h2.const_mul (3 / 2 * (N : ℝ)))).add_const C).const_add
      (3 / 2 * (N : ℝ))
    have hdS := hd.congr_of_eventuallyEq (f₁ := fun y => gasEntropy N M h y.1 y.2)
      (Filter.eventuallyEq_of_mem hmem hS)
    have hU := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul (3 / 2 * (N : ℝ))
    refine hU.congr_fderiv ?_
    have hpx : gasPressure N M h x.1 x.2 = N * x.1 * x.2⁻¹ := hp hx
    rw [hdS.fderiv, hpx, fderiv_snd]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have := hfst x hx
    have := hsnd x hx
    field_simp
    ring

/-- The equation of state in the form that `StateFunctions/IdealGas.lean` assumes, with
`n R = N`. -/
theorem classicalGas_equationOfState (N : ℕ) (hM : 0 < M) (hh : 0 < h) :
    ∀ x ∈ positiveQuadrant, gasPressure N M h x.1 x.2 * x.2 = (N : ℝ) * 1 * x.1 := fun x hx => by
  rw [mul_one]
  exact gasPressure_eq hM hh hx.1 hx.2

/-- `C_p - C_V = N` for the classical ideal gas of `N > 0` particles. -/
theorem classicalGas_heatCapacity_sub (hN : N ≠ 0) (hM : 0 < M) (hh : 0 < h) {x : ℝ × ℝ}
    (hx : x ∈ positiveQuadrant) :
    heatCapacity Prod.fst (fun y => gasEntropy N M h y.1 y.2)
        (fun y => gasPressure N M h y.1 y.2) x
      - heatCapacity Prod.fst (fun y => gasEntropy N M h y.1 y.2) Prod.snd x = N := by
  have hTV : jacobian Prod.fst Prod.snd x = 1 := by
    simp [jacobian, fstDeriv, sndDeriv, fderiv_fst, fderiv_snd]
  have h := (isFundamentalRelation_classicalGas N hM hh).heatCapacity_sub_idealGas
    (classicalGas_equationOfState N hM hh) hx (by rw [hTV]; exact one_ne_zero)
    (by simpa using hN) (ne_of_gt hx.1)
  simpa using h

private theorem tendsto_log_factorial :
    Tendsto (fun n : ℕ => (log n.factorial - n * log n + n) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) :=
    ((Stirling.tendsto_stirlingSeq_sqrt_pi.log
      (sqrt_pos.mpr pi_pos).ne').div_atTop hn)
  have h2 : Tendsto (fun n : ℕ => log (2 * n) / n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h4 := (h3.comp (hn.const_mul_atTop two_pos)).const_mul (2 : ℝ)
    rw [mul_zero] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have h := h1.add (h2.const_mul (1 / 2))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [Stirling.log_stirlingSeq_formula, log_div hn' (exp_ne_zero 1), log_exp]
  field_simp
  ring

/-- **The Sackur–Tetrode formula**: in the thermodynamic limit, `N → ∞` particles in the volume
`N v`, the entropy per particle tends to `log (v/λ³) + 5/2`. -/
theorem tendsto_entropy_per_particle (hM : 0 < M) (hh : 0 < h) (hT : 0 < T) {v : ℝ}
    (hv : 0 < v) :
    Tendsto (fun N : ℕ => gasEntropy N M h T (N * v) / N) atTop
      (𝓝 (log (v / thermalWavelength M h T⁻¹ ^ 3) + 5 / 2)) := by
  have hl := thermalWavelength_pos hM hh (inv_pos.mpr hT)
  set l := thermalWavelength M h T⁻¹ with hldef
  have h := (tendsto_const_nhds (x := log (v / l ^ 3) + 5 / 2) (f := atTop (α := ℕ))).sub
    tendsto_log_factorial
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [gasEntropy, gasLogPartition, ← hldef,
    log_div (pow_ne_zero _ (mul_ne_zero hN' hv.ne')) (mul_ne_zero hf (pow_ne_zero _ hl.ne')),
    log_mul hf (pow_ne_zero _ hl.ne'), log_pow, log_pow, log_mul hN' hv.ne',
    log_div hv.ne' (pow_ne_zero _ hl.ne'), log_pow]
  push_cast
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.IdealGases
