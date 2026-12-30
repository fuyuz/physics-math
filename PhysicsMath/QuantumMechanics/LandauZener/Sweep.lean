module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.QuantumMechanics.LandauZener.Theorem
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# The linear sweep in physical units

Two states whose energies cross: `iħ χ' = H(t) χ` with
`H(t) = E₀(t) + [[v t/2, V], [V̄, -v t/2]]`. `v ≠ 0` is the speed of the difference of the two
(diabatic) energies, `V` the coupling and `E₀` any continuous common energy, which only changes
the phase. A system that starts in the first state at `t → -∞` is found in it at `t → +∞` with
the probability `P = e^(-2π|V|²/(ħ|v|))`. For `v > 0` the first state is the lower level at the
start and the upper one at the end, so that `P` is the probability to leave the level: it is
smaller than every power of `v` for slow sweeps, compared with the bound of order `1/T` of the
adiabatic theorem, and tends to one for fast sweeps.

## Physical assumptions
The Schrödinger equation with a time-dependent Hamiltonian
(`LinearResponse.IsVonNeumannEvolution` for its propagator) and the Born rule. The Hamiltonian is
an input that describes the system.

## Main definitions
- `IsLinearSweep ħ v V E₀ χ₁ χ₂`: the equations
- `sweepProbability ħ v V`: `e^(-2π|V|²/(ħ|v|))`
- `sweepHamiltonian v V E₀`: `H(t)` as an observable

## Main results
- `IsLinearSweep.tendsto_of_start_first`, `IsLinearSweep.tendsto_of_start_second`: **the formula
  of Landau and Zener**
- `exists_isLinearSweep_start_first`: such solutions exist
- `isLinearSweep_propagator`: the propagator of the library gives solutions
- `tendsto_sweepProbability_div_pow`, `tendsto_sweepProbability_atTop`: slow and fast sweeps

## References
- L. D. Landau, *Zur Theorie der Energieübertragung. II*, Phys. Z. Sowjetunion 2, 46 (1932)
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
-/

@[expose] public section

open Complex Filter Matrix PhysicsMath.QuantumMechanics.Foundations
open PhysicsMath.StatisticalMechanics.LinearResponse
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.LandauZener

variable {ħ v : ℝ} {V : ℂ} {E₀ : ℝ → ℝ} {χ₁ χ₂ : ℝ → ℂ}

/-- The Schrödinger equation `iħ χ' = H(t) χ` of the linear sweep, for all times. -/
structure IsLinearSweep (ħ v : ℝ) (V : ℂ) (E₀ : ℝ → ℝ) (χ₁ χ₂ : ℝ → ℂ) : Prop where
  /-- The equation of the first state, with the energy `E₀ + v t / 2`. -/
  first : ∀ t, HasDerivAt χ₁ (-(I / ħ) * ((E₀ t + v * t / 2) * χ₁ t + V * χ₂ t)) t
  /-- The equation of the second state, with the energy `E₀ - v t / 2`. -/
  second : ∀ t, HasDerivAt χ₂ (-(I / ħ) * (conj V * χ₁ t + (E₀ t - v * t / 2) * χ₂ t)) t

/-- The probability `e^(-2π|V|²/(ħ|v|))` of Landau and Zener. -/
noncomputable def sweepProbability (ħ v : ℝ) (V : ℂ) : ℝ :=
  Real.exp (-2 * Real.pi * ‖V‖ ^ 2 / (ħ * |v|))

/-! ### The change of variables -/

/-- The phase `∫₀ᵗ E₀ / ħ` of the common energy. -/
private noncomputable def commonPhase (ħ : ℝ) (E₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..t, E₀ u) / ħ

private theorem hasDerivAt_commonFactor (hE : Continuous E₀) (σ : ℂ) (t : ℝ) :
    HasDerivAt (fun t => cexp (σ * commonPhase ħ E₀ t * I))
      (σ * (E₀ t / ħ : ℝ) * I * cexp (σ * commonPhase ħ E₀ t * I)) t := by
  have h : HasDerivAt (commonPhase ħ E₀) (E₀ t / ħ) t :=
    ((hE.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const ħ
  exact ((h.ofReal_comp.const_mul σ).mul_const I).cexp.congr_deriv (by ring)

private theorem norm_commonFactor (ħ : ℝ) (E₀ : ℝ → ℝ) (t : ℝ) :
    ‖cexp (commonPhase ħ E₀ t * I)‖ = 1 ∧ ‖cexp (-1 * commonPhase ħ E₀ t * I)‖ = 1 := by
  refine ⟨norm_exp_ofReal_mul_I _, ?_⟩
  rw [neg_one_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]

/-- The rate `a = √(|v|/ħ)`: the time `τ = a t` brings the sweep to the standard form. -/
private theorem rate (hħ : 0 < ħ) (hv : v ≠ 0) :
    0 < √(|v| / ħ) ∧ ((√(|v| / ħ) : ℝ) : ℂ) * (√(|v| / ħ) : ℝ) * ħ = (|v| : ℝ) := by
  have h : 0 < |v| / ħ := div_pos (abs_pos.2 hv) hħ
  refine ⟨Real.sqrt_pos.2 h, ?_⟩
  rw [← ofReal_mul, ← ofReal_mul, Real.mul_self_sqrt h.le, div_mul_cancel₀ _ hħ.ne']

private theorem coupling_sq (hħ : 0 < ħ) (hv : v ≠ 0) :
    -2 * Real.pi * ‖V / (√(|v| / ħ) * ħ : ℝ)‖ ^ 2 = -2 * Real.pi * ‖V‖ ^ 2 / (ħ * |v|) := by
  have h : 0 < |v| / ħ := div_pos (abs_pos.2 hv) hħ
  rw [norm_div, norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hħ.le), div_pow,
    mul_pow, Real.sq_sqrt h.le]
  field_simp

/-- A solution `χ` of the sweep with `E = v / |v| = ±1` in standard variables. -/
private theorem isSweepSolution_of_linear (hħ : 0 < ħ) (hE : Continuous E₀)
    {a : ℝ} (ha : 0 < a) {w : ℝ} (haw : (a : ℂ) * a * ħ = w) (hw : w ≠ 0)
    (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) (hvw : v = w) :
    IsSweepSolution (V / (a * ħ : ℝ))
      (fun τ => cexp (commonPhase ħ E₀ (τ / a) * I) * χ₁ (τ / a))
      (fun τ => cexp (commonPhase ħ E₀ (τ / a) * I) * χ₂ (τ / a)) := by
  subst hvw
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hħC : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hsub : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => τ / a) a⁻¹ τ := fun τ => by
    simpa using (hasDerivAt_id τ).div_const a
  have hf := fun τ => hasDerivAt_commonFactor (ħ := ħ) hE 1 (τ / a)
  simp only [one_mul] at hf
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · refine (((hf _).mul (hχ.first _)).scomp τ (hsub τ)).congr_deriv ?_
    rw [real_smul]
    push_cast
    field_simp
    rw [← haw]
    ring
  · refine (((hf _).mul (hχ.second _)).scomp τ (hsub τ)).congr_deriv ?_
    rw [real_smul, map_div₀, conj_ofReal]
    push_cast
    field_simp
    rw [← haw]
    ring

/-- The standard solution and the reversed order of the states: the case `v < 0`. -/
private theorem isLinearSweep_swap (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) :
    IsLinearSweep ħ (-v) (conj V) E₀ χ₂ χ₁ := by
  refine ⟨fun t => (hχ.second t).congr_deriv ?_, fun t => (hχ.first t).congr_deriv ?_⟩
  · push_cast
    ring
  · rw [conj_conj]
    push_cast
    ring

private theorem tendsto_of_pos (hħ : 0 < ħ) (hv : 0 < v) (hE : Continuous E₀)
    (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) (hn : ‖χ₁ 0‖ ^ 2 + ‖χ₂ 0‖ ^ 2 = 1) :
    (Tendsto χ₂ atBot (𝓝 0) →
      Tendsto (fun t => ‖χ₁ t‖ ^ 2) atTop (𝓝 (sweepProbability ħ v V)) ∧
      Tendsto (fun t => ‖χ₂ t‖ ^ 2) atTop (𝓝 (1 - sweepProbability ħ v V))) ∧
    (Tendsto χ₁ atBot (𝓝 0) →
      Tendsto (fun t => ‖χ₂ t‖ ^ 2) atTop (𝓝 (sweepProbability ħ v V)) ∧
      Tendsto (fun t => ‖χ₁ t‖ ^ 2) atTop (𝓝 (1 - sweepProbability ħ v V))) := by
  obtain ⟨ha, haw⟩ := rate hħ hv.ne'
  set a := √(|v| / ħ) with haa
  have hc := isSweepSolution_of_linear (w := |v|) hħ hE ha haw (abs_pos.2 hv.ne').ne' hχ
    (abs_of_pos hv).symm
  have hP : Real.exp (-2 * Real.pi * ‖V / (a * ħ : ℝ)‖ ^ 2) = sweepProbability ħ v V := by
    rw [sweepProbability, haa, coupling_sq hħ hv.ne']
  have hbot : Tendsto (fun τ => τ / a) atBot atBot := tendsto_id.atBot_div_const ha
  have htop : Tendsto (fun t => t * a) atTop atTop := tendsto_id.atTop_mul_const ha
  have hnorm : ∀ (χ : ℝ → ℂ) t, ‖cexp (commonPhase ħ E₀ t * I) * χ t‖ = ‖χ t‖ := fun χ t => by
    rw [norm_mul, (norm_commonFactor ħ E₀ t).1, one_mul]
  have hlim : ∀ χ : ℝ → ℂ, Tendsto χ atBot (𝓝 0) →
      Tendsto (fun τ => cexp (commonPhase ħ E₀ (τ / a) * I) * χ (τ / a)) atBot (𝓝 0) :=
    fun χ h => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_mul, (norm_commonFactor ħ E₀ _).1, one_mul]
      simpa using (h.comp hbot).norm
  have hback : ∀ (χ : ℝ → ℂ) (p : ℝ),
      Tendsto (fun τ => ‖cexp (commonPhase ħ E₀ (τ / a) * I) * χ (τ / a)‖ ^ 2) atTop (𝓝 p) →
      Tendsto (fun t => ‖χ t‖ ^ 2) atTop (𝓝 p) := fun χ p h =>
    (h.comp htop).congr fun t => by
      rw [Function.comp_apply, mul_div_cancel_right₀ _ ha.ne', hnorm]
  have hn0 : ‖cexp (commonPhase ħ E₀ (0 / a) * I) * χ₁ (0 / a)‖ ^ 2
      + ‖cexp (commonPhase ħ E₀ (0 / a) * I) * χ₂ (0 / a)‖ ^ 2 = 1 := by
    rw [zero_div, hnorm, hnorm, hn]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h := LandauZener.tendsto_of_start_first hc (hlim _ h0) hn0
    rw [hP] at h
    exact ⟨hback _ _ h.1, hback _ _ h.2⟩
  · have h := LandauZener.tendsto_of_start_second hc (hlim _ h0) hn0
    rw [hP] at h
    exact ⟨hback _ _ h.1, hback _ _ h.2⟩

namespace IsLinearSweep

/-- **The total probability is conserved.** -/
theorem norm_eq (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) (t u : ℝ) :
    ‖χ₁ t‖ ^ 2 + ‖χ₂ t‖ ^ 2 = ‖χ₁ u‖ ^ 2 + ‖χ₂ u‖ ^ 2 := by
  have h : ∀ x, HasDerivAt (fun t => conj (χ₁ t) * χ₁ t + conj (χ₂ t) * χ₂ t) 0 x := fun x => by
    refine (((hχ.first x).star.mul (hχ.first x)).add
      ((hχ.second x).star.mul (hχ.second x))).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_add, map_sub, conj_I, conj_conj, map_div₀,
      conj_ofReal, map_ofNat]
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t u
  simp only [conj_mul'] at hc
  exact_mod_cast hc

/-- **The formula of Landau and Zener**: a system that starts in the first state stays in it with
the probability `e^(-2π|V|²/(ħ|v|))`. -/
theorem tendsto_of_start_first (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) (hħ : 0 < ħ) (hv : v ≠ 0)
    (hE : Continuous E₀) (h0 : Tendsto χ₂ atBot (𝓝 0)) (hn : ‖χ₁ 0‖ ^ 2 + ‖χ₂ 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖χ₁ t‖ ^ 2) atTop (𝓝 (sweepProbability ħ v V)) ∧
      Tendsto (fun t => ‖χ₂ t‖ ^ 2) atTop (𝓝 (1 - sweepProbability ħ v V)) := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · have h := (tendsto_of_pos hħ (neg_pos.2 hv) hE (isLinearSweep_swap hχ)
      (by rw [add_comm, hn])).2 h0
    simpa only [sweepProbability, abs_neg, norm_conj] using h
  · exact (tendsto_of_pos hħ hv hE hχ hn).1 h0

/-- **The start in the second state** gives the same probabilities. -/
theorem tendsto_of_start_second (hχ : IsLinearSweep ħ v V E₀ χ₁ χ₂) (hħ : 0 < ħ) (hv : v ≠ 0)
    (hE : Continuous E₀) (h0 : Tendsto χ₁ atBot (𝓝 0)) (hn : ‖χ₁ 0‖ ^ 2 + ‖χ₂ 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖χ₂ t‖ ^ 2) atTop (𝓝 (sweepProbability ħ v V)) ∧
      Tendsto (fun t => ‖χ₁ t‖ ^ 2) atTop (𝓝 (1 - sweepProbability ħ v V)) := by
  have h := tendsto_of_start_first (isLinearSweep_swap hχ) hħ (neg_ne_zero.2 hv) hE h0
    (by rw [add_comm, hn])
  simpa only [sweepProbability, abs_neg, norm_conj] using h

end IsLinearSweep

/-- **Solutions that start in the first state exist.** -/
theorem exists_isLinearSweep_start_first (hħ : 0 < ħ) (hv : v ≠ 0) (V : ℂ) (hE : Continuous E₀) :
    ∃ χ₁ χ₂ : ℝ → ℂ, IsLinearSweep ħ v V E₀ χ₁ χ₂ ∧ Tendsto χ₂ atBot (𝓝 0) ∧
      ‖χ₁ 0‖ ^ 2 + ‖χ₂ 0‖ ^ 2 = 1 := by
  -- for `v > 0`; the other case follows by exchanging the states
  have key : ∀ (w : ℝ), 0 < w → ∀ (W : ℂ), ∃ χ₁ χ₂ : ℝ → ℂ, IsLinearSweep ħ w W E₀ χ₁ χ₂ ∧
      (Tendsto χ₂ atBot (𝓝 0) ∧ ‖χ₁ 0‖ ^ 2 + ‖χ₂ 0‖ ^ 2 = 1) ∧
      ∃ ψ₁ ψ₂ : ℝ → ℂ, IsLinearSweep ħ w W E₀ ψ₁ ψ₂ ∧ Tendsto ψ₁ atBot (𝓝 0) ∧
        ‖ψ₁ 0‖ ^ 2 + ‖ψ₂ 0‖ ^ 2 = 1 := by
    intro w hw W
    obtain ⟨ha, haw⟩ := rate hħ hw.ne'
    set a := √(|w| / ħ)
    rw [abs_of_pos hw] at haw
    have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have hħC : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
    have hback : ∀ c₁ c₂ : ℝ → ℂ, IsSweepSolution (W / (a * ħ : ℝ)) c₁ c₂ →
        IsLinearSweep ħ w W E₀ (fun t => cexp (-1 * commonPhase ħ E₀ t * I) * c₁ (t * a))
          (fun t => cexp (-1 * commonPhase ħ E₀ t * I) * c₂ (t * a)) := by
      intro c₁ c₂ hc
      have hsub : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * a) a t := fun t => by
        simpa using (hasDerivAt_id t).mul_const a
      refine ⟨fun t => ?_, fun t => ?_⟩
      · refine ((hasDerivAt_commonFactor hE (-1) t).mul
          ((hc.first _).scomp t (hsub t))).congr_deriv ?_
        rw [real_smul, Function.comp_apply]
        push_cast
        field_simp
        rw [← haw]
        ring
      · refine ((hasDerivAt_commonFactor hE (-1) t).mul
          ((hc.second _).scomp t (hsub t))).congr_deriv ?_
        rw [real_smul, Function.comp_apply, map_div₀, conj_ofReal]
        push_cast
        field_simp
        rw [← haw]
        ring
    have hbot : Tendsto (fun t => t * a) atBot atBot := tendsto_id.atBot_mul_const ha
    have hlim : ∀ c : ℝ → ℂ, Tendsto c atBot (𝓝 0) →
        Tendsto (fun t => cexp (-1 * commonPhase ħ E₀ t * I) * c (t * a)) atBot (𝓝 0) :=
      fun c h => by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_mul, (norm_commonFactor ħ E₀ _).2, one_mul]
        simpa using (h.comp hbot).norm
    have hn : ∀ c₁ c₂ : ℝ → ℂ, ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 →
        ‖cexp (-1 * commonPhase ħ E₀ 0 * I) * c₁ (0 * a)‖ ^ 2
          + ‖cexp (-1 * commonPhase ħ E₀ 0 * I) * c₂ (0 * a)‖ ^ 2 = 1 := fun c₁ c₂ h => by
      rw [norm_mul, norm_mul, (norm_commonFactor ħ E₀ 0).2, one_mul, one_mul, zero_mul, h]
    obtain ⟨c₁, c₂, hc, h0, h1⟩ := exists_start_first (W / (a * ħ : ℝ))
    refine ⟨_, _, hback _ _ hc, ⟨hlim _ h0, hn _ _ h1⟩, _, _, hback _ _ hc.conjSwap,
      hlim _ (by simpa using h0.star.neg), hn (fun t => -conj (c₂ t)) (fun t => conj (c₁ t)) ?_⟩
    rw [norm_neg, norm_conj, norm_conj, add_comm, h1]
  rcases lt_or_gt_of_ne hv with hv | hv
  · obtain ⟨-, -, -, -, ψ₁, ψ₂, hψ, h0, h1⟩ := key (-v) (neg_pos.2 hv) (conj V)
    have h := isLinearSweep_swap hψ
    rw [neg_neg, conj_conj] at h
    exact ⟨ψ₂, ψ₁, h, h0, by rw [add_comm, h1]⟩
  · obtain ⟨χ₁, χ₂, hχ, h, -⟩ := key v hv V
    exact ⟨χ₁, χ₂, hχ, h⟩

/-! ### The propagator -/

/-- The Hamiltonian `E₀(t) + [[v t/2, V], [V̄, -v t/2]]` of the sweep. -/
noncomputable def sweepHamiltonian (v : ℝ) (V : ℂ) (E₀ : ℝ → ℝ) (t : ℝ) :
    Observable (EuclideanSpace ℂ (Fin 2)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) !![((E₀ t + v * t / 2 : ℝ) : ℂ), V;
      conj V, ((E₀ t - v * t / 2 : ℝ) : ℂ)],
    (show IsSelfAdjoint !![((E₀ t + v * t / 2 : ℝ) : ℂ), V;
        conj V, ((E₀ t - v * t / 2 : ℝ) : ℂ)] from by
      refine IsHermitian.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp).map (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))⟩

theorem continuous_sweepHamiltonian (v : ℝ) (V : ℂ) (hE : Continuous E₀) :
    Continuous fun t => (sweepHamiltonian v V E₀ t :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have h : Continuous fun t : ℝ => !![((E₀ t + v * t / 2 : ℝ) : ℂ), V;
      conj V, ((E₀ t - v * t / 2 : ℝ) : ℂ)] := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  exact (LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp h

/-- **The propagator of the sweep** gives solutions of the equations, for every initial vector. -/
theorem isLinearSweep_propagator (ħ v : ℝ) (V : ℂ) (hE : Continuous E₀)
    (χ : EuclideanSpace ℂ (Fin 2)) :
    IsLinearSweep ħ v V E₀ (fun t => propagator ħ (sweepHamiltonian v V E₀) t χ 0)
      (fun t => propagator ħ (sweepHamiltonian v V E₀) t χ 1) := by
  set U := propagator ħ (sweepHamiltonian v V E₀) with hU
  have h : ∀ (i : Fin 2) t, HasDerivAt (fun t => U t χ i)
      (generator ħ (sweepHamiltonian v V E₀) t (U t χ) i) t := fun i t =>
    (((EuclideanSpace.proj (𝕜 := ℂ) i).comp
      (ContinuousLinearMap.apply ℂ _ χ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_propagator (ħ := ħ) (continuous_sweepHamiltonian v V hE) t)
  refine ⟨fun t => (h 0 t).congr_deriv ?_, fun t => (h 1 t).congr_deriv ?_⟩ <;>
  · simp [generator, sweepHamiltonian, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Slow and fast sweeps -/

/-- **Slow sweeps**: the probability to leave the level is smaller than every power of `v`. -/
theorem tendsto_sweepProbability_div_pow (hħ : 0 < ħ) (hV : V ≠ 0) (n : ℕ) :
    Tendsto (fun v => sweepProbability ħ v V / |v| ^ n) (𝓝[≠] 0) (𝓝 0) := by
  have hb : 0 < 2 * Real.pi * ‖V‖ ^ 2 / ħ :=
    div_pos (mul_pos Real.two_pi_pos (pow_pos (norm_pos_iff.2 hV) 2)) hħ
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n _ hb).comp
    (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℝ)))
  refine h.congr fun v => ?_
  rw [Function.comp_apply, Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast, inv_pow,
    sweepProbability, inv_mul_eq_div]
  congr 2
  ring

/-- **Fast sweeps**: the system has no time to change. -/
theorem tendsto_sweepProbability_atTop (hħ : 0 < ħ) (V : ℂ) :
    Tendsto (fun v => sweepProbability ħ v V) atTop (𝓝 1) := by
  have h : Tendsto (fun v : ℝ => -2 * Real.pi * ‖V‖ ^ 2 / (ħ * |v|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.const_mul_atTop hħ)
  exact Real.exp_zero ▸ h.rexp

end PhysicsMath.QuantumMechanics.LandauZener
