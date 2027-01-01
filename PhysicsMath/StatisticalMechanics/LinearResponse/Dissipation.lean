module

public import PhysicsMath.QuantumMechanics.Entropy.Monotonicity
public import PhysicsMath.QuantumMechanics.Entropy.SecondLaw
public import PhysicsMath.StatisticalMechanics.LinearResponse.FluctuationDissipation
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo

/-!
# Dissipation

A force `ε f(t)` that couples to `A` acts on a system that starts in the Gibbs state of `H₀`. The
work it does is the change of the energy `⟨H₀⟩`; the power is `ε f(t) d⟨A⟩/dt`. For a pulse,
`f = 0` outside of `(0, T]`:

* the work is nonnegative, for every strength of the pulse, if `β > 0`: no energy can be extracted
  from a Gibbs state by a cyclic change of the Hamiltonian (passivity);
* to second order in `ε` it is `ε² ∑ω ω χ''_AA(ω) |f̂(ω)|²`, with `ω χ''_AA(ω) ≥ 0`, where
  `f̂(ω) = ∫ f(t) e^{iωt} dt` and the error is at most a constant times `|ε|³`.

The dissipative part `χ''` of the response therefore measures the energy absorption, and by the
fluctuation–dissipation theorem the fluctuations.

## Physical assumptions
The von Neumann equation; the system is initially in the Gibbs state.

## Main results
- `hasDerivAt_energy`: the power is `ε f d⟨A⟩/dt`
- `gibbs_passive`: the Gibbs state is passive
- `work_nonneg`: the work of a pulse is not negative
- `abs_work_sub_le`: the work to second order
- `mul_dissipativeWeight_nonneg`: `ω χ''_AA(ω) ≥ 0`

## Not covered
Continuous spectra, the thermodynamic limit, absorption rates for periodic forces.

## References
- R. Kubo, *Statistical-mechanical theory of irreversible processes. I. General theory and simple
  applications to magnetic and conduction problems*, J. Phys. Soc. Japan **12**, 570 (1957)
- W. Pusz, S. L. Woronowicz, *Passive states and KMS states for general quantum systems*, Commun.
  Math. Phys. **58**, 273 (1978) (passivity)
-/

@[expose] public section

open NormedSpace intervalIntegral MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.StatisticalMechanics.Canonical
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} {H₀ A : Observable H} {β : ℝ} {f : ℝ → ℝ}

/-- **The power** of the force: `d⟨H₀⟩/dt = ε f(t) d⟨A⟩/dt`. -/
theorem hasDerivAt_energy {ε : ℝ} {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) ρ) (t : ℝ) :
    HasDerivAt (fun s => (tr (ρ s * (H₀ : H →L[ℂ] H))).re)
      (ε * f t * deriv (fun s => (tr (ρ s * (A : H →L[ℂ] H))).re) t) t := by
  set G := generator ħ (drivenHamiltonian H₀ A f ε) t with hG
  set h : H →L[ℂ] H := (H₀ : H →L[ℂ] H) with hh
  set a : H →L[ℂ] H := (A : H →L[ℂ] H) with ha
  let trL : (H →L[ℂ] H) →L[ℝ] ℂ := traceCLM.restrictScalars ℝ
  have hd : ∀ X : H →L[ℂ] H, HasDerivAt (fun s => (tr (ρ s * X)).re)
      (tr (ρ t * (X * G - G * X))).re t := by
    intro X
    have h1 : HasDerivAt (fun s => tr (ρ s * X)) (tr ((G * ρ t - ρ t * G) * X)) t :=
      trL.hasFDerivAt.comp_hasDerivAt t ((hρ.hasDerivAt t).mul_const X)
    have h2 : tr ((G * ρ t - ρ t * G) * X) = tr (ρ t * (X * G - G * X)) := by
      have h3 : tr (G * ρ t * X) = tr (ρ t * (X * G)) := by
        rw [mul_assoc, tr_mul_comm, mul_assoc]
      have hsub : ∀ P Q : H →L[ℂ] H, tr (P - Q) = tr P - tr Q := fun P Q => by simp [tr]
      rw [sub_mul, mul_sub, hsub, hsub, h3, mul_assoc (ρ t) G]
    rw [h2] at h1
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hGa : G = (-(Complex.I / ħ)) • (h - ((ε * f t : ℝ) : ℂ) • a) := by
    have : ((drivenHamiltonian H₀ A f ε t : Observable H) : H →L[ℂ] H)
        = h - ((ε * f t : ℝ) : ℂ) • a := by
      rw [Complex.coe_smul, sub_eq_add_neg, ← neg_smul]
      rfl
    rw [hG, generator, this]
  have hkey : h * G - G * h = ((ε * f t : ℝ) : ℂ) • (a * G - G * a) := by
    rw [hGa]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub]
    module
  rw [(hd a).deriv]
  refine (hd h).congr_deriv ?_
  rw [hkey, mul_smul_comm, tr_smul, Complex.re_ofReal_mul]

/-! ### Passivity -/

/-- **The Gibbs state is passive**: for `β ≥ 0`, no unitary transformation lowers its energy. -/
theorem gibbs_passive [Nontrivial H] (hβ : 0 ≤ β) (U : H ≃ₗᵢ[ℂ] H) :
    (gibbsState H₀ β).expectation (H₀ : H →L[ℂ] H)
      ≤ (unitaryTransform U (gibbsState H₀ β)).expectation (H₀ : H →L[ℂ] H) :=
  sub_nonneg.mp (meanWork_nonneg_of_cycle H₀ β U hβ)

/-- **The work done by the force on a system that starts in the Gibbs state is not negative**, if
the force is switched off at the end, so that the energy at time `T` is `⟨H₀⟩`. No assumption on the
strength or the shape of the pulse is needed. -/
theorem work_nonneg [Nontrivial H] (hβ : 0 ≤ β) {ε : ℝ} {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) ρ)
    (h0 : ρ 0 = (gibbsState H₀ β).op) (T : ℝ) :
    0 ≤ (tr (ρ T * (H₀ : H →L[ℂ] H))).re - (tr (ρ 0 * (H₀ : H →L[ℂ] H))).re := by
  set U := propagator ħ (drivenHamiltonian H₀ A f ε) T with hU
  set V : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv
    ⟨U, propagator_mem_unitary hρ.continuous_ham T⟩
  have h1 : ρ T = (unitaryTransform V (gibbsState H₀ β)).op := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [unitaryTransform_apply, hρ.eq_evolve, h0, evolve, ← hU]
    have h2 : V.symm v = star U v := by
      refine V.injective ?_
      rw [V.apply_symm_apply]
      change v = (U * star U) v
      rw [hU, propagator_mul_star_self hρ.continuous_ham, one_apply_eq_self]
    rw [h2]
    rfl
  have h3 := gibbs_passive (H₀ := H₀) hβ V
  rw [h1, h0]
  exact sub_nonneg.2 h3

/-! ### Second order -/

/-- The transform `f̂(ω) = ∫₀ᵀ f(t) e^{iωt} dt` of a pulse. -/
noncomputable def pulseTransform (f : ℝ → ℝ) (T ω : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (Complex.I * ω * t)

/-- For a pulse that vanishes outside of `(0, T]` it is the Fourier transform. -/
theorem pulseTransform_eq_integral {T : ℝ} (hf : Function.support f ⊆ Ioc 0 T) (ω : ℝ) :
    pulseTransform f T ω = ∫ t, (f t : ℂ) * Complex.exp (Complex.I * ω * t) := by
  refine integral_eq_integral_of_support_subset fun t ht => hf fun h => ht ?_
  simp [h]

/-- `|f̂(-ω)| = |f̂(ω)|` for a real force. -/
theorem norm_pulseTransform_neg (f : ℝ → ℝ) (T ω : ℝ) :
    ‖pulseTransform f T (-ω)‖ = ‖pulseTransform f T ω‖ := by
  have h : pulseTransform f T (-ω) = conj (pulseTransform f T ω) := by
    rw [pulseTransform, pulseTransform, intervalIntegral_eq_integral_uIoc,
      intervalIntegral_eq_integral_uIoc, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, ← integral_conj]
    congr 2
    funext t
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [h, Complex.norm_conj]

/-- **`ω χ''_AA(ω) ≥ 0`** for `β ≥ 0`. -/
theorem mul_dissipativeWeight_nonneg [Nontrivial H] (hβ : 0 ≤ β) (A : Observable H) (ω : ℝ) :
    0 ≤ ω * (dissipativeWeight ħ H₀ β (A : H →L[ℂ] H) (A : H →L[ℂ] H) ω).re := by
  rw [dissipativeWeight, weightAt, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_nonneg fun p hp => ?_
  have hω := (Finset.mem_filter.1 hp).2
  set m := p.1
  set n := p.2
  have hA : elem H₀ (A : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m
      = ((‖elem H₀ (A : H →L[ℂ] H) m n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← conj_elem H₀ A m n, Complex.mul_conj']
    push_cast
    rfl
  have h1 : (((gibbsWeight H₀ β m - gibbsWeight H₀ β n : ℝ) : ℂ) / (2 * (ħ : ℂ))
        * (elem H₀ (A : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m)).re
      = (gibbsWeight H₀ β m - gibbsWeight H₀ β n) / (2 * ħ)
        * ‖elem H₀ (A : H →L[ℂ] H) m n‖ ^ 2 := by
    rw [hA, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1, ← hω, transitionFrequency]
  have h2 : 0 ≤ (energies H₀ n - energies H₀ m) * (gibbsWeight H₀ β m - gibbsWeight H₀ β n) := by
    have hZ := partitionFunction_pos (energies H₀) β
    rcases le_total (energies H₀ m) (energies H₀ n) with h | h
    · refine mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ?_)
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le
      nlinarith
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 ?_)
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le
      nlinarith
  have h3 : (energies H₀ n - energies H₀ m) / ħ
        * ((gibbsWeight H₀ β m - gibbsWeight H₀ β n) / (2 * ħ)
          * ‖elem H₀ (A : H →L[ℂ] H) m n‖ ^ 2)
      = (energies H₀ n - energies H₀ m) * (gibbsWeight H₀ β m - gibbsWeight H₀ β n)
        * ‖elem H₀ (A : H →L[ℂ] H) m n‖ ^ 2 / (2 * ħ ^ 2) := by ring
  rw [h3]
  positivity

/-- The coefficient of `ε²` in the work, as a sum over pairs of levels:
`∑ pₘ (Eₙ - Eₘ) |Aₙₘ f̂(ωₘₙ) / ħ|² = ∑ω ω χ''_AA(ω) |f̂(ω)|²`. -/
theorem sum_transition_eq (A : Observable H) (f : ℝ → ℝ) (T : ℝ) :
    ∑ m, ∑ n, gibbsWeight H₀ β m * (energies H₀ n - energies H₀ m)
        * (‖elem H₀ (A : H →L[ℂ] H) n m‖
          * ‖pulseTransform f T (transitionFrequency ħ H₀ m n)‖ / ħ) ^ 2
      = ∑ ω ∈ frequencies ħ H₀, ω * ‖pulseTransform f T ω‖ ^ 2
        * (dissipativeWeight ħ H₀ β (A : H →L[ℂ] H) (A : H →L[ℂ] H) ω).re := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · have h0 : ∀ ω ∈ frequencies 0 H₀, ω = 0 := fun ω hω => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hω
      simp [transitionFrequency]
    rw [Finset.sum_eq_zero (s := frequencies 0 H₀) fun ω hω => by rw [h0 ω hω, zero_mul, zero_mul]]
    simp
  set a := fun m n => ‖elem H₀ (A : H →L[ℂ] H) m n‖ with ha
  set g := fun ω => ‖pulseTransform f T ω‖ with hg
  set w := transitionFrequency ħ H₀ with hw
  set p := gibbsWeight H₀ β with hp
  set E := energies H₀ with hE
  have hsymm : ∀ m n, a n m = a m n := fun m n => by
    rw [ha]
    change ‖elem H₀ (A : H →L[ℂ] H) n m‖ = ‖elem H₀ (A : H →L[ℂ] H) m n‖
    rw [← conj_elem H₀ A m n, Complex.norm_conj]
  have hgw : ∀ m n, g (w n m) = g (w m n) := fun m n => by
    have : w n m = -w m n := by
      rw [hw, transitionFrequency, transitionFrequency]
      ring
    rw [this, hg]
    exact norm_pulseTransform_neg f T _
  have hA : ∀ m n, elem H₀ (A : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m
      = ((a m n ^ 2 : ℝ) : ℂ) := fun m n => by
    rw [← conj_elem H₀ A m n, Complex.mul_conj', ha]
    push_cast
    rfl
  -- the right-hand side as a sum over pairs
  have hR : ∑ ω ∈ frequencies ħ H₀, ω * g ω ^ 2
        * (dissipativeWeight ħ H₀ β (A : H →L[ℂ] H) (A : H →L[ℂ] H) ω).re
      = ∑ m, ∑ n, (p m - p n) / (2 * ħ) * a m n ^ 2 * (w m n * g (w m n) ^ 2) := by
    have h := sum_exp_eq_sum_weightAt ħ H₀
      (fun m n => ((p m - p n : ℝ) : ℂ) / (2 * ħ)
        * (elem H₀ (A : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m))
      (fun ω => ((ω * g ω ^ 2 : ℝ) : ℂ))
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.re_sum] at h'
    simp only [Complex.re_ofReal_mul] at h'
    refine h'.symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hA, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hR]
  -- symmetrize the left-hand side
  set L := fun m n => p m * (E n - E m) * (a n m * g (w m n) / ħ) ^ 2 with hL
  have hswap : ∑ m, ∑ n, L m n = ∑ m, ∑ n, (L m n + L n m) / 2 := by
    have h : ∑ m, ∑ n, L n m = ∑ m, ∑ n, L m n := Finset.sum_comm
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h]
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hwE : w m n = (E n - E m) / ħ := rfl
  simp only [hL, hsymm m n, hgw m n, hwE]
  field_simp
  ring

omit [FiniteDimensional ℂ H] in
/-- The interaction propagator of a weak pulse: its distance from `1` is of first order in the
strength, and its distance from the first-order approximation is of second order. -/
private theorem norm_interactionPropagator_pulse_le [Nontrivial H] (hħ : 0 < ħ)
    (hf : Continuous f) (ε : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ‖interactionPropagator ħ H₀ (forcePerturbation A f ε) T - 1‖
        ≤ |ε| * (‖(A : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ) ∧
      ‖interactionPropagator ħ H₀ (forcePerturbation A f ε) T - 1
          - ∫ s in (0 : ℝ)..T, (Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s (A : H →L[ℂ] H)‖
        ≤ (|ε| * (‖(A : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ)) ^ 2 / 2 ∧
      ‖∫ s in (0 : ℝ)..T, (Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s (A : H →L[ℂ] H)‖
        ≤ |ε| * (‖(A : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ) := by
  set a : H →L[ℂ] H := (A : H →L[ℂ] H) with ha
  have hVc := continuous_forcePerturbation (A := A) hf ε
  set V := forcePerturbation A f ε with hV
  set W := interactionPropagator ħ H₀ V with hW
  set F := fun t => ∫ s in (0 : ℝ)..t, |f s| with hF
  set M := ‖a‖ * F T / ħ with hM
  have hWd := fun t => hasDerivAt_interactionPropagator (ħ := ħ) (H₀ := H₀) hVc t
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hWd t).continuousAt
  have hWu := fun t => interactionPropagator_mem_unitary (ħ := ħ) (H₀ := H₀) hVc t
  -- the equation of the interaction propagator for the force
  set K := fun s : ℝ => (Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s a with hK
  have hKc : Continuous K := by
    have := continuous_freeEvolution_ofReal ħ H₀ (X := fun _ => a) continuous_const
    rw [hK]
    fun_prop
  have hWK : ∀ s, HasDerivAt W (K s * W s) s := fun s => by
    refine (hWd s).congr_deriv ?_
    have h1 : freeEvolution ħ H₀ s (V s : H →L[ℂ] H)
        = ((-(ε * f s) : ℝ) : ℂ) • freeEvolution ħ H₀ s a := by
      have : (V s : H →L[ℂ] H) = ((-(ε * f s) : ℝ) : ℂ) • a := by
        rw [Complex.coe_smul]
        rfl
      rw [this, freeEvolution, freeEvolution, mul_smul_comm, smul_mul_assoc]
    rw [h1, hK, ← hW, smul_mul_assoc, smul_smul, smul_mul_assoc]
    congr 1
    push_cast
    ring
  have hKn : ∀ s, ‖K s‖ = |ε| * ‖a‖ / ħ * |f s| := fun s => by
    rw [hK]
    change ‖(Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s a‖ = _
    rw [norm_smul, norm_freeEvolution, norm_mul, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hħ.le,
      one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    ring
  have hint : ∀ t, ∫ s in (0 : ℝ)..t, K s * W s = W t - 1 := fun t => by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hWK s)
      ((by fun_prop : Continuous fun s => K s * W s).intervalIntegrable _ _), hW,
      interactionPropagator_zero]
  have hfc : Continuous fun s => |f s| := hf.abs
  -- `‖W t - 1‖ ≤ |ε| ‖A‖ F t / ħ`
  have hW1 : ∀ t, 0 ≤ t → ‖W t - 1‖ ≤ |ε| * ‖a‖ / ħ * F t := fun t ht => by
    rw [← hint t, hF, ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s _ => ?_)
      ((continuous_const.mul hfc).intervalIntegrable _ _)
    rw [CStarRing.norm_mul_mem_unitary _ (hWu s), hKn]
  -- the first order term and the remainder
  set R := W T - 1 - ∫ s in (0 : ℝ)..T, K s with hR
  have hRn : ‖R‖ ≤ (|ε| * M) ^ 2 / 2 := by
    have h1 : R = ∫ s in (0 : ℝ)..T, K s * (W s - 1) := by
      rw [hR, ← hint T, ← integral_sub
        ((by fun_prop : Continuous fun s => K s * W s).intervalIntegrable _ _)
        (hKc.intervalIntegrable _ _)]
      simp only [mul_sub, mul_one]
    have hFc : Continuous F :=
      continuous_primitive (fun _ _ => hfc.intervalIntegrable _ _) 0
    have h2 : ∫ s in (0 : ℝ)..T, (|ε| * ‖a‖ / ħ) ^ 2 * (|f s| * F s)
        = (|ε| * M) ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_mul_primitive hfc, hM, hF]
      ring
    rw [h1, ← h2]
    refine norm_integral_le_of_norm_le hT (Filter.Eventually.of_forall fun s hs => ?_)
      ((continuous_const.mul (hfc.mul hFc)).intervalIntegrable _ _)
    refine (norm_mul_le _ _).trans ?_
    rw [hKn]
    refine (mul_le_mul_of_nonneg_left (hW1 s hs.1.le)
      (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hħ.le)
        (abs_nonneg _))).trans (le_of_eq ?_)
    ring
  refine ⟨(hW1 T hT).trans (le_of_eq ?_), hRn, ?_⟩
  · rw [hM]
    ring
  have h1 : ‖∫ s in (0 : ℝ)..T, K s‖ ≤ ∫ s in (0 : ℝ)..T, |ε| * ‖a‖ / ħ * |f s| :=
    norm_integral_le_of_norm_le hT (Filter.Eventually.of_forall fun s _ => (hKn s).le)
      ((continuous_const.mul hfc).intervalIntegrable _ _)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, hM, hF]
  ring

/-- The transition probabilities under a weak pulse, to first order in its strength. -/
private theorem abs_sq_elem_interactionPropagator_sub_le [Nontrivial H] (hħ : 0 < ħ)
    (hf : Continuous f) (ε : ℝ) {T : ℝ} (hT : 0 ≤ T) {n m : Fin (Module.finrank ℂ H)}
    (hnm : n ≠ m) :
    |‖elem H₀ (interactionPropagator ħ H₀ (forcePerturbation A f ε) T) n m‖ ^ 2
        - ‖(Complex.I * ε / ħ) * (elem H₀ (A : H →L[ℂ] H) n m
          * pulseTransform f T (transitionFrequency ħ H₀ m n))‖ ^ 2|
      ≤ |ε| ^ 3 * (‖(A : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ) ^ 3 := by
  set a : H →L[ℂ] H := (A : H →L[ℂ] H) with ha
  obtain ⟨hW1, hRn, hKi⟩ := norm_interactionPropagator_pulse_le (H₀ := H₀) (A := A) hħ hf ε hT
  set W := interactionPropagator ħ H₀ (forcePerturbation A f ε) with hW
  set M := ‖a‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ with hM
  set K := fun s : ℝ => (Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s a with hK
  have hKc : Continuous K := by
    have := continuous_freeEvolution_ofReal ħ H₀ (X := fun _ => a) continuous_const
    rw [hK]
    fun_prop
  -- matrix elements
  set b := energyBasis H₀ with hb
  set c := fun n m => elem H₀ (W T) n m with hc
  set z := fun n m => (Complex.I * ε / ħ) * (elem H₀ a n m
    * pulseTransform f T (transitionFrequency ħ H₀ m n)) with hz
  have helem : ∀ (X : H →L[ℂ] H) n m, ‖elem H₀ X n m‖ ≤ ‖X‖ := fun X n m => by
    rw [elem]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(energyBasis H₀).norm_eq_one, one_mul]
    refine (X.le_opNorm _).trans ?_
    rw [(energyBasis H₀).norm_eq_one, mul_one]
  let eL : ∀ n m : Fin (Module.finrank ℂ H), (H →L[ℂ] H) →L[ℂ] ℂ := fun n m =>
    (innerSL ℂ (b n)).comp (ContinuousLinearMap.apply ℂ H (b m))
  have heL : ∀ n m X, eL n m X = elem H₀ X n m := fun _ _ _ => rfl
  have hfirst : ∀ n m, elem H₀ (∫ s in (0 : ℝ)..T, K s) n m = z n m := by
    intro n m
    rw [← heL, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hKc.intervalIntegrable _ _),
      hz]
    change _ = (Complex.I * ε / ħ) * (elem H₀ a n m
      * pulseTransform f T (transitionFrequency ħ H₀ m n))
    rw [pulseTransform, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    change eL n m ((Complex.I * ε / ħ * f s) • freeEvolution ħ H₀ s a) = _
    rw [map_smul, heL, elem_freeEvolution_ofReal, smul_eq_mul]
    have : -(Complex.I * transitionFrequency ħ H₀ n m * s)
        = Complex.I * transitionFrequency ħ H₀ m n * s := by
      rw [transitionFrequency, transitionFrequency]
      push_cast
      ring
    rw [this]
    ring
  have hzn : ∀ n m, ‖z n m‖ ≤ |ε| * M := by
    intro n m
    rw [← hfirst]
    exact (helem _ _ _).trans hKi
  have hoff : ∀ n m, n ≠ m → |‖c n m‖ ^ 2 - ‖z n m‖ ^ 2| ≤ |ε| ^ 3 * M ^ 3 := by
    intro n m hnm
    have h1 : elem H₀ (1 : H →L[ℂ] H) n m = 0 := by
      rw [elem, one_apply_eq_self]
      exact (energyBasis H₀).inner_eq_zero hnm
    have h2 : elem H₀ (W T - 1) n m = c n m := by
      rw [← heL, map_sub, heL, heL, h1, sub_zero]
    have h3 : ‖c n m - z n m‖ ≤ (|ε| * M) ^ 2 / 2 := by
      rw [← h2, ← hfirst, ← heL, ← heL, ← map_sub, heL]
      exact (helem _ _ _).trans hRn
    have h4 : ‖c n m‖ ≤ |ε| * M := by
      rw [← h2]
      exact (helem _ _ _).trans hW1
    have h5 : |‖c n m‖ - ‖z n m‖| ≤ (|ε| * M) ^ 2 / 2 := (abs_norm_sub_norm_le _ _).trans h3
    have h6 : ‖c n m‖ ^ 2 - ‖z n m‖ ^ 2 = (‖c n m‖ - ‖z n m‖) * (‖c n m‖ + ‖z n m‖) := by ring
    rw [h6, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine (mul_le_mul h5 (add_le_add h4 (hzn n m))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans (le_of_eq ?_)
    ring
  exact hoff n m hnm

/-- The change of the energy of a driven system that starts in the Gibbs state, in terms of the
transition probabilities of the interaction propagator. -/
private theorem work_eq_sum_transition [Nontrivial H] (hf : Continuous f) {ε : ℝ}
    {ρ : ℝ → H →L[ℂ] H} (hρ : IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) ρ)
    (h0 : ρ 0 = (gibbsState H₀ β).op) (T : ℝ) :
    (tr (ρ T * (H₀ : H →L[ℂ] H))).re - (tr (ρ 0 * (H₀ : H →L[ℂ] H))).re
      = ∑ m, ∑ n, gibbsWeight H₀ β m * (energies H₀ n - energies H₀ m)
        * ‖elem H₀ (interactionPropagator ħ H₀ (forcePerturbation A f ε) T) n m‖ ^ 2 := by
  have hħ := hρ.hbar_pos
  set h : H →L[ℂ] H := (H₀ : H →L[ℂ] H) with hh
  have hVc := continuous_forcePerturbation (A := A) hf ε
  set V := forcePerturbation A f ε with hV
  set W := interactionPropagator ħ H₀ V with hW
  have hWu := fun t => interactionPropagator_mem_unitary (ħ := ħ) (H₀ := H₀) hVc t
  set b := energyBasis H₀ with hb
  set c := fun n m => elem H₀ (W T) n m with hc
  -- the energy in terms of transition probabilities
  have hcol : ∀ (v : H), ‖v‖ ^ 2 = ∑ n, ‖⟪b n, v⟫_ℂ‖ ^ 2 := fun v =>
    (b.sum_sq_norm_inner_right v).symm
  have hprob : ∀ m, ∑ n, ‖c n m‖ ^ 2 = 1 := by
    intro m
    have h1 : ‖W T (b m)‖ = 1 := by
      have : ‖W T (b m)‖ = ‖b m‖ :=
        (Unitary.linearIsometryEquiv ⟨W T, hWu T⟩).norm_map (b m)
      rw [this, b.norm_eq_one]
    have h2 := hcol (W T (b m))
    rw [h1, one_pow] at h2
    exact h2.symm
  have henergy : (tr (ρ T * h)).re = ∑ m, gibbsWeight H₀ β m * ∑ n, energies H₀ n
      * ‖c n m‖ ^ 2 := by
    have h1 : tr (ρ T * h) = tr ((gibbsState H₀ β).op * (star (W T) * (h * W T))) := by
      rw [hρ.eq_evolve, h0, tr_evolve_mul]
      congr 2
      set U := propagator ħ (drivenHamiltonian H₀ A f ε) T with hU
      set X := exp ((Complex.I * T / ħ) • h) with hX
      have hWX : W T = X * U := rfl
      have hXX : star X * X = 1 := by
        let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
        rw [hX, hh, star_exp_free, ← exp_add_of_commute
          (((Commute.refl _).smul_left _).smul_right _), ← add_smul, neg_add_cancel, zero_smul,
          exp_zero]
      have hXh : Commute h X := by
        rw [hX]
        exact ((Commute.refl h).smul_right _).exp_right
      rw [hWX, star_mul]
      simp only [mul_assoc]
      rw [← mul_assoc h X, hXh.eq, mul_assoc X, ← mul_assoc (star X) X, hXX, one_mul]
    rw [h1, tr_mul_eq_sum_elem H₀, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : ∀ k, elem H₀ (gibbsState H₀ β).op m k
        = if m = k then (gibbsWeight H₀ β m : ℂ) else 0 := by
      intro k
      have := elem_gibbsState_mul H₀ β 1 m k
      rw [mul_one] at this
      have h3 : elem H₀ (1 : H →L[ℂ] H) m k = if m = k then 1 else 0 := by
        rw [elem, one_apply_eq_self]
        exact (energyBasis H₀).inner_eq_ite m k
      rw [this, h3, mul_ite, mul_one, mul_zero]
    simp only [h2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Complex.re_ofReal_mul]
    congr 1
    rw [elem_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h4 : elem H₀ (star (W T)) m n = conj (c n m) := by
      rw [hc]
      change ⟪b m, star (W T) (b n)⟫_ℂ = conj ⟪b n, W T (b m)⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_conj_symm]
    have h5 : elem H₀ (h * W T) n m = (energies H₀ n : ℂ) * c n m := by
      have := H₀.2.isSymmetric (b n) (W T (b m))
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [hc]
      change ⟪b n, h (W T (b m))⟫_ℂ = (energies H₀ n : ℂ) * ⟪b n, W T (b m)⟫_ℂ
      rw [hh, ← this, hb, apply_energyBasis, inner_smul_left, Complex.conj_ofReal]
    rw [h4, h5, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hzero : (tr (ρ 0 * h)).re = ∑ m, gibbsWeight H₀ β m * energies H₀ m := by
    rw [h0]
    have := expectation_diagonal_energy H₀ (canonical (energies H₀) β)
      (isDistribution_canonical _ _)
    exact this
  have hW0 : (tr (ρ T * h)).re - (tr (ρ 0 * h)).re
      = ∑ m, ∑ n, gibbsWeight H₀ β m * (energies H₀ n - energies H₀ m) * ‖c n m‖ ^ 2 := by
    rw [henergy, hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∑ n, gibbsWeight H₀ β m * (energies H₀ n - energies H₀ m) * ‖c n m‖ ^ 2
        = gibbsWeight H₀ β m * (∑ n, energies H₀ n * ‖c n m‖ ^ 2)
          - gibbsWeight H₀ β m * energies H₀ m * ∑ n, ‖c n m‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [h1, hprob, mul_one]
  exact hW0

/-- The second-order work as a sum over the transitions. -/
private theorem sq_mul_sum_frequencies_eq (hħ : 0 < ħ) (ε T : ℝ) :
    ε ^ 2 * ∑ ω ∈ frequencies ħ H₀, ω * ‖pulseTransform f T ω‖ ^ 2
        * (dissipativeWeight ħ H₀ β (A : H →L[ℂ] H) (A : H →L[ℂ] H) ω).re
      = ∑ m, ∑ n, gibbsWeight H₀ β m * (energies H₀ n - energies H₀ m)
        * ‖(Complex.I * ε / ħ) * (elem H₀ (A : H →L[ℂ] H) n m
          * pulseTransform f T (transitionFrequency ħ H₀ m n))‖ ^ 2 := by
  set a : H →L[ℂ] H := (A : H →L[ℂ] H) with ha
  set z := fun n m => (Complex.I * ε / ħ) * (elem H₀ a n m
    * pulseTransform f T (transitionFrequency ħ H₀ m n)) with hz
  rw [ha, ← sum_transition_eq A f T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : ‖z n m‖ = |ε| * (‖elem H₀ a n m‖
      * ‖pulseTransform f T (transitionFrequency ħ H₀ m n)‖ / ħ) := by
    rw [hz]
    change ‖(Complex.I * ε / ħ) * _‖ = _
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hħ.le, one_mul, Real.norm_eq_abs]
    ring
  rw [h1, mul_pow, sq_abs, ← ha]
  ring

/-- **The work of a pulse to second order**: it is `ε² ∑ω ω χ''_AA(ω) |f̂(ω)|²`, up to a term of
order `|ε|³`, with an explicit constant. -/
theorem abs_work_sub_le [Nontrivial H] (hf : Continuous f) {ε : ℝ} {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) ρ)
    (h0 : ρ 0 = (gibbsState H₀ β).op) {T : ℝ} (hT : 0 ≤ T) :
    |(tr (ρ T * (H₀ : H →L[ℂ] H))).re - (tr (ρ 0 * (H₀ : H →L[ℂ] H))).re
        - ε ^ 2 * ∑ ω ∈ frequencies ħ H₀, ω * ‖pulseTransform f T ω‖ ^ 2
          * (dissipativeWeight ħ H₀ β (A : H →L[ℂ] H) (A : H →L[ℂ] H) ω).re|
      ≤ (∑ m, ∑ n, gibbsWeight H₀ β m * |energies H₀ n - energies H₀ m|)
        * (‖(A : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..T, |f s|) / ħ) ^ 3 * |ε| ^ 3 := by
  have hħ := hρ.hbar_pos
  rw [work_eq_sum_transition hf hρ h0 T, sq_mul_sum_frequencies_eq hħ ε T, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hp : 0 ≤ gibbsWeight H₀ β m := (canonical_pos _ _ _).le
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp]
  rcases eq_or_ne n m with rfl | hnm
  · simp
  refine (mul_le_mul_of_nonneg_left (abs_sq_elem_interactionPropagator_sub_le hħ hf ε hT hnm)
    (mul_nonneg hp (abs_nonneg _))).trans (le_of_eq ?_)
  ring

end PhysicsMath.StatisticalMechanics.LinearResponse
