module

public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.EquilibriumState

/-!
# Mazur's bound: conserved quantities prevent the loss of memory

For a stationary state `σ` the time average of the correlation function
`C(t) = Re Tr (σ A(t) A)` of an observable `A` is at least
`∑_k (Re Tr (σ A Q_k))² / Tr (σ Q_k²)` for conserved quantities `Q_k` that are orthogonal to each
other. A conserved quantity that overlaps with `A` keeps the memory of the initial value for ever.

`A(t) = e^{iHt/ħ} A e^{-iHt/ħ}` is the Heisenberg picture (`freeEvolution`). As `A(t)` and `A` do
not commute, `C(t)` is the real part, which is the expectation value of the symmetrized product
`(A(t) A + A A(t))/2`.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian, that is, the Heisenberg picture of
it.

## Main results
- `tendsto_timeAverage_correlation`: the time average of `C` tends to `Re Tr (σ Ā A)` with
  `Ā = ∑_E P_E A P_E`, for any state `σ`
- `mazur`: **Mazur's bound**. A quantity with `Tr (σ Q_k²) = 0` contributes a term `0`

## Not covered
Systems of infinite size, where the bound decides whether transport is ballistic, and the choice of
the conserved quantities.

## References
- P. Mazur, *Non-ergodicity of phase functions in certain systems*, Physica **43**, 533 (1969)
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H)

omit [FiniteDimensional ℂ H] in
/-- The Heisenberg picture is the solution of the von Neumann equation run backwards. -/
theorem freeEvolution_eq_evolve (X : H →L[ℂ] H) (t : ℝ) :
    freeEvolution ħ Ham t X = evolve ħ (fun _ => Ham) X (-t) := by
  have h : (-(Complex.I * ((-t : ℝ) : ℂ) / ħ)) = Complex.I * t / ħ := by
    push_cast
    ring
  rw [freeEvolution, evolve, propagator_const_eq_exp, h, star_exp_free]

/-- The **correlation function** `Re Tr (σ A(t) A)`. -/
noncomputable def correlation (σ : DensityOperator H) (A : H →L[ℂ] H) (t : ℝ) : ℝ :=
  σ.expectation (freeEvolution ħ Ham t A * A)

/-- The time average of the correlation function tends to `Re Tr (σ Ā A)`. -/
theorem tendsto_timeAverage_correlation (hħ : ħ ≠ 0) (σ : DensityOperator H) (A : H →L[ℂ] H) :
    Tendsto (timeAverage (correlation ħ Ham σ A)) atTop
      (𝓝 (σ.expectation (dephase Ham A * A))) := by
  set S := energies Ham ×ˢ energies Ham
  set c : ℝ × ℝ → ℂ := fun p => tr (σ.op * (eigenProj Ham p.1 * A * eigenProj Ham p.2 * A))
    with hc
  have hsum : ∀ t : ℝ, tr (σ.op * (freeEvolution ħ Ham t A * A))
      = ∑ p ∈ S, oscillation (-gapFreq ħ p) t • c p := fun t => by
    rw [freeEvolution_eq_evolve, evolve_eq_sum, Finset.sum_mul, Finset.mul_sum, tr_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : oscillation (gapFreq ħ p) (-t) = oscillation (-gapFreq ħ p) t := by
      rw [oscillation, oscillation, mul_neg, neg_mul]
    rw [smul_mul_assoc, mul_smul_comm, tr_smul, h, smul_eq_mul]
  have h := tendsto_timeAverage_sum S (fun p => -gapFreq ħ p) c
  rw [← funext hsum] at h
  have hdiag : ∑ p ∈ S with -gapFreq ħ p = 0, c p = tr (σ.op * (dephase Ham A * A)) := by
    have h0 : ∀ p : ℝ × ℝ, -gapFreq ħ p = 0 ↔ p.1 = p.2 := fun p => by
      rw [neg_eq_zero, gapFreq, div_eq_zero_iff, or_iff_left hħ, sub_eq_zero, eq_comm]
    simp only [h0]
    rw [Finset.sum_filter, Finset.sum_product, dephase, Finset.sum_mul, Finset.mul_sum, tr_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hE]
  rw [hdiag] at h
  have hcont : Continuous fun t : ℝ => tr (σ.op * (freeEvolution ħ Ham t A * A)) := by
    simp only [hsum]
    fun_prop
  have hre : timeAverage (correlation ħ Ham σ A)
      = fun T => (timeAverage (fun t => tr (σ.op * (freeEvolution ħ Ham t A * A))) T).re :=
    funext fun T => timeAverage_re hcont T
  rw [hre]
  exact (Complex.continuous_re.tendsto _).comp h

/-- **Mazur's bound**: the time average of the correlation function is at least
`∑_k (Re Tr (σ A Q_k))² / Tr (σ Q_k²)`, for a stationary state `σ` and conserved quantities `Q_k`
that are orthogonal in `σ`. -/
theorem mazur {κ : Type*} [Fintype κ] (hħ : ħ ≠ 0) (σ : DensityOperator H)
    (hσ : Commute σ.op (Ham : H →L[ℂ] H)) (A : Observable H) (Q : κ → Observable H)
    (hQ : ∀ k, Commute (Q k : H →L[ℂ] H) (Ham : H →L[ℂ] H))
    (horth : Pairwise fun j k => σ.expectation ((Q j : H →L[ℂ] H) * (Q k : H →L[ℂ] H)) = 0) :
    ∃ L, ∑ k, σ.expectation ((A : H →L[ℂ] H) * (Q k : H →L[ℂ] H)) ^ 2
          / σ.expectation ((Q k : H →L[ℂ] H) * (Q k : H →L[ℂ] H)) ≤ L ∧
      Tendsto (timeAverage (correlation ħ Ham σ A)) atTop (𝓝 L) := by
  refine ⟨_, ?_, tendsto_timeAverage_correlation ħ Ham hħ σ A⟩
  set Abar := dephase Ham (A : H →L[ℂ] H) with hAbar
  have hAbarc : Commute Abar (Ham : H →L[ℂ] H) := commute_dephase Ham _
  have hPs : ∀ E, star (eigenProj Ham E) = eigenProj Ham E := fun E =>
    (isSelfAdjoint_eigenProj Ham E).star_eq
  have hAbars : IsSelfAdjoint Abar := by
    rw [hAbar, dephase]
    refine isSelfAdjoint_sum _ fun E _ => ?_
    have h := A.2.conjugate (eigenProj Ham E)
    rwa [hPs] at h
  -- `Tr (σ Ā Y) = Tr (σ A Y)` for conserved `Y`, in the two orders
  have hswap : ∀ Y : H →L[ℂ] H, Commute Y (Ham : H →L[ℂ] H) →
      tr (σ.op * (Abar * Y)) = tr (σ.op * ((A : H →L[ℂ] H) * Y)) := fun Y hY => by
    have h := tr_dephase_mul Ham (A : H →L[ℂ] H) (Y * σ.op)
    rw [dephase_of_commute Ham (hY.mul_left hσ), ← hAbar] at h
    rw [tr_mul_comm, mul_assoc, h, tr_mul_comm σ.op, mul_assoc]
  have hAA : σ.expectation (Abar * A) = σ.expectation (Abar * Abar) := by
    have h := tr_dephase_mul Ham (σ.op * Abar) (A : H →L[ℂ] H)
    rw [dephase_of_commute Ham (hσ.mul_left hAbarc), ← hAbar, mul_assoc, mul_assoc] at h
    exact congrArg Complex.re h
  set x : κ → ℝ := fun k => σ.expectation ((A : H →L[ℂ] H) * (Q k : H →L[ℂ] H)) with hx
  set q : κ → ℝ := fun k => σ.expectation ((Q k : H →L[ℂ] H) * (Q k : H →L[ℂ] H)) with hq
  set c : κ → ℝ := fun k => x k / q k with hc
  have h1 : ∀ k, σ.expectation (Abar * (Q k : H →L[ℂ] H)) = x k := fun k =>
    congrArg Complex.re (hswap _ (hQ k))
  have h2 : ∀ k, σ.expectation ((Q k : H →L[ℂ] H) * Abar) = x k := fun k => by
    rw [← h1]
    have h : tr (σ.op * ((Q k : H →L[ℂ] H) * Abar))
        = conj (tr (σ.op * (Abar * (Q k : H →L[ℂ] H)))) := by
      rw [← tr_star, star_mul, star_mul, selfAdjoint.star_val_eq, hAbars.star_eq,
        σ.isPositive.isSelfAdjoint.star_eq, tr_mul_comm]
    rw [DensityOperator.expectation, DensityOperator.expectation, h, Complex.conj_re]
  set Y : H →L[ℂ] H := Abar - ∑ k, (c k : ℂ) • (Q k : H →L[ℂ] H) with hY
  have hYs : star Y = Y := by
    rw [hY, star_sub, hAbars.star_eq, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      rw [star_smul, selfAdjoint.star_val_eq, Complex.star_def, Complex.conj_ofReal]
  have h0 : 0 ≤ σ.expectation (Y * Y) := by
    refine σ.expectation_nonneg ?_
    conv_rhs => arg 1; rw [← hYs]
    exact star_mul_self_nonneg _
  have hQQ : ∑ k, ∑ j, c k * (c j * σ.expectation ((Q k : H →L[ℂ] H) * (Q j : H →L[ℂ] H)))
      = ∑ k, c k * (c k * q k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_eq_single k (fun j _ hj => by rw [horth hj.symm, mul_zero, mul_zero])
      (by simp)
  have hexp : σ.expectation (Y * Y) = σ.expectation (Abar * Abar) - ∑ k, c k * x k
      - ∑ k, c k * x k + ∑ k, c k * (c k * q k) := by
    set S := ∑ k, (c k : ℂ) • (Q k : H →L[ℂ] H) with hS
    have h : Y * Y = Abar * Abar - Abar * S - S * Abar + S * S := by
      rw [hY]
      noncomm_ring
    have hAS : σ.expectation (Abar * S) = ∑ k, c k * x k := by
      simp only [hS, Finset.mul_sum, mul_smul_comm, expectation_sum, expectation_smul, h1]
    have hSA : σ.expectation (S * Abar) = ∑ k, c k * x k := by
      simp only [hS, Finset.sum_mul, smul_mul_assoc, expectation_sum, expectation_smul, h2]
    have hSS : σ.expectation (S * S) = ∑ k, c k * (c k * q k) := by
      rw [← hQQ]
      simp only [hS, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        expectation_sum, expectation_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h, expectation_add, expectation_sub, expectation_sub, hAS, hSA, hSS]
  have hcq : ∀ k, c k * (c k * q k) = c k * x k ∧ x k ^ 2 / q k = c k * x k := fun k => by
    constructor
    · by_cases h : q k = 0
      · simp [hc, h]
      · simp only [hc]
        field_simp
    · simp only [hc]
      ring
  change ∑ k, x k ^ 2 / q k ≤ σ.expectation (Abar * A)
  rw [hAA]
  rw [hexp, Finset.sum_congr rfl fun k _ => (hcq k).1] at h0
  rw [Finset.sum_congr rfl fun k _ => (hcq k).2]
  linarith

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
