module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.LinearResponse.Basic

/-!
# Static response

A constant force `ε` that couples to the observable `A` changes the Hamiltonian to `H - εA`. The
equilibrium state at inverse temperature `β` changes, and so does the mean value of an observable
`B`:

* for finitely many microstates, `∂⟨B⟩/∂ε = β (⟨AB⟩ - ⟨A⟩⟨B⟩)`;
* in quantum mechanics, `∂⟨B⟩/∂ε = β K`, where `K` is Kubo's canonical correlation
  `∫₀¹ ⟨e^{sβH} A e^{-sβH} B⟩ ds - ⟨A⟩⟨B⟩`. It reduces to the classical expression if `A`
  commutes with `H`.

This is the *isothermal* response: the system stays in equilibrium while the force is changed. It
differs in general from the response of an isolated system, `Kubo.lean`.

## Physical assumptions
Equilibrium is described by the canonical distribution, or the Gibbs state, of the perturbed
Hamiltonian; that it is the state of largest entropy is the postulate of
`StatisticalMechanics/Canonical`.

## Main definitions
- `kuboCorrelation H β A B`: Kubo's canonical correlation

## Main results
- `hasDerivAt_canonical_response`: classical static response
- `hasDerivAt_gibbs_response`: quantum static response
- `kuboCorrelation_of_commute`: the classical form if `[A, H] = 0`

## Units and restrictions
`k_B = 1`. Finitely many microstates, finite-dimensional Hilbert spaces.

## References
- R. Kubo, J. Phys. Soc. Japan **12**, 570 (1957)
-/

@[expose] public section

open NormedSpace intervalIntegral
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.StatisticalMechanics.Canonical
open PhysicsMath.Mathematics

/-! ### Finitely many microstates -/

section Classical

variable {ι : Type*} [Fintype ι]

/-- **Static response of the canonical distribution**: with the energies `E - εA`,
`d⟨B⟩/dε = β (⟨AB⟩ - ⟨A⟩⟨B⟩)`, at every `ε`. -/
theorem hasDerivAt_canonical_response (E A B : ι → ℝ) (β ε : ℝ) :
    HasDerivAt (fun ε => ∑ i, canonical (fun j => E j - ε * A j) β i * B i)
      (β * ((∑ i, canonical (fun j => E j - ε * A j) β i * (A i * B i))
        - (∑ i, canonical (fun j => E j - ε * A j) β i * A i)
          * ∑ i, canonical (fun j => E j - ε * A j) β i * B i)) ε := by
  rcases isEmpty_or_nonempty ι
  · simpa using hasDerivAt_const ε (0 : ℝ)
  set w : ℝ → ι → ℝ := fun ε i => Real.exp (-β * (E i - ε * A i)) with hw
  have hdw : ∀ i, HasDerivAt (fun ε => w ε i) (w ε i * (β * A i)) ε := fun i => by
    refine ((((hasDerivAt_id ε).mul_const (A i)).const_sub (E i)).const_mul (-β)).exp.congr_deriv ?_
    simp only [hw, id_eq]
    ring
  have hZ : ∀ ε, 0 < ∑ i, w ε i := fun ε =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∀ (C : ι → ℝ) (ε : ℝ), (∑ i, canonical (fun j => E j - ε * A j) β i * C i)
      = (∑ i, w ε i * C i) / ∑ i, w ε i := fun C ε => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [canonical, partitionFunction, div_mul_eq_mul_div]
  have hN := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdw i).mul_const (B i)
  have hD := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hdw i
  have h1 : (∑ i, w ε i * (β * A i) * B i) = β * ∑ i, w ε i * (A i * B i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i, w ε i * (β * A i)) = β * ∑ i, w ε i * A i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hsum]
  refine (hN.div hD (hZ ε).ne').congr_deriv ?_
  rw [h1, h2]
  have := (hZ ε).ne'
  field_simp

end Classical

/-! ### Quantum systems -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (H₀ : Observable H) (β : ℝ)

/-- **Kubo's canonical correlation** of `A` and `B` in the Gibbs state of `H`:
`∫₀¹ Tr (ρ e^{sβH} A e^{-sβH} B) ds - ⟨A⟩⟨B⟩`. It is real for observables; the definition takes
the real part. -/
noncomputable def kuboCorrelation [Nontrivial H] (A B : H →L[ℂ] H) : ℝ :=
  (∫ s in (0 : ℝ)..1, tr ((gibbsState H₀ β).op
      * (exp (((s * β : ℝ) : ℂ) • (H₀ : H →L[ℂ] H)) * A
        * exp ((-((s * β : ℝ) : ℂ)) • (H₀ : H →L[ℂ] H)) * B))).re
    - (gibbsState H₀ β).expectation A * (gibbsState H₀ β).expectation B

omit [FiniteDimensional ℂ H] in
private theorem exp_smul_mul_exp_smul' (X : H →L[ℂ] H) (a b : ℂ) :
    exp (a • X) * exp (b • X) = exp ((a + b) • X) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [add_smul, exp_add_of_commute (((Commute.refl X).smul_left a).smul_right b)]

/-- If `A` commutes with `H`, the canonical correlation is the classical one,
`⟨AB⟩ - ⟨A⟩⟨B⟩`. -/
theorem kuboCorrelation_of_commute [Nontrivial H] {A : H →L[ℂ] H}
    (hA : Commute A (H₀ : H →L[ℂ] H)) (B : H →L[ℂ] H) :
    kuboCorrelation H₀ β A B
      = (gibbsState H₀ β).expectation (A * B)
        - (gibbsState H₀ β).expectation A * (gibbsState H₀ β).expectation B := by
  have h : ∀ s : ℝ, exp (((s * β : ℝ) : ℂ) • (H₀ : H →L[ℂ] H)) * A
      * exp ((-((s * β : ℝ) : ℂ)) • (H₀ : H →L[ℂ] H)) = A := fun s => by
    have hc : Commute (exp (((s * β : ℝ) : ℂ) • (H₀ : H →L[ℂ] H))) A :=
      (hA.symm.smul_left _).exp_left
    rw [hc.eq, mul_assoc, exp_smul_mul_exp_smul', add_neg_cancel, zero_smul, exp_zero, mul_one]
  simp only [kuboCorrelation, h, DensityOperator.expectation]
  rw [intervalIntegral.integral_const]
  simp

/-- **Quantum static response**: `d⟨B⟩/dε = β K(A, B)` at `ε = 0`, where `⟨B⟩` is the mean value
in the Gibbs state of `H - εA`. -/
theorem hasDerivAt_gibbs_response [Nontrivial H] (A B : Observable H) :
    HasDerivAt (fun ε : ℝ => (gibbsState (H₀ - ε • A) β).expectation (B : H →L[ℂ] H))
      (β * kuboCorrelation H₀ β (A : H →L[ℂ] H) (B : H →L[ℂ] H)) 0 := by
  set h : H →L[ℂ] H := (H₀ : H →L[ℂ] H) with hh
  set a : H →L[ℂ] H := (A : H →L[ℂ] H)
  set b : H →L[ℂ] H := (B : H →L[ℂ] H)
  set X : H →L[ℂ] H := (-β : ℂ) • h with hX
  set Y : H →L[ℂ] H := (β : ℂ) • a with hY
  let trL : (H →L[ℂ] H) →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ H).comp (ContinuousLinearMap.coeLM ℂ))).restrictScalars ℝ
  have htrL : ∀ T, trL T = tr T := fun T => rfl
  -- the Gibbs state is `exp (-β H) / Tr exp (-β H)`
  have hgibbs : ∀ K : Observable H,
      (gibbsState K β).op = (tr (exp ((-β : ℂ) • (K : H →L[ℂ] H))))⁻¹
        • exp ((-β : ℂ) • (K : H →L[ℂ] H))
      ∧ tr (exp ((-β : ℂ) • (K : H →L[ℂ] H))) ≠ 0 := by
    intro K
    have h1 := gibbsState_op_eq_exp K β
    have h2 := (gibbsState K β).tr_op
    rw [h1, tr_smul] at h2
    have hZ : (partitionFunction (energies K) β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (partitionFunction_pos _ _).ne'
    have h3 : tr (exp ((-β : ℂ) • (K : H →L[ℂ] H))) = partitionFunction (energies K) β := by
      rw [inv_mul_eq_iff_eq_mul₀ hZ, mul_one] at h2
      exact h2
    exact ⟨by rw [h3]; exact h1, by rw [h3]; exact hZ⟩
  have hexpo : ∀ ε : ℝ, (-β : ℂ) • ((H₀ - ε • A : Observable H) : H →L[ℂ] H) = X + ε • Y := by
    intro ε
    have : ((H₀ - ε • A : Observable H) : H →L[ℂ] H) = h - (ε : ℂ) • a := by
      rw [Complex.coe_smul]
      rfl
    rw [this, hX, hY, ← Complex.coe_smul ε]
    module
  have hval : ∀ ε : ℝ, (gibbsState (H₀ - ε • A) β).expectation b
      = ((tr (exp (X + ε • Y)))⁻¹ * tr (exp (X + ε • Y) * b)).re := by
    intro ε
    rw [DensityOperator.expectation, (hgibbs _).1, hexpo, smul_mul_assoc, tr_smul]
  set Dexp := ∫ s in (0 : ℝ)..1, exp (s • X) * Y * exp ((1 - s) • X) with hDexp
  have hd : HasDerivAt (fun ε : ℝ => exp (X + ε • Y)) Dexp 0 := hasDerivAt_exp_add_smul X Y
  have hN : HasDerivAt (fun ε : ℝ => tr (exp (X + ε • Y) * b)) (tr (Dexp * b)) 0 :=
    trL.hasFDerivAt.comp_hasDerivAt 0 (hd.mul_const b)
  have hZ : HasDerivAt (fun ε : ℝ => tr (exp (X + ε • Y))) (tr Dexp) 0 :=
    trL.hasFDerivAt.comp_hasDerivAt 0 hd
  have hZ0 : tr (exp (X + (0 : ℝ) • Y)) = tr (exp X) := by rw [zero_smul, add_zero]
  have hZne : tr (exp X) ≠ 0 := (hgibbs H₀).2
  have hq := (hZ.inv (by rw [hZ0]; exact hZne)).mul hN
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  rw [funext hval]
  refine hre.congr_deriv ?_
  change ((-tr Dexp / tr (exp (X + (0 : ℝ) • Y)) ^ 2) * tr (exp (X + (0 : ℝ) • Y) * b)
    + (tr (exp (X + (0 : ℝ) • Y)))⁻¹ * tr (Dexp * b)).re = _
  rw [zero_smul, add_zero]
  -- the integrand
  have hc : Continuous fun s : ℝ => exp (s • X) * Y * exp ((1 - s) • X) := by
    let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
    have := NormedSpace.exp_continuous (𝔸 := H →L[ℂ] H)
    fun_prop
  set F : ℝ → H →L[ℂ] H := fun u => exp (((u * β : ℝ) : ℂ) • h) * a
    * exp ((-((u * β : ℝ) : ℂ)) • h) with hF
  have hFc : Continuous F := by
    let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
    have := NormedSpace.exp_continuous (𝔸 := H →L[ℂ] H)
    rw [hF]
    fun_prop
  have hsplit : ∀ s : ℝ, exp (s • X) * Y * exp ((1 - s) • X)
      = (β : ℂ) • (exp X * F (1 - s)) := by
    intro s
    have h1 : s • X = X + (((1 - s) * β : ℝ) : ℂ) • h := by
      rw [hX, ← Complex.coe_smul]
      push_cast
      module
    have h2 : (1 - s) • X = (-(((1 - s) * β : ℝ) : ℂ)) • h := by
      rw [hX, ← Complex.coe_smul]
      push_cast
      module
    have h3 : exp (s • X) = exp X * exp ((((1 - s) * β : ℝ) : ℂ) • h) := by
      rw [h1, hX, exp_smul_mul_exp_smul', add_smul]
    rw [h3, h2, hY, hF]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hint : ∀ C : H →L[ℂ] H, tr (Dexp * C)
      = (β : ℂ) * ∫ u in (0 : ℝ)..1, tr (exp X * (F u * C)) := by
    intro C
    have h1 : tr (Dexp * C)
        = ∫ s in (0 : ℝ)..1, tr ((exp (s • X) * Y * exp ((1 - s) • X)) * C) := by
      rw [← htrL, hDexp]
      exact ((trL.comp ((ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).flip C)).intervalIntegral_comp_comm
        (hc.intervalIntegrable _ _)).symm
    have h2 := integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u => tr (exp X * (F u * C))) 1
    rw [sub_self, sub_zero] at h2
    rw [h1, ← h2, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [hsplit, smul_mul_assoc, tr_smul, mul_assoc]
  have htrD : tr Dexp = (β : ℂ) * tr (exp X * a) := by
    have h1 := hint 1
    have h2 : ∀ u : ℝ, tr (exp X * (F u * 1)) = tr (exp X * a) := by
      intro u
      set c : ℂ := ((u * β : ℝ) : ℂ)
      have hcomm : Commute (exp ((-c) • h)) (exp X) := by
        let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
        exact (((Commute.refl h).smul_left _).smul_right _).exp
      change tr (exp X * (exp (c • h) * a * exp ((-c) • h) * 1)) = _
      rw [mul_one, ← mul_assoc, tr_mul_comm, ← mul_assoc, hcomm.eq, mul_assoc,
        ← mul_assoc (exp ((-c) • h)), exp_smul_mul_exp_smul', neg_add_cancel, zero_smul,
        exp_zero, one_mul]
    rw [mul_one] at h1
    rw [h1]
    simp only [h2]
    rw [intervalIntegral.integral_const]
    simp
  have hρ : (gibbsState H₀ β).op = (tr (exp X))⁻¹ • exp X := (hgibbs H₀).1
  have hexpA : (gibbsState H₀ β).expectation a = ((tr (exp X))⁻¹ * tr (exp X * a)).re := by
    rw [DensityOperator.expectation, hρ, smul_mul_assoc, tr_smul]
  have hexpB : (gibbsState H₀ β).expectation b = ((tr (exp X))⁻¹ * tr (exp X * b)).re := by
    rw [DensityOperator.expectation, hρ, smul_mul_assoc, tr_smul]
  have hreal : ∀ C : Observable H, (tr (exp X))⁻¹ * tr (exp X * (C : H →L[ℂ] H))
      = ((gibbsState H₀ β).expectation (C : H →L[ℂ] H) : ℂ) := by
    intro C
    rw [← (gibbsState H₀ β).tr_mul_observable C, hρ, smul_mul_assoc, tr_smul]
  have hK : kuboCorrelation H₀ β a b
      = ((tr (exp X))⁻¹ * ∫ u in (0 : ℝ)..1, tr (exp X * (F u * b))).re
        - (gibbsState H₀ β).expectation a * (gibbsState H₀ β).expectation b := by
    rw [kuboCorrelation, ← intervalIntegral.integral_const_mul]
    congr 2
    refine integral_congr fun u _ => ?_
    simp only [hρ, smul_mul_assoc, tr_smul]
    rfl
  have hfinal : (-tr Dexp / tr (exp X) ^ 2) * tr (exp X * b) + (tr (exp X))⁻¹ * tr (Dexp * b)
      = (β : ℂ) * ((tr (exp X))⁻¹ * (∫ u in (0 : ℝ)..1, tr (exp X * (F u * b)))
        - ((tr (exp X))⁻¹ * tr (exp X * a)) * ((tr (exp X))⁻¹ * tr (exp X * b))) := by
    rw [htrD, hint b]
    field_simp
    ring
  rw [hfinal, Complex.re_ofReal_mul, hK, Complex.sub_re, hreal A, hreal B, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end PhysicsMath.StatisticalMechanics.LinearResponse
