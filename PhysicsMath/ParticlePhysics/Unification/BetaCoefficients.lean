module

public import PhysicsMath.ParticlePhysics.Anomalies.Representation

/-!
# The one-loop coefficients of the Standard Model

The coefficient of the running coupling of a gauge group is
`b = -(11/3) C + (2/3) ∑ T(chiral fermions) + (1/3) ∑ T(complex scalars)`, with `C = N` for
`SU(N)` and `C = 0` for `U(1)`. The index `T` of a representation `ρ` is given by
`tr ρ(X)² = 2 T tr X²` for the generators `X` of the group, and `T = y²` for a field of hypercharge
`y`. The indices are calculated here from the representation of one generation
(`Anomalies/Representation.lean`).

Quantum chromodynamics with `n` flavours of quarks has `b = -(11 N - 2 n)/3`: asymptotic freedom
exactly for `2 n < 11 N`. The Standard Model with three generations and one Higgs doublet has
`b₁ = 41/10`, `b₂ = -19/6`, `b₃ = -7`, where the hypercharge is normalized as in the unified
group `SU(5)` (`SU5.lean`).

## Physical assumptions
The formula for `b` is an input: it is calculated in quantum field theory, not here. The fields, the
hypercharges and the number of generations and of Higgs doublets describe the system.

## Main definitions
- `runningCoefficient C Tf Ts`
- `IsColourIndex ρ T`, `IsWeakIndex ρ T`, `hyperchargeSquareSum ρ`, `standardHypercharges`

## Main results
- `isColourIndex_smRep`, `isWeakIndex_smRep`, `hyperchargeSquareSum_smRep`: the indices
- `IsColourIndex.unique`, `IsWeakIndex.unique`: a representation has one index
- `qcd_coefficient`, `qcd_coefficient_neg_iff`: asymptotic freedom of quantum chromodynamics
- `standardModel_coefficients`: `b₃ = -7`, `b₂ = -19/6`, `b₁ = 41/10`

## Not covered
The calculation of the beta function for gauge bosons and scalars, higher loops and thresholds. The
contribution of fermions to the running of an abelian charge is calculated in
`ParticlePhysics/VacuumPolarization/BetaFunction.lean`.

## References
- D. J. Gross, F. Wilczek, *Ultraviolet behavior of non-Abelian gauge theories*, Phys. Rev. Lett.
  30, 1343 (1973)
- H. D. Politzer, *Reliable perturbative results for strong interactions?*, Phys. Rev. Lett. 30,
  1346 (1973)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped Kronecker

namespace PhysicsMath.ParticlePhysics.Unification

open Anomalies

variable {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- **The one-loop coefficient** `-(11/3) C + (2/3) Tf + (1/3) Ts`, with the sums `Tf` and `Ts`
of the indices of the chiral fermions and of the complex scalars. -/
noncomputable def runningCoefficient (C Tf Ts : ℝ) : ℝ :=
  -(11 / 3) * C + 2 / 3 * Tf + 1 / 3 * Ts

/-- The index of the colour group `su(N)` in the representation `ρ` of the gauge algebra:
`tr ρ(X)² = 2 T tr X²`. -/
def IsColourIndex (ρ : GaugeLie N →ₗ[ℝ] Matrix n n ℂ) (T : ℝ) : Prop :=
  ∀ X : GaugeLie N, weak X = 0 → abelian X = 0 →
    trace (ρ X ^ 2) = (2 * T : ℂ) * trace (colour X ^ 2)

/-- The index of the weak group `su(2)` in the representation `ρ`. -/
def IsWeakIndex (ρ : GaugeLie N →ₗ[ℝ] Matrix n n ℂ) (T : ℝ) : Prop :=
  ∀ X : GaugeLie N, colour X = 0 → abelian X = 0 →
    trace (ρ X ^ 2) = (2 * T : ℂ) * trace (weak X ^ 2)

/-- The sum `∑ y²` over the states of the representation `ρ`, read off from the generator of
`u(1)`, which acts by `i y`. -/
noncomputable def hyperchargeSquareSum (ρ : GaugeLie N →ₗ[ℝ] Matrix n n ℂ) : ℝ :=
  -(trace (ρ (0, 0, 1) ^ 2)).re

/-- The hypercharges of the Standard Model, in the unit in which the Higgs field has `1/2`. -/
noncomputable def standardHypercharges : Hypercharges :=
  ⟨1 / 6, -(2 / 3), 1 / 3, -(1 / 2), 1⟩

/-! ### The traces of the squares -/

private theorem trace_add_smul_one_sq (M : Matrix n n ℂ) (c : ℂ) :
    trace ((M + c • 1) ^ 2) = trace (M ^ 2) + 2 * c * trace M + c ^ 2 * Fintype.card n := by
  simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_add, trace_smul, trace_one, smul_eq_mul]
  ring

theorem trace_phaseRep_sq (y : ℝ) (X : GaugeLie N) :
    trace (phaseRep N n y X ^ 2) = (I * abelian X) ^ 2 * (Fintype.card n * y ^ 2) := by
  rw [phaseRep_apply, smul_pow, one_pow, trace_smul, trace_one, smul_eq_mul]
  ring

theorem trace_quarkDoubletRep_sq (y : ℝ) (X : GaugeLie N) :
    trace (quarkDoubletRep N y X ^ 2)
      = 2 * trace (colour X ^ 2) + N * trace (weak X ^ 2)
        + (I * abelian X) ^ 2 * (2 * N * y ^ 2) := by
  rw [quarkDoubletRep_apply, trace_add_smul_one_sq, trace_kronecker_sum_pow_two,
    trace_kronecker_sum, trace_colour, trace_weak, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  ring

theorem trace_antiquarkRep_sq (y : ℝ) (X : GaugeLie N) :
    trace (antiquarkRep N y X ^ 2)
      = trace (colour X ^ 2) + (I * abelian X) ^ 2 * (N * y ^ 2) := by
  rw [antiquarkRep_apply, trace_add_smul_one_sq, trace_neg_transpose_pow_two, trace_neg,
    trace_transpose, trace_colour, Fintype.card_fin]
  ring

theorem trace_doubletRep_sq (y : ℝ) (X : GaugeLie N) :
    trace (doubletRep N y X ^ 2)
      = trace (weak X ^ 2) + (I * abelian X) ^ 2 * (2 * y ^ 2) := by
  rw [doubletRep_apply, trace_add_smul_one_sq, trace_weak, Fintype.card_fin]
  push_cast
  ring

/-- The trace of the square of a generator on one generation. -/
theorem trace_smRep_sq (h : Hypercharges) (X : GaugeLie N) :
    trace (smRep N h X ^ 2)
      = 4 * trace (colour X ^ 2) + (N + 1) * trace (weak X ^ 2)
        + (I * abelian X) ^ 2
          * (2 * N * h.q ^ 2 + N * h.u ^ 2 + N * h.d ^ 2 + 2 * h.l ^ 2 + h.e ^ 2) := by
  simp only [smRep, trace_blockSum_pow, trace_quarkDoubletRep_sq, trace_antiquarkRep_sq,
    trace_doubletRep_sq, trace_phaseRep_sq, Fintype.card_fin, Nat.cast_one, one_mul]
  ring

/-! ### The indices -/

/-- One generation has the colour index `2`: two quarks in `N` and two in `N̄`. -/
theorem isColourIndex_smRep (h : Hypercharges) : IsColourIndex (smRep N h) 2 := fun X hw ha => by
  rw [trace_smRep_sq, hw, ha]
  simp only [zero_pow two_ne_zero, trace_zero, ofReal_zero, mul_zero, zero_mul, add_zero]
  push_cast
  ring

/-- One generation has the weak index `(N + 1)/2`: `N` quark doublets and a lepton doublet. -/
theorem isWeakIndex_smRep (h : Hypercharges) : IsWeakIndex (smRep N h) ((N + 1) / 2) :=
  fun X hc ha => by
    rw [trace_smRep_sq, hc, ha]
    simp only [zero_pow two_ne_zero, trace_zero, ofReal_zero, mul_zero, zero_mul, add_zero,
      zero_add]
    push_cast
    ring

private theorem abelian_one : abelian ((0, 0, 1) : GaugeLie N) = 1 := rfl

private theorem colour_one : colour ((0, 0, 1) : GaugeLie N) = 0 := rfl

private theorem weak_one : weak ((0, 0, 1) : GaugeLie N) = 0 := rfl

theorem hyperchargeSquareSum_smRep (h : Hypercharges) :
    hyperchargeSquareSum (smRep N h)
      = 2 * N * h.q ^ 2 + N * h.u ^ 2 + N * h.d ^ 2 + 2 * h.l ^ 2 + h.e ^ 2 := by
  have e : trace (smRep N h (0, 0, 1) ^ 2)
      = (-(2 * N * h.q ^ 2 + N * h.u ^ 2 + N * h.d ^ 2 + 2 * h.l ^ 2 + h.e ^ 2 : ℝ) : ℂ) := by
    rw [trace_smRep_sq, colour_one, weak_one, abelian_one, ofReal_one, mul_one, I_sq]
    simp [zero_pow two_ne_zero]
  rw [hyperchargeSquareSum, e, neg_re, ofReal_re, neg_neg]

/-- The Higgs doublet: colour singlet, weak index `1/2`, `∑ y² = 2 y²`. -/
theorem isColourIndex_doubletRep (y : ℝ) : IsColourIndex (doubletRep N y) 0 := fun X hw ha => by
  rw [trace_doubletRep_sq, hw, ha]
  simp

theorem isWeakIndex_doubletRep (y : ℝ) : IsWeakIndex (doubletRep N y) (1 / 2) := fun X _ ha => by
  rw [trace_doubletRep_sq, ha]
  push_cast
  ring

theorem hyperchargeSquareSum_doubletRep (y : ℝ) :
    hyperchargeSquareSum (doubletRep N y) = 2 * y ^ 2 := by
  rw [hyperchargeSquareSum, trace_doubletRep_sq, weak_one, abelian_one, zero_pow two_ne_zero,
    trace_zero, ofReal_one, mul_one, I_sq, zero_add, neg_one_mul, neg_re, neg_neg]
  norm_cast

/-- For `N ≥ 2` the algebra `su(N)` has an element with `tr X² = -2`. -/
private theorem exists_trace_sq_eq (hN : 2 ≤ N) :
    ∃ A : (specialUnitaryAlgebra N).carrier, trace ((A : CMatrix N) ^ 2) = -2 := by
  set i : Fin N := ⟨0, by lia⟩ with hi
  set j : Fin N := ⟨1, by lia⟩ with hj
  have hij : i ≠ j := by simp [hi, hj]
  set d : Fin N → ℂ := Pi.single i I - Pi.single j I with hd
  have hmem : diagonal d ∈ (specialUnitaryAlgebra N).carrier := by
    refine mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩
    · have hsd : star d = -d := by
        rw [hd, star_sub, ← Pi.single_star, ← Pi.single_star, star_def, conj_I, Pi.single_neg,
          Pi.single_neg]
        abel
      rw [star_eq_conjTranspose, diagonal_conjTranspose, hsd]
      exact (diagonal_neg d).symm
    · simp [trace_diagonal, hd, Finset.sum_sub_distrib]
  refine ⟨⟨diagonal d, hmem⟩, ?_⟩
  have hsq : ∀ k, d k ^ 2 = -((Pi.single i 1 : Fin N → ℂ) k + (Pi.single j 1 : Fin N → ℂ) k) :=
      fun k => by
    simp only [hd, Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    all_goals simp [I_sq]
  rw [diagonal_pow, trace_diagonal]
  simp only [Pi.pow_apply, hsq, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_pi_single', Finset.mem_univ, ite_true]
  norm_num

private theorem eq_of_two_mul_neg_two {T T' : ℝ} (e : (2 * T : ℂ) * -2 = 2 * T' * -2) :
    T = T' := by
  exact_mod_cast mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ (by norm_num) e)

/-- The colour index is determined by the representation, for `N ≥ 2`. -/
theorem IsColourIndex.unique {ρ : GaugeLie N →ₗ[ℝ] Matrix n n ℂ} {T T' : ℝ}
    (h : IsColourIndex ρ T) (h' : IsColourIndex ρ T') (hN : 2 ≤ N) : T = T' := by
  obtain ⟨A, hA⟩ := exists_trace_sq_eq hN
  have hc : trace (colour ((A, 0, 0) : GaugeLie N) ^ 2) = -2 := hA
  have e := (h (A, 0, 0) rfl rfl).symm.trans (h' (A, 0, 0) rfl rfl)
  rw [hc] at e
  exact eq_of_two_mul_neg_two e

/-- The weak index is determined by the representation. -/
theorem IsWeakIndex.unique {ρ : GaugeLie N →ₗ[ℝ] Matrix n n ℂ} {T T' : ℝ}
    (h : IsWeakIndex ρ T) (h' : IsWeakIndex ρ T') : T = T' := by
  obtain ⟨B, hB⟩ := exists_trace_sq_eq (N := 2) le_rfl
  have hc : trace (weak ((0, B, 0) : GaugeLie N) ^ 2) = -2 := hB
  have e := (h (0, B, 0) rfl rfl).symm.trans (h' (0, B, 0) rfl rfl)
  rw [hc] at e
  exact eq_of_two_mul_neg_two e

/-! ### Quantum chromodynamics -/

/-- A quark field `q` in `N` and the field `q^c` in `N̄` have together the colour index `1`. -/
theorem isColourIndex_quark (y : ℝ) :
    IsColourIndex (colour (N := N)) (1 / 2) ∧ IsColourIndex (antiquarkRep N y) (1 / 2) := by
  refine ⟨fun X _ _ => ?_, fun X _ ha => ?_⟩
  · push_cast
    ring
  · rw [trace_antiquarkRep_sq, ha]
    push_cast
    ring

/-- **Quantum chromodynamics** with `nf` flavours, each with a field in `N` and one in `N̄`, whose
indices are `T` and `T'`: `b = -(11 N - 2 nf)/3`. -/
theorem qcd_coefficient {T T' y : ℝ} (hT : IsColourIndex (colour (N := N)) T)
    (hT' : IsColourIndex (antiquarkRep N y) T') (hN : 2 ≤ N) (nf : ℕ) :
    runningCoefficient N (nf * (T + T')) 0 = -(11 * N - 2 * nf) / 3 := by
  rw [hT.unique (isColourIndex_quark y).1 hN, hT'.unique (isColourIndex_quark y).2 hN,
    runningCoefficient]
  ring

/-- **Asymptotic freedom** holds exactly for `2 nf < 11 N`. -/
theorem qcd_coefficient_neg_iff {T T' y : ℝ} (hT : IsColourIndex (colour (N := N)) T)
    (hT' : IsColourIndex (antiquarkRep N y) T') (hN : 2 ≤ N) (nf : ℕ) :
    runningCoefficient N (nf * (T + T')) 0 < 0 ↔ 2 * nf < 11 * N := by
  rw [qcd_coefficient hT hT' hN, div_lt_iff₀ three_pos, zero_mul, neg_lt_zero, sub_pos]
  exact_mod_cast Iff.rfl

/-- With three colours: asymptotic freedom for at most 16 flavours. -/
theorem qcd_three_colours_neg_iff {T T' y : ℝ} (hT : IsColourIndex (colour (N := 3)) T)
    (hT' : IsColourIndex (antiquarkRep 3 y) T') (nf : ℕ) :
    runningCoefficient 3 (nf * (T + T')) 0 < 0 ↔ nf ≤ 16 := by
  have h := qcd_coefficient_neg_iff hT hT' (by norm_num) nf
  rw [Nat.cast_ofNat] at h
  rw [h]
  lia

/-! ### The Standard Model -/

/-- **The coefficients of the Standard Model** with three generations and one Higgs doublet, for
the indices `T₃`, `T₂` of a generation and `S₃`, `S₂` of the Higgs doublet: `b₃ = -7`,
`b₂ = -19/6`, `b₁ = 41/10`. The factor `3/5` is the normalization of the hypercharge in
`SU(5)`. -/
theorem standardModel_coefficients {T₃ T₂ S₃ S₂ : ℝ}
    (hT₃ : IsColourIndex (smRep 3 standardHypercharges) T₃)
    (hT₂ : IsWeakIndex (smRep 3 standardHypercharges) T₂)
    (hS₃ : IsColourIndex (doubletRep 3 (1 / 2)) S₃) (hS₂ : IsWeakIndex (doubletRep 3 (1 / 2)) S₂) :
    runningCoefficient 3 (3 * T₃) S₃ = -7 ∧
      runningCoefficient 2 (3 * T₂) S₂ = -(19 / 6) ∧
      runningCoefficient 0 (3 * (3 / 5 * hyperchargeSquareSum (smRep 3 standardHypercharges)))
        (3 / 5 * hyperchargeSquareSum (doubletRep 3 (1 / 2))) = 41 / 10 := by
  rw [hT₃.unique (isColourIndex_smRep _) (by norm_num), hT₂.unique (isWeakIndex_smRep _),
    hS₃.unique (isColourIndex_doubletRep _) (by norm_num), hS₂.unique (isWeakIndex_doubletRep _),
    hyperchargeSquareSum_smRep, hyperchargeSquareSum_doubletRep]
  norm_num [runningCoefficient, standardHypercharges]

end PhysicsMath.ParticlePhysics.Unification
