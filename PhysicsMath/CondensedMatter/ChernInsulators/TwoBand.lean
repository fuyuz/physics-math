module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Mathematics.SigmaDot
public import PhysicsMath.CondensedMatter.ChernInsulators.Basic

/-!
# Two-band Hamiltonians `H(k) = d(k) · σ`

With two orbitals per cell every Bloch Hamiltonian is, up to a multiple of the identity which does
not change the states, `H(k) = d₁σ_x + d₂σ_y + d₃σ_z`. Its energies are `±|d(k)|`, so the spectrum
is gapped exactly if `d(k) ≠ 0` for all `k`. The lower band has the projection
`P = (1 - n·σ) / 2` with `n = d / |d|`, its Berry curvature is `-(i/2) n·(∂₁n × ∂₂n)`, and hence
`C = -(1 / 4π) ∫∫ n·(∂₁n × ∂₂n)`: minus the number of times `n` wraps around the sphere.

## Physical assumptions
Non-interacting electrons, two orbitals per cell. The function `d` is an input.

## Main definitions
- `twoBandHamiltonian d`: `d(k) · σ`
- `lowerBand d`: the projection `(1 - n·σ) / 2`
- `IsGappedTwoBand d`: `d` is `C²`, of period `2π` and nowhere zero
- `northFrame`, `southFrame`: smooth Bloch states away from one of the poles of the sphere

## Main results
- `twoBandHamiltonian_mul_lowerBand`: `lowerBand d` projects on states of energy `-|d|`
- `IsGappedTwoBand.isBand`: the lower band is a band
- `IsGappedTwoBand.berryCurvature_eq`: the curvature is `-(i/2) n·(∂₁n × ∂₂n)`
- `IsGappedTwoBand.chernNumber_eq`: `C = -(1 / 4π) ∫∫ n·(∂₁n × ∂₂n)`
- `IsGappedTwoBand.chernNumber_eq_zero_of_north`, `..._of_south`: `C = 0` if `n` avoids a pole
- `exists_gap_closing`: two phases with different `C` cannot be connected without closing the gap

## References
- X.-L. Qi, Y.-S. Wu, S.-C. Zhang, Phys. Rev. B **74**, 085308 (2006)
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, Ch. 6
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators

open Matrix Set Complex
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate ContDiff Topology

/-- The matrix `v · σ = v₁σ_x + v₂σ_y + v₃σ_z`. -/
noncomputable def pauliVector (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 2 : ℂ), v 0 - I * v 1; v 0 + I * v 1, -(v 2 : ℂ)]

/-- `v · σ` is the matrix `sigmaDot v` of `Mathematics/SigmaDot.lean`. -/
theorem pauliVector_eq_sigmaDot (v : Fin 3 → ℝ) : pauliVector v = sigmaDot v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaDot, pauliVector, pauliSigma, Fin.sum_univ_three, mul_comm I, sub_eq_add_neg]

/-- `v · σ` in terms of the Pauli matrices `pauliSigma` of `Mathematics/PauliMatrices.lean`. -/
theorem pauliVector_eq_sum (v : Fin 3 → ℝ) : pauliVector v = ∑ i, (v i : ℂ) • pauliSigma i :=
  pauliVector_eq_sigmaDot v

theorem isHermitian_pauliVector (v : Fin 3 → ℝ) : (pauliVector v).IsHermitian := by
  rw [pauliVector_eq_sigmaDot]
  exact conjTranspose_sigmaDot v

theorem pauliVector_mul_self (v : Fin 3 → ℝ) :
    pauliVector v * pauliVector v = ((∑ i, v i ^ 2 : ℝ) : ℂ) • 1 := by
  rw [pauliVector_eq_sigmaDot, sigmaDot_mul_self, radiusSq]

/-- The **two-band Bloch Hamiltonian** `H(k) = d(k) · σ`. -/
noncomputable def twoBandHamiltonian (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVector (d k)

/-- The length `|d(k)|`. The energies of `d(k) · σ` are `±|d(k)|`. -/
noncomputable def dNorm (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : ℝ := √(∑ i, d k i ^ 2)

/-- The unit vector `n = d / |d|`. -/
noncomputable def unitVector (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => d k i / dNorm d k

/-- The derivative of `n` in the direction `e`. -/
noncomputable def unitVectorDeriv (d : ℝ × ℝ → Fin 3 → ℝ) (e k : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ (fun q => unitVector d q i) k e

/-- The projection `P = (1 - n · σ) / 2` on the band of energy `-|d|`. -/
noncomputable def lowerBand (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 - pauliVector (unitVector d k))

/-- A gapped two-band model: `d(k)` is `C²`, has period `2π` and never vanishes. -/
structure IsGappedTwoBand (d : ℝ × ℝ → Fin 3 → ℝ) : Prop where
  /-- The components of `d` are twice continuously differentiable. -/
  smooth : ∀ i, ContDiff ℝ 2 fun k => d k i
  /-- **The gap is open**: `d(k) ≠ 0`. -/
  ne_zero : ∀ k, d k ≠ 0
  /-- Period `2π` in the first component of the momentum. -/
  periodic_fst : ∀ k, d (k + (2 * π, 0)) = d k
  /-- Period `2π` in the second component of the momentum. -/
  periodic_snd : ∀ k, d (k + (0, 2 * π)) = d k

variable {d : ℝ × ℝ → Fin 3 → ℝ}

theorem sum_sq_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
    exact pow_two_pos_of_ne_zero hi⟩

/-! ### Derivatives at a point where the gap is open -/

section Pointwise

variable {k : ℝ × ℝ} (hd : ∀ i, DifferentiableAt ℝ (fun q => d q i) k) (h0 : d k ≠ 0)
include hd h0

theorem differentiableAt_dNorm : DifferentiableAt ℝ (dNorm d) k :=
  (DifferentiableAt.fun_sum fun i _ => (hd i).pow 2).sqrt (sum_sq_pos h0).ne'

theorem differentiableAt_unitVector (i : Fin 3) :
    DifferentiableAt ℝ (fun q => unitVector d q i) k :=
  (hd i).fun_mul ((differentiableAt_dNorm hd h0).inv
    (Real.sqrt_pos.2 (sum_sq_pos h0)).ne')

/-- The derivative of `n = d / |d|`. -/
theorem unitVectorDeriv_apply (e : ℝ × ℝ) (i : Fin 3) :
    unitVectorDeriv d e k i = fderiv ℝ (fun q => d q i) k e / dNorm d k
      - d k i * (∑ j, d k j * fderiv ℝ (fun q => d q j) k e) / dNorm d k ^ 3 := by
  have hr : (dNorm d k) ≠ 0 := (Real.sqrt_pos.2 (sum_sq_pos h0)).ne'
  have hsq : HasFDerivAt (fun q => ∑ j, d q j ^ 2)
      (∑ j, (2 * d k j) • fderiv ℝ (fun q => d q j) k) k :=
    HasFDerivAt.fun_sum fun j _ => by
      simpa using (hd j).hasFDerivAt.pow 2
  have hN : HasFDerivAt (dNorm d) ((1 / (2 * dNorm d k))
      • ∑ j, (2 * d k j) • fderiv ℝ (fun q => d q j) k) k :=
    hsq.sqrt (sum_sq_pos h0).ne'
  have h := (hd i).hasFDerivAt.mul ((hasDerivAt_inv hr).comp_hasFDerivAt k hN)
  have h' : HasFDerivAt (fun q => unitVector d q i) _ k := h
  rw [unitVectorDeriv, h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
    Function.comp_apply, mul_assoc (2 : ℝ), ← Finset.mul_sum]
  field_simp
  ring

/-- `∂P = -(∂n)·σ / 2` for the projection on the lower band. -/
theorem matrixDeriv_lowerBand_of_differentiableAt (e : ℝ × ℝ) :
    matrixDeriv e (lowerBand d) k = -(2 : ℂ)⁻¹ • pauliVector (unitVectorDeriv d e k) := by
  ext a b
  have h : HasFDerivAt (fun q => lowerBand d q a b)
      ((2 : ℂ)⁻¹ • -(∑ j, (pauliSigma j a b) •
        ofRealCLM.comp (fderiv ℝ (fun q => unitVector d q j) k))) k := by
    have hs : HasFDerivAt (fun q => ∑ j, (unitVector d q j : ℂ) * pauliSigma j a b)
        (∑ j, (pauliSigma j a b) •
          ofRealCLM.comp (fderiv ℝ (fun q => unitVector d q j) k)) k :=
      HasFDerivAt.fun_sum fun j _ =>
        (ofRealCLM.hasFDerivAt.comp k
          (differentiableAt_unitVector hd h0 j).hasFDerivAt).mul_const _
    refine ((hs.const_sub ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)).const_mul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp only [lowerBand, pauliVector_eq_sum, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.sum_apply, smul_eq_mul]
  rw [matrixDeriv_apply, h.fderiv, pauliVector_eq_sum]
  simp only [unitVectorDeriv, _root_.smul_apply, _root_.neg_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  rw [neg_mul, mul_neg]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _))

/-- **The Berry curvature of the lower band** is `-(i/2) n · (∂₁n × ∂₂n)` wherever `d` is
differentiable and not zero. -/
theorem berryCurvature_lowerBand :
    berryCurvature (lowerBand d) k = -(I / 2) * (unitVector d k ⬝ᵥ
      crossProduct (unitVectorDeriv d (1, 0) k) (unitVectorDeriv d (0, 1) k) : ℝ) := by
  rw [berryCurvature, projectionCurvature, matrixDeriv_lowerBand_of_differentiableAt hd h0,
    matrixDeriv_lowerBand_of_differentiableAt hd h0, lowerBand]
  generalize unitVector d k = v
  generalize unitVectorDeriv d (1, 0) k = a
  generalize unitVectorDeriv d (0, 1) k = b
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliVector, cross_apply,
    dotProduct, Fin.sum_univ_three]
  ring_nf

end Pointwise

namespace IsGappedTwoBand

theorem dNorm_pos (hd : IsGappedTwoBand d) (k : ℝ × ℝ) : 0 < dNorm d k :=
  Real.sqrt_pos.2 (sum_sq_pos (hd.ne_zero k))

theorem dNorm_sq (k : ℝ × ℝ) : dNorm d k ^ 2 = ∑ i, d k i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem contDiff_dNorm (hd : IsGappedTwoBand d) : ContDiff ℝ 2 (dNorm d) :=
  (ContDiff.sum fun i _ => (hd.smooth i).pow 2).sqrt fun k => (sum_sq_pos (hd.ne_zero k)).ne'

theorem contDiff_unitVector (hd : IsGappedTwoBand d) (i : Fin 3) :
    ContDiff ℝ 2 fun k => unitVector d k i :=
  (hd.smooth i).div hd.contDiff_dNorm fun k => (hd.dNorm_pos k).ne'

theorem sum_unitVector_sq (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    ∑ i, unitVector d k i ^ 2 = 1 := by
  simp only [unitVector, div_pow, ← Finset.sum_div, ← dNorm_sq]
  exact div_self (pow_ne_zero 2 (hd.dNorm_pos k).ne')

theorem smooth_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (lowerBand d) k := by
  have h : ∀ i, ContDiffAt ℝ 2 (fun q => (unitVector d q i : ℂ)) k := fun i =>
    ofRealCLM.contDiff.contDiffAt.comp k (hd.contDiff_unitVector i).contDiffAt
  have hp : SmoothMatrixAt 2 (fun q => pauliVector (unitVector d q)) k := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact h 2
    · exact (h 0).sub (contDiffAt_const.mul (h 1))
    · exact (h 0).add (contDiffAt_const.mul (h 1))
    · exact (h 2).neg
  intro i j
  exact contDiffAt_const.mul (((smoothMatrixAt_const 1).sub hp) i j)

/-- **The lower band of a gapped two-band model is a band.** -/
theorem isBand (hd : IsGappedTwoBand d) : IsBand (lowerBand d) where
  smooth := hd.smooth_lowerBand
  idem k := by
    have h : pauliVector (unitVector d k) * pauliVector (unitVector d k) = 1 := by
      rw [pauliVector_mul_self, hd.sum_unitVector_sq, ofReal_one, one_smul]
    rw [lowerBand, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, h]
    module
  periodic_fst k := by
    have h : unitVector d (k + (2 * π, 0)) = unitVector d k := by
      funext i
      simp only [unitVector, dNorm, hd.periodic_fst]
    rw [lowerBand, lowerBand, h]
  periodic_snd k := by
    have h : unitVector d (k + (0, 2 * π)) = unitVector d k := by
      funext i
      simp only [unitVector, dNorm, hd.periodic_snd]
    rw [lowerBand, lowerBand, h]
  isHermitian k := by
    rw [Matrix.IsHermitian, lowerBand, Matrix.conjTranspose_smul,
      (isHermitian_one.sub (isHermitian_pauliVector _)).eq]
    simp

/-- The states of the lower band have the energy `-|d|`. -/
theorem twoBandHamiltonian_mul_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    twoBandHamiltonian d k * lowerBand d k = -(dNorm d k : ℂ) • lowerBand d k := by
  have h : twoBandHamiltonian d k = (dNorm d k : ℂ) • pauliVector (unitVector d k) := by
    have h0 : (dNorm d k : ℂ) ≠ 0 := by exact_mod_cast (hd.dNorm_pos k).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoBandHamiltonian, pauliVector, unitVector] <;> field_simp
  have h2 : pauliVector (unitVector d k) * pauliVector (unitVector d k) = 1 := by
    rw [pauliVector_mul_self, hd.sum_unitVector_sq, ofReal_one, one_smul]
  rw [h, lowerBand, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h2]
  module

theorem matrixDeriv_lowerBand (hd : IsGappedTwoBand d) (e k : ℝ × ℝ) :
    matrixDeriv e (lowerBand d) k = -(2 : ℂ)⁻¹ • pauliVector (unitVectorDeriv d e k) :=
  matrixDeriv_lowerBand_of_differentiableAt
    (fun i => (hd.smooth i).differentiable two_ne_zero k) (hd.ne_zero k) e

/-- **The Berry curvature of the lower band** is `-(i/2) n · (∂₁n × ∂₂n)`. -/
theorem berryCurvature_eq (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    berryCurvature (lowerBand d) k = -(I / 2) * (unitVector d k ⬝ᵥ
      crossProduct (unitVectorDeriv d (1, 0) k) (unitVectorDeriv d (0, 1) k) : ℝ) :=
  berryCurvature_lowerBand (fun i => (hd.smooth i).differentiable two_ne_zero k) (hd.ne_zero k)

/-- **The Chern number of the lower band** is `-(1 / 4π) ∫∫ n · (∂₁n × ∂₂n)`. -/
theorem chernNumber_eq (hd : IsGappedTwoBand d) :
    chernNumber (lowerBand d) = -(4 * π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      ((unitVector d (x, y) ⬝ᵥ crossProduct (unitVectorDeriv d (1, 0) (x, y))
        (unitVectorDeriv d (0, 1) (x, y)) : ℝ) : ℂ) := by
  rw [chernNumber_eq_integral]
  simp only [hd.berryCurvature_eq, intervalIntegral.integral_const_mul]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

end IsGappedTwoBand

/-! ### Bloch states of the lower band -/

/-- The frame of a single Bloch state `u`, not necessarily normalized, with the projection
`u u† / (u† u)`. -/
noncomputable def vectorFrame {n : Type*} [Fintype n] {P : ℝ × ℝ → Matrix n n ℂ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (u : ℝ × ℝ → n → ℂ) (N : ℝ × ℝ → ℝ)
    (hu : ∀ k ∈ U, ∀ i, ContDiffAt ℝ 2 (fun q => u q i) k) (hN : ∀ k ∈ U, ContDiffAt ℝ 2 N k)
    (hN0 : ∀ k ∈ U, N k ≠ 0) (hnorm : ∀ k ∈ U, ∑ i, conj (u k i) * u k i = N k)
    (hproj : ∀ k ∈ U, ∀ i j, u k i * conj (u k j) / N k = P k i j) : ProjectionFrame P U 1 where
  V k := Matrix.of fun i _ => u k i
  W k := Matrix.of fun _ j => conj (u k j) / N k
  isOpen := hU
  smooth_V k hk i _ := hu k hk i
  smooth_W k hk _ j := by
    refine ContDiffAt.mul (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k (hu k hk j)) ?_
    exact (ofRealCLM.contDiff.contDiffAt.comp k (hN k hk)).inv (ofReal_ne_zero.2 (hN0 k hk))
  left_inv k hk := by
    ext a b
    have h0 : (N k : ℂ) ≠ 0 := ofReal_ne_zero.2 (hN0 k hk)
    obtain rfl : a = b := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq, div_mul_eq_mul_div,
      ← Finset.sum_div, hnorm k hk, div_self h0]
  proj k hk := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, ← hproj k hk, mul_div_assoc]

/-- The Bloch state `(d₁ - i d₂, -(d₃ + |d|))`, which vanishes only where `n` is the south pole. -/
noncomputable def northState (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Fin 2 → ℂ :=
  ![d k 0 - I * d k 1, -(d k 2 + dNorm d k)]

/-- The Bloch state `(d₃ - |d|, d₁ + i d₂)`, which vanishes only where `n` is the north pole. -/
noncomputable def southState (d : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Fin 2 → ℂ :=
  ![d k 2 - dNorm d k, d k 0 + I * d k 1]

namespace IsGappedTwoBand

theorem contDiffAt_ofReal_d (hd : IsGappedTwoBand d) (i : Fin 3) (k : ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q => (d q i : ℂ)) k :=
  ofRealCLM.contDiff.contDiffAt.comp k (hd.smooth i).contDiffAt

theorem contDiffAt_ofReal_dNorm (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q => (dNorm d q : ℂ)) k :=
  ofRealCLM.contDiff.contDiffAt.comp k hd.contDiff_dNorm.contDiffAt

/-- The frame given by `northState`, where `|d| + d₃ > 0`. -/
noncomputable def northFrame (hd : IsGappedTwoBand d) :
    ProjectionFrame (lowerBand d) {k | 0 < dNorm d k + d k 2} 1 :=
  vectorFrame (isOpen_lt continuous_const
      (hd.contDiff_dNorm.continuous.add (hd.smooth 2).continuous)) (northState d)
    (fun k => 2 * dNorm d k * (dNorm d k + d k 2))
    (fun k _ i => by
      fin_cases i
      · exact (hd.contDiffAt_ofReal_d 0 k).sub (contDiffAt_const.mul (hd.contDiffAt_ofReal_d 1 k))
      · exact ((hd.contDiffAt_ofReal_d 2 k).add (hd.contDiffAt_ofReal_dNorm k)).neg)
    (fun k _ => (contDiffAt_const.mul hd.contDiff_dNorm.contDiffAt).mul
      (hd.contDiff_dNorm.contDiffAt.add (hd.smooth 2).contDiffAt))
    (fun k hk => (mul_pos (mul_pos two_pos (hd.dNorm_pos k)) hk).ne')
    (fun k _ => by
      have h := dNorm_sq (d := d) k
      rw [Fin.sum_univ_three] at h
      have h' : (dNorm d k : ℂ) ^ 2 = (d k 0 : ℂ) ^ 2 + (d k 1) ^ 2 + (d k 2) ^ 2 := by
        exact_mod_cast h
      simp [northState, Fin.sum_univ_two]
      ring_nf
      rw [I_sq, h']
      ring)
    (fun k hk i j => by
      have h := dNorm_sq (d := d) k
      rw [Fin.sum_univ_three] at h
      have h' : (dNorm d k : ℂ) ^ 2 = (d k 0 : ℂ) ^ 2 + (d k 1) ^ 2 + (d k 2) ^ 2 := by
        exact_mod_cast h
      have h0 : (dNorm d k : ℂ) ≠ 0 := by exact_mod_cast (hd.dNorm_pos k).ne'
      have h1 : (dNorm d k : ℂ) + d k 2 ≠ 0 := by exact_mod_cast (ne_of_gt hk)
      have h2 : ((2 * dNorm d k * (dNorm d k + d k 2) : ℝ) : ℂ) ≠ 0 := by
        push_cast
        exact mul_ne_zero (mul_ne_zero two_ne_zero h0) h1
      rw [div_eq_iff h2]
      fin_cases i <;> fin_cases j <;>
        simp [northState, lowerBand, pauliVector, unitVector] <;> field_simp <;> ring_nf
      rw [I_sq, h']
      ring)

/-- The frame given by `southState`, where `|d| - d₃ > 0`. -/
noncomputable def southFrame (hd : IsGappedTwoBand d) :
    ProjectionFrame (lowerBand d) {k | 0 < dNorm d k - d k 2} 1 :=
  vectorFrame (isOpen_lt continuous_const
      (hd.contDiff_dNorm.continuous.sub (hd.smooth 2).continuous)) (southState d)
    (fun k => 2 * dNorm d k * (dNorm d k - d k 2))
    (fun k _ i => by
      fin_cases i
      · exact (hd.contDiffAt_ofReal_d 2 k).sub (hd.contDiffAt_ofReal_dNorm k)
      · exact (hd.contDiffAt_ofReal_d 0 k).add (contDiffAt_const.mul (hd.contDiffAt_ofReal_d 1 k)))
    (fun k _ => (contDiffAt_const.mul hd.contDiff_dNorm.contDiffAt).mul
      (hd.contDiff_dNorm.contDiffAt.sub (hd.smooth 2).contDiffAt))
    (fun k hk => (mul_pos (mul_pos two_pos (hd.dNorm_pos k)) hk).ne')
    (fun k _ => by
      have h := dNorm_sq (d := d) k
      rw [Fin.sum_univ_three] at h
      have h' : (dNorm d k : ℂ) ^ 2 = (d k 0 : ℂ) ^ 2 + (d k 1) ^ 2 + (d k 2) ^ 2 := by
        exact_mod_cast h
      simp [southState, Fin.sum_univ_two]
      ring_nf
      rw [I_sq, h']
      ring)
    (fun k hk i j => by
      have h := dNorm_sq (d := d) k
      rw [Fin.sum_univ_three] at h
      have h' : (dNorm d k : ℂ) ^ 2 = (d k 0 : ℂ) ^ 2 + (d k 1) ^ 2 + (d k 2) ^ 2 := by
        exact_mod_cast h
      have h0 : (dNorm d k : ℂ) ≠ 0 := by exact_mod_cast (hd.dNorm_pos k).ne'
      have h1 : (dNorm d k : ℂ) - d k 2 ≠ 0 := by exact_mod_cast (ne_of_gt hk)
      have h2 : ((2 * dNorm d k * (dNorm d k - d k 2) : ℝ) : ℂ) ≠ 0 := by
        push_cast
        exact mul_ne_zero (mul_ne_zero two_ne_zero h0) h1
      rw [div_eq_iff h2]
      fin_cases i <;> fin_cases j <;>
        simp [southState, lowerBand, pauliVector, unitVector] <;> field_simp <;> ring_nf
      rw [I_sq, h']
      ring)

/-- If `n` never reaches the south pole, then `C = 0`. -/
theorem chernNumber_eq_zero_of_north (hd : IsGappedTwoBand d)
    (h : ∀ k, 0 < dNorm d k + d k 2) : chernNumber (lowerBand d) = 0 := by
  have per : ∀ τ, (∀ k, d (k + τ) = d k) → (∀ k, hd.northFrame.V (k + τ) = hd.northFrame.V k)
      ∧ ∀ k, hd.northFrame.W (k + τ) = hd.northFrame.W k := by
    intro τ hτ
    have hn : ∀ k, dNorm d (k + τ) = dNorm d k := fun k => by simp only [dNorm, hτ]
    have hs : ∀ k, northState d (k + τ) = northState d k := fun k => by
      simp only [northState, hτ, hn]
    constructor <;> intro k <;> ext i j <;> simp [northFrame, vectorFrame, hs, hn, hτ]
  exact chernIntegral_eq_zero_of_frame hd.northFrame h (per _ hd.periodic_fst).1
    (per _ hd.periodic_snd).1 (per _ hd.periodic_fst).2 (per _ hd.periodic_snd).2

/-- If `n` never reaches the north pole, then `C = 0`. -/
theorem chernNumber_eq_zero_of_south (hd : IsGappedTwoBand d)
    (h : ∀ k, 0 < dNorm d k - d k 2) : chernNumber (lowerBand d) = 0 := by
  have per : ∀ τ, (∀ k, d (k + τ) = d k) → (∀ k, hd.southFrame.V (k + τ) = hd.southFrame.V k)
      ∧ ∀ k, hd.southFrame.W (k + τ) = hd.southFrame.W k := by
    intro τ hτ
    have hn : ∀ k, dNorm d (k + τ) = dNorm d k := fun k => by simp only [dNorm, hτ]
    have hs : ∀ k, southState d (k + τ) = southState d k := fun k => by
      simp only [southState, hτ, hn]
    constructor <;> intro k <;> ext i j <;> simp [southFrame, vectorFrame, hs, hn, hτ]
  exact chernIntegral_eq_zero_of_frame hd.southFrame h (per _ hd.periodic_fst).1
    (per _ hd.periodic_snd).1 (per _ hd.periodic_fst).2 (per _ hd.periodic_snd).2

/-- The derivative of `n = d / |d|`. -/
theorem unitVectorDeriv_eq (hd : IsGappedTwoBand d) (e k : ℝ × ℝ) (i : Fin 3) :
    unitVectorDeriv d e k i = fderiv ℝ (fun q => d q i) k e / dNorm d k
      - d k i * (∑ j, d k j * fderiv ℝ (fun q => d q j) k e) / dNorm d k ^ 3 :=
  unitVectorDeriv_apply (fun j => (hd.smooth j).differentiable two_ne_zero k) (hd.ne_zero k) e i

end IsGappedTwoBand

/-- **The gap has to close between phases with different Chern numbers**: let `d s`, `s ∈ [0, 1]`,
be a family of smooth periodic two-band Hamiltonians which, together with its first derivatives,
depends continuously on `s`. If the gap is open at both ends and the Chern numbers differ there,
then `d s k = 0` for some `s` and `k`. -/
theorem exists_gap_closing {d : ℝ → ℝ × ℝ → Fin 3 → ℝ}
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ContDiff ℝ 2 fun k => d s k i)
    (hp₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, d s (k + (2 * π, 0)) = d s k)
    (hp₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, d s (k + (0, 2 * π)) = d s k)
    (h0 : ∀ i, ContinuousOn (fun z : ℝ × (ℝ × ℝ) => d z.1 z.2 i) (Icc 0 1 ×ˢ univ))
    (h1 : ∀ e : ℝ × ℝ, ∀ i, ContinuousOn
      (fun z : ℝ × (ℝ × ℝ) => fderiv ℝ (fun k => d z.1 k i) z.2 e) (Icc 0 1 ×ˢ univ))
    (hC : chernNumber (lowerBand (d 0)) ≠ chernNumber (lowerBand (d 1))) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ k, d s k = 0 := by
  by_contra! hne
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, IsGappedTwoBand (d s) := fun s h =>
    ⟨hs s h, hne s h, hp₁ s h, hp₂ s h⟩
  have hN : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => dNorm (d z.1) z.2) (Icc 0 1 ×ˢ univ) :=
    (continuousOn_finsetSum _ fun i _ => (h0 i).pow 2).sqrt
  have hN0 : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ)), dNorm (d z.1) z.2 ≠ 0 :=
    fun z hz => ((hd _ hz.1).dNorm_pos _).ne'
  have hu : ∀ i, ContinuousOn (fun z : ℝ × (ℝ × ℝ) => unitVector (d z.1) z.2 i)
      (Icc 0 1 ×ˢ univ) := fun i => (h0 i).div hN hN0
  have hu' : ∀ e i, ContinuousOn (fun z : ℝ × (ℝ × ℝ) => unitVectorDeriv (d z.1) e z.2 i)
      (Icc 0 1 ×ˢ univ) := by
    intro e i
    refine ContinuousOn.congr ?_ fun z hz => (hd _ hz.1).unitVectorDeriv_eq e z.2 i
    exact ((h1 e i).div hN hN0).sub
      (((h0 i).mul (continuousOn_finsetSum _ fun j _ => (h0 j).mul (h1 e j))).div (hN.pow 3)
        fun z hz => pow_ne_zero 3 (hN0 z hz))
  have hpauli : ∀ {v : ℝ × (ℝ × ℝ) → Fin 3 → ℝ},
      (∀ i, ContinuousOn (fun z => v z i) (Icc 0 1 ×ˢ univ)) →
      ∀ a b, ContinuousOn (fun z => pauliVector (v z) a b) (Icc 0 1 ×ˢ univ) := by
    intro v hv a b
    have h : ∀ i, ContinuousOn (fun z => (v z i : ℂ)) (Icc 0 1 ×ˢ univ) := fun i =>
      continuous_ofReal.comp_continuousOn (hv i)
    fin_cases a <;> fin_cases b
    · exact h 2
    · exact (h 0).sub (continuousOn_const.mul (h 1))
    · exact (h 0).add (continuousOn_const.mul (h 1))
    · exact (h 2).neg
  have hder : ∀ e a b, ContinuousOn
      (fun z : ℝ × (ℝ × ℝ) => matrixDeriv e (lowerBand (d z.1)) z.2 a b) (Icc 0 1 ×ˢ univ) := by
    intro e a b
    refine ContinuousOn.congr ?_ fun z hz => by rw [(hd _ hz.1).matrixDeriv_lowerBand]
    exact continuousOn_const.mul (hpauli (hu' e) a b)
  refine hC (chernNumber_eq_of_continuousOn (s := Icc (0 : ℝ) 1) isPreconnected_Icc
    (P := fun s => lowerBand (d s)) (fun s h => (hd s h).isBand) (fun a b => ?_) (hder _)
    (hder _) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one))
  exact continuousOn_const.mul (continuousOn_const.sub (hpauli hu a b))

end PhysicsMath.CondensedMatter.ChernInsulators
