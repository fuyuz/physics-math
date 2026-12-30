module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.AtomicPhysics.AtomsInFields.HydrogenStates
public import PhysicsMath.AtomicPhysics.Transitions.SelectionRules

/-!
# The linear Stark effect of the level `n = 2` of hydrogen

The four states `2s`, `2p_x`, `2p_y`, `2p_z` have the same energy `-1/8` (atomic units). In an
electric field `F` along `z` the atom is perturbed by `F z`. The matrix of `z` in these states has
only the two elements `⟨2s|z|2p_z⟩ = ⟨2p_z|z|2s⟩ = -3`, so the matrix of `Fz` has the eigenvalues
`±3F` and `0` (twice): in first order the level splits linearly in the field.

## Physical assumptions
The hydrogen atom in atomic units (`ħ = m = κ = 1`) and the perturbation `F z` of a constant
electric field are inputs that describe the system; the nucleus is at rest and the spin is left out.

The statement is about the matrix of the perturbation in the four states. That the eigenvalues of
this matrix are the first-order energy shifts is degenerate perturbation theory
(`QuantumMechanics/PerturbationTheory/Degenerate.lean`, proved there for finite dimension only); it
is not proved here for this unbounded operator, nor that the field leaves any eigenvalue at all.

## Main definitions
- `levelTwoState`: `2s`, `2p_x`, `2p_y`, `2p_z`, normalized and real
- `starkMatrix`: the matrix `⟨a|z|b⟩`

## Main results
- `orthonormal_levelTwoState`, `hamiltonian_levelTwoState`: four orthonormal eigenstates with
  `E = -1/8`
- `starkMatrix_eq`: **`⟨2s|z|2p_z⟩ = -3`, all other elements vanish**
- `hasEigenvalue_starkMatrix_iff`: **`F z` in the level has the eigenvalues `3F`, `-3F`, `0`**

## Not covered
That these four states span the eigenspace of `E = -1/8`, higher orders, the fine structure.

## References
- P. S. Epstein, *The Stark Effect from the Point of View of Schroedinger's Quantum Theory*,
  Phys. Rev. **28**, 695 (1926)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §77
-/

@[expose] public section

open MeasureTheory MvPolynomial Set Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace PhysicsMath.AtomicPhysics.AtomsInFields

open Mathematics QuantumMechanics QuantumMechanics.Hydrogen

/-- The normalization constant `1/√(8π)` of `2s`. -/
noncomputable def normS : ℝ := (√(8 * π))⁻¹

/-- The normalization constant `1/√(32π)` of `2p`. -/
noncomputable def normP : ℝ := (√(32 * π))⁻¹

private theorem sq_normS : normS ^ 2 = (8 * π)⁻¹ := by
  rw [normS, inv_pow, Real.sq_sqrt (by positivity)]

private theorem sq_normP : normP ^ 2 = (32 * π)⁻¹ := by
  rw [normP, inv_pow, Real.sq_sqrt (by positivity)]

private theorem normS_mul_normP : normS * normP = (16 * π)⁻¹ := by
  have h : √(8 * π) * √(32 * π) = 16 * π := by
    rw [← Real.sqrt_mul (by positivity), show 8 * π * (32 * π) = (16 * π) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [normS, normP, ← mul_inv, h]

private theorem radialProfile_two_zero (r : ℝ) :
    atomicHydrogen.radialProfile 2 0 r = (1 - r / 2) * Real.exp (-(r / 2)) := by
  have hα : atomicHydrogen.inverseRadius = 1 := by
    simp [HydrogenAtom.inverseRadius, atomicHydrogen,
      QuantumMechanics.ManyElectrons.oneElectronAtom]
  have h : laguerre 1 1 = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
    rw [laguerre, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [laguerreCoeff, monomial_zero_left, ← Polynomial.C_mul_X_eq_monomial, map_one]
    push_cast
    rw [show (1 * ((0 : ℝ) - 1) / ((0 + 1) * (0 + 1 + 1))) = -(1 / 2) by norm_num, map_neg]
    ring
  rw [HydrogenAtom.radialProfile, HydrogenAtom.radialPolynomial, hα,
    show 2 - 0 - 1 = 1 from rfl, show 2 * 0 + 1 = 1 from rfl, h]
  simp only [eval_comp, eval_sub, eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_ofNat]
  rw [show 2 * (1 / 2 : ℝ) * r = r by ring, show -(1 / 2 : ℝ) * r = -(r / 2) by ring]
  ring

private theorem radialProfile_two_one (r : ℝ) :
    atomicHydrogen.radialProfile 2 1 r = Real.exp (-(r / 2)) := by
  have hα : atomicHydrogen.inverseRadius = 1 := by
    simp [HydrogenAtom.inverseRadius, atomicHydrogen,
      QuantumMechanics.ManyElectrons.oneElectronAtom]
  have h : laguerre 0 3 = 1 := by
    rw [laguerre, Finset.sum_range_one]
    simp [laguerreCoeff]
  rw [HydrogenAtom.radialProfile, HydrogenAtom.radialPolynomial, hα,
    show 2 - 1 - 1 = 0 from rfl, show 2 * 1 + 1 = 3 from rfl, h]
  rw [one_comp, eval_one, one_mul, Nat.cast_ofNat,
    show -(1 / 2 : ℝ) * r = -(r / 2) by ring]

/-- The solid harmonics of the four states: `1`, `x`, `y`, `z`. -/
noncomputable def levelTwoHarmonic : Fin 4 → MvPolynomial (Fin 3) ℂ :=
  ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

/-- The angular momenta `l` of the four states. -/
def levelTwoDegree : Fin 4 → ℕ := ![0, 1, 1, 1]

theorem isSolidHarmonic_levelTwoHarmonic (a : Fin 4) :
    IsSolidHarmonic (levelTwoDegree a) (levelTwoHarmonic a) := by
  fin_cases a
  exacts [isSolidHarmonic_one, isSolidHarmonic_X 0, isSolidHarmonic_X 1, isSolidHarmonic_X 2]

/-- The radial parts of the four states, with the normalization. -/
noncomputable def levelTwoProfile : Fin 4 → ℝ → ℝ :=
  ![fun r => normS * ((1 - r / 2) * Real.exp (-(r / 2))), fun r => normP * Real.exp (-(r / 2)),
    fun r => normP * Real.exp (-(r / 2)), fun r => normP * Real.exp (-(r / 2))]

/-- **The four states of the level `n = 2`**: `2s = (1 - r/2) e^{-r/2}/√(8π)` and
`2p_j = x_j e^{-r/2}/√(32π)` for `j = x, y, z`, numbered `0, 1, 2, 3`. -/
noncomputable def levelTwoState (a : Fin 4) : L²(ℝ³) :=
  ((![normS, normP, normP, normP] a : ℝ) : ℂ)
    • atomicHydrogen.eigenstate atomicHydrogen_coupling_pos (n := 2) (l := levelTwoDegree a) two_pos
      (p := levelTwoHarmonic a) (isSolidHarmonic_levelTwoHarmonic a).isHomogeneous

private theorem levelTwoState_ae (a : Fin 4) :
    levelTwoState a =ᵐ[volume] radialFun (levelTwoHarmonic a) (levelTwoProfile a) := by
  filter_upwards [Lp.coeFn_smul ((![normS, normP, normP, normP] a : ℝ) : ℂ)
    (atomicHydrogen.eigenstate atomicHydrogen_coupling_pos (n := 2) (l := levelTwoDegree a) two_pos
      (p := levelTwoHarmonic a) (isSolidHarmonic_levelTwoHarmonic a).isHomogeneous),
    atomicHydrogen.eigenstate_ae atomicHydrogen_coupling_pos (n := 2) (l := levelTwoDegree a)
      two_pos
      (p := levelTwoHarmonic a) (isSolidHarmonic_levelTwoHarmonic a).isHomogeneous] with x h1 h2
  rw [levelTwoState, h1, Pi.smul_apply, h2, smul_eq_mul, radialFun, radialFun]
  fin_cases a <;>
    simp only [levelTwoProfile, levelTwoDegree, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, radialProfile_two_zero, radialProfile_two_one] <;>
    push_cast <;> ring

/-- **The four states are eigenstates with the energy `-1/8`**. -/
theorem hamiltonian_levelTwoState (a : Fin 4) :
    ∃ h : levelTwoState a ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, h⟩ = (-(1 / 8) : ℂ) • levelTwoState a := by
  have hl : levelTwoDegree a < 2 := by fin_cases a <;> simp [levelTwoDegree]
  obtain ⟨h, e⟩ := atomicHydrogen.hamiltonian_eigenstate atomicHydrogen_coupling_pos two_pos hl
    (isSolidHarmonic_levelTwoHarmonic a)
  have hE : ((atomicHydrogen.energyLevel 2 : ℝ) : ℂ) = -(1 / 8) := by
    have : atomicHydrogen.energyLevel 2 = -(1 / 8) := by
      rw [HydrogenAtom.energyLevel, atomicHydrogen,
        QuantumMechanics.ManyElectrons.groundStateEnergy_oneElectronAtom]
      norm_num
    rw [this]
    push_cast
    ring
  refine ⟨Submodule.smul_mem _ _ h, ?_⟩
  refine (atomicHydrogen.hamiltonian.1.map_smul _ ⟨_, h⟩).trans ?_
  rw [e, hE, levelTwoState, smul_comm]

/-- The matrix element of `x_2` or `1` between two of the states is an integral over `ℝ³`. -/
private theorem inner_levelTwoState (a b : Fin 4) :
    ⟪levelTwoState a, levelTwoState b⟫_ℂ
      = ∫ x : ℝ³, conj (radialFun (levelTwoHarmonic a) (levelTwoProfile a) x)
        * radialFun (levelTwoHarmonic b) (levelTwoProfile b) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [levelTwoState_ae a, levelTwoState_ae b] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The radial integral `∫₀^∞ r² (1 - r/2)² e^{-r} dr = 2`. -/
private theorem integral_radial_norm :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 - r / 2) ^ 2 * Real.exp (-r)) = 2 := by
  have e : ∀ r : ℝ, r ^ 2 * ((1 - r / 2) ^ 2 * Real.exp (-r))
      = r ^ 2 * Real.exp (-1 * r) - r ^ 3 * Real.exp (-1 * r)
        + (1 / 4) * (r ^ 4 * Real.exp (-1 * r)) := by
    intro r; rw [neg_one_mul]; ring
  have h2 := integrable_pow_exp one_pos 2
  have h3 := integrable_pow_exp one_pos 3
  have h4 := (integrable_pow_exp one_pos 4).const_mul (1 / 4)
  have h23 : IntegrableOn
      (fun r : ℝ => r ^ 2 * Real.exp (-1 * r) - r ^ 3 * Real.exp (-1 * r)) (Ioi 0) := h2.sub h3
  simp only [e]
  rw [integral_add h23 h4, integral_sub h2 h3, integral_const_mul, integral_pow_exp one_pos,
    integral_pow_exp one_pos, integral_pow_exp one_pos]
  norm_num [Nat.factorial]

private theorem integral_norm_s : ⟪levelTwoState 0, levelTwoState 0⟫_ℂ = 1 := by
  set f : ℝ → ℝ := fun r => normS ^ 2 * ((1 - r / 2) ^ 2 * Real.exp (-r)) with hf
  have e : ∀ x : ℝ³, conj (radialFun (levelTwoHarmonic 0) (levelTwoProfile 0) x)
      * radialFun (levelTwoHarmonic 0) (levelTwoProfile 0) x = ((f ‖x‖ : ℝ) : ℂ) := by
    intro x
    have h0 : levelTwoHarmonic 0 = 1 := by simp [levelTwoHarmonic]
    have p0 : levelTwoProfile 0 = fun r => normS * ((1 - r / 2) * Real.exp (-(r / 2))) := by
      simp [levelTwoProfile]
    have he : Real.exp (-‖x‖) = Real.exp (-(‖x‖ / 2)) * Real.exp (-(‖x‖ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [radialFun, h0, p0, polyFun_one, hf, he, one_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [inner_levelTwoState]
  simp only [e]
  rw [integral_complex_ofReal, integral_radial]
  have h : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r = normS ^ 2 * 2 := by
    have e' : ∀ r, r ^ 2 * f r = normS ^ 2 * (r ^ 2 * ((1 - r / 2) ^ 2 * Real.exp (-r))) :=
      fun r => by rw [hf]; ring
    simp only [e']
    rw [integral_const_mul, integral_radial_norm]
  have : 4 * π * (normS ^ 2 * 2) = 1 := by
    rw [sq_normS]
    field_simp
    ring
  rw [h, this, Complex.ofReal_one]

private theorem inner_p_p (i j : Fin 3) {a b : Fin 4} (ha : levelTwoHarmonic a = MvPolynomial.X i)
    (hb : levelTwoHarmonic b = MvPolynomial.X j)
    (pa : levelTwoProfile a = fun r => normP * Real.exp (-(r / 2)))
    (pb : levelTwoProfile b = fun r => normP * Real.exp (-(r / 2))) :
    ⟪levelTwoState a, levelTwoState b⟫_ℂ = if i = j then 1 else 0 := by
  set f : ℝ → ℝ := fun r => normP ^ 2 * Real.exp (-r) with hf
  have e : ∀ x : ℝ³, conj (radialFun (levelTwoHarmonic a) (levelTwoProfile a) x)
      * radialFun (levelTwoHarmonic b) (levelTwoProfile b) x = ((x i * x j * f ‖x‖ : ℝ) : ℂ) := by
    intro x
    have he : Real.exp (-‖x‖) = Real.exp (-(‖x‖ / 2)) * Real.exp (-(‖x‖ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [radialFun, ha, hb, pa, pb, polyFun_X, hf, he, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hi : Integrable fun x : ℝ³ => x i * x j * f ‖x‖ := by
    refine ((integrable_coord_mul_coord i j one_pos 0).const_mul (normP ^ 2)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf, neg_one_mul]
    ring
  rw [inner_levelTwoState]
  simp only [e]
  rw [integral_complex_ofReal, integral_coord_sq_radial i j hi]
  have h : ∫ r in Ioi (0 : ℝ), r ^ 4 * f r = normP ^ 2 * 24 := by
    have e' : ∀ r, r ^ 4 * f r = normP ^ 2 * (r ^ 4 * Real.exp (-1 * r)) :=
      fun r => by rw [hf, neg_one_mul]; ring
    simp only [e']
    rw [integral_const_mul, integral_pow_exp one_pos]
    norm_num [Nat.factorial]
  rw [h]
  split_ifs
  · have : 4 * π / 3 * (normP ^ 2 * 24) = 1 := by
      rw [sq_normP]
      field_simp
      ring
    rw [this, Complex.ofReal_one]
  · rw [zero_mul, Complex.ofReal_zero]

/-- States with different `l` are orthogonal. -/
private theorem inner_of_degree_ne {a b : Fin 4} (h : levelTwoDegree a ≠ levelTwoDegree b) :
    ⟪levelTwoState a, levelTwoState b⟫_ℂ = 0 := by
  set F : ℝ³ → ℂ := fun x => conj (polyFun (levelTwoHarmonic a) x)
    * polyFun (levelTwoHarmonic b) x with hF
  have e : ∀ x : ℝ³, conj (radialFun (levelTwoHarmonic a) (levelTwoProfile a) x)
      * radialFun (levelTwoHarmonic b) (levelTwoProfile b) x
        = F x * ((levelTwoProfile a ‖x‖ : ℂ) * levelTwoProfile b ‖x‖) := fun x => by
    simp only [hF, radialFun, map_mul, Complex.conj_ofReal]
    ring
  rw [inner_levelTwoState]
  simp only [e]
  refine integral_mul_radial_eq_zero (F := F) (m := levelTwoDegree a + levelTwoDegree b)
    (fun r n _ _ => ?_)
    (integral_sphere_conj_mul_eq_zero (isSolidHarmonic_levelTwoHarmonic a)
      (isSolidHarmonic_levelTwoHarmonic b) h)
    fun r => (levelTwoProfile a r : ℂ) * levelTwoProfile b r
  simp only [hF, polyFun_smul (isSolidHarmonic_levelTwoHarmonic a).isHomogeneous,
    polyFun_smul (isSolidHarmonic_levelTwoHarmonic b).isHomogeneous, map_mul, map_pow,
    Complex.conj_ofReal]
  ring

/-- **The four states are orthonormal**. -/
theorem orthonormal_levelTwoState : Orthonormal ℂ levelTwoState := by
  rw [orthonormal_iff_ite]
  have hp : ∀ a : Fin 4, a ≠ 0 → ∃ i : Fin 3, a = i.succ ∧ levelTwoHarmonic a = MvPolynomial.X i ∧
      levelTwoProfile a = fun r => normP * Real.exp (-(r / 2)) := by
    intro a ha
    fin_cases a
    · exact absurd rfl ha
    · exact ⟨0, rfl, by simp [levelTwoHarmonic], by simp [levelTwoProfile]⟩
    · exact ⟨1, rfl, by simp [levelTwoHarmonic], by simp [levelTwoProfile]⟩
    · exact ⟨2, rfl, by simp [levelTwoHarmonic], by simp [levelTwoProfile]⟩
  have hd : ∀ i : Fin 3, levelTwoDegree i.succ = 1 := fun i => by
    fin_cases i <;> rfl
  intro a b
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · rw [ha, hb, integral_norm_s, ite_eq_left rfl]
    · obtain ⟨j, rfl, -, -⟩ := hp b hb
      rw [ha, ite_eq_right (Fin.succ_ne_zero j).symm]
      exact inner_of_degree_ne (by rw [hd]; decide)
  · obtain ⟨i, rfl, hi, pi⟩ := hp a ha
    by_cases hb : b = 0
    · rw [hb, ite_eq_right (Fin.succ_ne_zero i)]
      exact inner_of_degree_ne (by rw [hd]; decide)
    · obtain ⟨j, rfl, hj, pj⟩ := hp b hb
      rw [inner_p_p i j hi hj pi pj]
      simp only [Fin.succ_inj]

/-- **The matrix of `z` in the level `n = 2`**, `⟨a|z|b⟩`. -/
noncomputable def starkMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b => ∫ x : ℝ³, conj (levelTwoState a x) * ((x 2 : ℂ) * levelTwoState b x)

private theorem starkMatrix_apply (a b : Fin 4) :
    starkMatrix a b = ∫ x : ℝ³, conj (radialFun (levelTwoHarmonic a) (levelTwoProfile a) x)
      * ((x 2 : ℂ) * radialFun (levelTwoHarmonic b) (levelTwoProfile b) x) := by
  refine integral_congr_ae ?_
  filter_upwards [levelTwoState_ae a, levelTwoState_ae b] with x h1 h2
  rw [h1, h2]

/-- The radial integral `∫₀^∞ r⁴ (1 - r/2) e^{-r} dr = -36`. -/
private theorem integral_radial_stark :
    ∫ r in Ioi (0 : ℝ), r ^ 4 * ((1 - r / 2) * Real.exp (-r)) = -36 := by
  have e : ∀ r : ℝ, r ^ 4 * ((1 - r / 2) * Real.exp (-r))
      = r ^ 4 * Real.exp (-1 * r) - (1 / 2) * (r ^ 5 * Real.exp (-1 * r)) := by
    intro r; rw [neg_one_mul]; ring
  simp only [e]
  rw [integral_sub (integrable_pow_exp one_pos 4) ((integrable_pow_exp one_pos 5).const_mul _),
    integral_const_mul, integral_pow_exp one_pos, integral_pow_exp one_pos]
  norm_num [Nat.factorial]

/-- The element `⟨2s|z|2p_z⟩`. -/
private theorem starkMatrix_s_pz : starkMatrix 0 3 = -3 := by
  set f : ℝ → ℝ := fun r => normS * normP * ((1 - r / 2) * Real.exp (-r)) with hf
  have e : ∀ x : ℝ³, conj (radialFun (levelTwoHarmonic 0) (levelTwoProfile 0) x)
      * ((x 2 : ℂ) * radialFun (levelTwoHarmonic 3) (levelTwoProfile 3) x)
        = ((x 2 * x 2 * f ‖x‖ : ℝ) : ℂ) := by
    intro x
    have h0 : levelTwoHarmonic 0 = 1 := by simp [levelTwoHarmonic]
    have h3 : levelTwoHarmonic 3 = MvPolynomial.X 2 := by simp [levelTwoHarmonic]
    have p0 : levelTwoProfile 0 = fun r => normS * ((1 - r / 2) * Real.exp (-(r / 2))) := by
      simp [levelTwoProfile]
    have p3 : levelTwoProfile 3 = fun r => normP * Real.exp (-(r / 2)) := by simp [levelTwoProfile]
    have he : Real.exp (-‖x‖) = Real.exp (-(‖x‖ / 2)) * Real.exp (-(‖x‖ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [radialFun, h0, h3, p0, p3, polyFun_one, polyFun_X, hf, he, one_mul,
      Complex.conj_ofReal]
    push_cast
    ring
  have hi : Integrable fun x : ℝ³ => x 2 * x 2 * f ‖x‖ := by
    have h0 := integrable_coord_mul_coord 2 2 one_pos 0
    have h1 := integrable_coord_mul_coord 2 2 one_pos 1
    refine ((h0.sub (h1.const_mul (1 / 2))).const_mul (normS * normP)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hf, neg_one_mul]
    ring
  rw [starkMatrix_apply]
  simp only [e]
  rw [integral_complex_ofReal, integral_coord_sq_radial 2 2 hi, ite_eq_left rfl]
  have h : ∫ r in Ioi (0 : ℝ), r ^ 4 * f r = normS * normP * -36 := by
    have e' : ∀ r, r ^ 4 * f r = normS * normP * (r ^ 4 * ((1 - r / 2) * Real.exp (-r))) :=
      fun r => by rw [hf]; ring
    simp only [e']
    rw [integral_const_mul, integral_radial_stark]
  rw [h, normS_mul_normP]
  have : 4 * π / 3 * ((16 * π)⁻¹ * -36) = -3 := by
    field_simp
    ring
  rw [this]
  push_cast
  rfl

/-- The elements between states with the same `l` vanish. -/
private theorem starkMatrix_of_degree_eq {a b : Fin 4} (h : levelTwoDegree a = levelTwoDegree b) :
    starkMatrix a b = 0 := by
  have h0 := Transitions.integral_coord_mul_radial_eq_zero (isSolidHarmonic_levelTwoHarmonic b)
    (isSolidHarmonic_levelTwoHarmonic a) (by omega) (by omega)
    (fun r => (levelTwoProfile b r : ℂ)) (fun r => (levelTwoProfile a r : ℂ)) 2
  rw [starkMatrix_apply, ← h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [radialFun]
  ring

/-- `⟨2p_j|z|2s⟩` and `⟨2s|z|2p_j⟩` vanish for `j = x, y`. -/
private theorem starkMatrix_s_of_ne {j : Fin 4} (hj : j = 1 ∨ j = 2) :
    starkMatrix 0 j = 0 := by
  obtain ⟨i, hi2, hh, hp⟩ : ∃ i : Fin 3, i ≠ 2 ∧ levelTwoHarmonic j = MvPolynomial.X i ∧
      levelTwoProfile j = fun r => normP * Real.exp (-(r / 2)) := by
    rcases hj with rfl | rfl
    · exact ⟨0, by decide, by simp [levelTwoHarmonic], by simp [levelTwoProfile]⟩
    · exact ⟨1, by decide, by simp [levelTwoHarmonic], by simp [levelTwoProfile]⟩
  set f : ℝ → ℝ := fun r => normS * normP * ((1 - r / 2) * Real.exp (-r)) with hf
  have e : ∀ x : ℝ³, conj (radialFun (levelTwoHarmonic 0) (levelTwoProfile 0) x)
      * ((x 2 : ℂ) * radialFun (levelTwoHarmonic j) (levelTwoProfile j) x)
        = ((x 2 * x i * f ‖x‖ : ℝ) : ℂ) := by
    intro x
    have h0 : levelTwoHarmonic 0 = 1 := by simp [levelTwoHarmonic]
    have p0 : levelTwoProfile 0 = fun r => normS * ((1 - r / 2) * Real.exp (-(r / 2))) := by
      simp [levelTwoProfile]
    have he : Real.exp (-‖x‖) = Real.exp (-(‖x‖ / 2)) * Real.exp (-(‖x‖ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [radialFun, h0, hh, p0, hp, polyFun_one, polyFun_X, hf, he, one_mul,
      Complex.conj_ofReal]
    push_cast
    ring
  have hint : Integrable fun x : ℝ³ => x 2 * x i * f ‖x‖ := by
    have h0 := integrable_coord_mul_coord 2 i one_pos 0
    have h1 := integrable_coord_mul_coord 2 i one_pos 1
    refine ((h0.sub (h1.const_mul (1 / 2))).const_mul (normS * normP)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hf, neg_one_mul]
    ring
  rw [starkMatrix_apply]
  simp only [e]
  rw [integral_complex_ofReal, integral_coord_sq_radial 2 i hint, ite_eq_right hi2.symm, zero_mul,
    Complex.ofReal_zero]

/-- The matrix is Hermitian. -/
private theorem conj_starkMatrix (a b : Fin 4) : conj (starkMatrix a b) = starkMatrix b a := by
  rw [starkMatrix, Matrix.of_apply, Matrix.of_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- **The linear Stark effect**: `⟨2s|z|2p_z⟩ = ⟨2p_z|z|2s⟩ = -3`, and all other matrix elements
of `z` in the level `n = 2` vanish. -/
theorem starkMatrix_eq :
    starkMatrix = !![0, 0, 0, -3; 0, 0, 0, 0; 0, 0, 0, 0; -3, 0, 0, 0] := by
  have h30 : starkMatrix 3 0 = -3 := by
    rw [← conj_starkMatrix, starkMatrix_s_pz, map_neg, map_ofNat]
  have hs : ∀ j : Fin 4, j = 1 ∨ j = 2 → starkMatrix j 0 = 0 := fun j hj => by
    rw [← conj_starkMatrix, starkMatrix_s_of_ne hj, map_zero]
  have hd : ∀ a b : Fin 4, levelTwoDegree a = levelTwoDegree b → starkMatrix a b = 0 :=
    fun _ _ => starkMatrix_of_degree_eq
  ext a b
  fin_cases a <;> fin_cases b
  exacts [hd 0 0 rfl, starkMatrix_s_of_ne (Or.inl rfl), starkMatrix_s_of_ne (Or.inr rfl),
    starkMatrix_s_pz, hs 1 (Or.inl rfl), hd 1 1 rfl, hd 1 2 rfl, hd 1 3 rfl,
    hs 2 (Or.inr rfl), hd 2 1 rfl, hd 2 2 rfl, hd 2 3 rfl, h30, hd 3 1 rfl, hd 3 2 rfl,
    hd 3 3 rfl]

/-- **The first-order splitting**: the matrix of `F z` in the level `n = 2` has the eigenvalues
`3F`, `-3F` and `0`, and no others. -/
theorem hasEigenvalue_starkMatrix_iff (F : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((F : ℂ) • starkMatrix)) μ ↔
      μ = 3 * F ∨ μ = -(3 * F) ∨ μ = 0 := by
  have happ : ∀ v : Fin 4 → ℂ, Matrix.toLin' ((F : ℂ) • starkMatrix) v
      = ![-(3 * F) * v 3, 0, 0, -(3 * F) * v 0] := by
    intro v
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, starkMatrix_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]
  have heig : ∀ (v : Fin 4 → ℂ) (ν : ℂ), v ≠ 0 →
      ![-(3 * F) * v 3, 0, 0, -(3 * F) * v 0] = ν • v →
      Module.End.HasEigenvalue (Matrix.toLin' ((F : ℂ) • starkMatrix)) ν := by
    intro v ν hv h
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ((happ v).trans h), hv⟩
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h1 := (happ v).symm.trans (Module.End.mem_eigenspace_iff.mp hv.1)
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    have e2 := congrFun h1 2
    have e3 := congrFun h1 3
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at e0 e1 e2 e3
    by_cases hμ : μ = 0
    · exact Or.inr (Or.inr hμ)
    have v1 : v 1 = 0 := (mul_eq_zero.mp e1.symm).resolve_left hμ
    have v2 : v 2 = 0 := (mul_eq_zero.mp e2.symm).resolve_left hμ
    have v0 : v 0 ≠ 0 := by
      intro v0
      have v3 : v 3 = 0 := by
        rw [v0, mul_zero] at e3
        exact (mul_eq_zero.mp e3.symm).resolve_left hμ
      refine hv.2 (funext fun i => ?_)
      fin_cases i
      exacts [v0, v1, v2, v3]
    have h2 : (μ - 3 * F) * (μ + 3 * F) * v 0 = 0 := by
      linear_combination (-μ) * e0 + (3 * (F : ℂ)) * e3
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right v0) with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3))
  · have hne : ∀ (v : Fin 4 → ℂ) (i : Fin 4), v i ≠ 0 → v ≠ 0 := fun v i h hv =>
      h (by rw [hv, Pi.zero_apply])
    rintro (rfl | rfl | rfl)
    · refine heig ![1, 0, 0, -1] _ (hne _ 0 (by simp)) ?_
      ext i; fin_cases i <;> simp
    · refine heig ![1, 0, 0, 1] _ (hne _ 0 (by simp)) ?_
      ext i; fin_cases i <;> simp
    · refine heig ![0, 1, 0, 0] _ (hne _ 1 (by simp)) ?_
      ext i; fin_cases i <;> simp

end PhysicsMath.AtomicPhysics.AtomsInFields
