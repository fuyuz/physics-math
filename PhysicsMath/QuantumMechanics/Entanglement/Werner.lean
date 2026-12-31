module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Examples.TwoSpins
public import PhysicsMath.QuantumMechanics.Entanglement.Separable
public import PhysicsMath.QuantumMechanics.Entanglement.SpinDirection
public import PhysicsMath.QuantumMechanics.Nonlocality.BellTheorem
public import PhysicsMath.QuantumMechanics.Nonlocality.Fine

/-!
# Werner's states

The states `ρ_p = p |ψ⁻⟩⟨ψ⁻| + (1 - p)/4` of two qubits, `0 ≤ p ≤ 1`, the singlet mixed with
noise. They are separable exactly for `p ≤ 1/3`. With measurements of the spin along unit vectors
the largest value of the CHSH combination is `2√2 p`. So for `1/3 < p ≤ 1/√2` the state is
entangled and these measurements do not show it.

## Physical assumptions
None beyond the postulates of quantum mechanics and the composition postulate.

## Main definitions
- `wernerState p`
- `wernerBehaviour p a b`: the statistics of spin measurements along `a x` and `b y`

## Main results
- `wernerState_op`: `ρ_p = (1 - p ∑ i, σᵢ ⊗ σᵢ)/4`
- `isSeparable_wernerState_iff`: **separable exactly for `p ≤ 1/3`**
- `correlator_wernerState`: the correlation of the spins along `a` and `b` is `-p (a·b)`
- `abs_chshAt_wernerState_le`, `exists_chsh_wernerState_eq`: the largest value of CHSH with such
  measurements is `2√2 p`
- `isLocal_wernerState`: for `p ≤ 1/√2` two such settings of each party have a local model

## Not covered
Werner's local hidden variable model for all projective measurements of one party, general
measurements, and states in higher dimensions.

## References
- R. F. Werner, *Quantum states with Einstein-Podolsky-Rosen correlations admitting a
  hidden-variable model*, Phys. Rev. A 40, 4277 (1989), doi 10.1103/PhysRevA.40.4277
- A. Peres, *Separability Criterion for Density Matrices*, Phys. Rev. Lett. 77, 1413 (1996),
  doi 10.1103/PhysRevLett.77.1413
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator Channels
  Mathematics
  Nonlocality AngularMomentum.TwoSpins InnerProductSpace Matrix

/-- `∑ i, σᵢ a ⊗ σᵢ b = 2 b ⊗ a - a ⊗ b`. -/
theorem sum_pauliOp_tmul (a b : Spinor) :
    ∑ i, pauliOp i a ⊗ₜ[ℂ] pauliOp i b = (2 : ℂ) • (b ⊗ₜ[ℂ] a) - a ⊗ₜ[ℂ] b := by
  have h := coupling_tmul 2 two_pos a b
  have hJ := AngularMomentum.spinHalf_J 2 two_pos
  have h1 : (AngularMomentum.spinHalf 2 two_pos).coupling
        (AngularMomentum.spinHalf 2 two_pos) (a ⊗ₜ[ℂ] b)
      = ∑ i, pauliOp i a ⊗ₜ[ℂ] pauliOp i b := by
    rw [AngularMomentum.Triple.coupling, _root_.sum_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change _ ⊗ₜ[ℂ] _ + _ ⊗ₜ[ℂ] _ + _ ⊗ₜ[ℂ] _ = _
    rw [hJ.1, hJ.2.1, hJ.2.2]
    norm_num
    rfl
  rw [← h1, h]
  norm_num

/-- The singlet `(↑↓ - ↓↑)/√2` has norm one. -/
theorem norm_singlet : ‖singlet‖ = 1 := by
  have h0 : ‖(up : Spinor)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h1 : ‖(down : Spinor)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have horth : ⟪up ⊗ₜ[ℂ] down, down ⊗ₜ[ℂ] up⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_spinor]
    simp
  have hsq : ‖singlet‖ ^ 2 = 1 := by
    rw [singlet, norm_smul, mul_pow, @norm_sub_sq ℂ, horth, TensorProduct.norm_tmul,
      TensorProduct.norm_tmul, h0, h1, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
      sq_abs, Real.sq_sqrt two_pos.le, map_zero]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- The singlet state. -/
noncomputable def singletPureState : State (Spinor ⊗[ℂ] Spinor) := ⟨singlet, norm_singlet⟩

/-- `|ψ⁻⟩⟨ψ⁻| = (1 - ∑ i, σᵢ ⊗ σᵢ)/4`. -/
theorem rankOne_singlet : rankOne ℂ singlet singlet
    = (4⁻¹ : ℂ) • (1 - ∑ i, TensorProduct.mapL (pauliOp i) (pauliOp i)) := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.smul_apply, _root_.sub_apply,
    one_apply_eq_self, _root_.sum_apply, TensorProduct.mapL_tmul, sum_pauliOp_tmul,
    rankOne_apply]
  have hin : ⟪singlet, x ⊗ₜ[ℂ] y⟫_ℂ = (√2 : ℂ)⁻¹ * (x 0 * y 1 - x 1 * y 0) := by
    have h : ∀ v : Spinor, ⟪up, v⟫_ℂ = v 0 ∧ ⟪down, v⟫_ℂ = v 1 := fun v => by
      constructor <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [singlet]
    refine (inner_smul_left (𝕜 := ℂ) (E := Spinor ⊗[ℂ] Spinor) _ _ _).trans ?_
    refine congrArg₂ _ (by rw [map_inv₀, Complex.conj_ofReal]) ?_
    refine (inner_sub_left (𝕜 := ℂ) (E := Spinor ⊗[ℂ] Spinor) _ _ _).trans ?_
    rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, (h x).1, (h x).2, (h y).1, (h y).2]
  have hdiff : x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x
      = (x 0 * y 1 - x 1 * y 0) • (up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up) := by
    conv_lhs => rw [spinor_eq x, spinor_eq y]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    module
  have hrhs : (4⁻¹ : ℂ) • (x ⊗ₜ[ℂ] y - ((2 : ℂ) • (y ⊗ₜ[ℂ] x) - x ⊗ₜ[ℂ] y))
      = (2⁻¹ : ℂ) • (x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x) := by
    module
  rw [hin, hrhs, hdiff, singlet, smul_smul, smul_smul, mul_right_comm, inv_sqrt_two_mul_self]

/-- `1 ⊗ 1 = 1`. -/
private theorem mapL_one_one :
    TensorProduct.mapL (1 : Spinor →L[ℂ] Spinor) (1 : Spinor →L[ℂ] Spinor) = 1 :=
  TensorProduct.mapL_id_id

/-- The maximally mixed state of one qubit. -/
noncomputable def mixedQubit : DensityOperator Spinor where
  op := (2⁻¹ : ℂ) • 1
  isPositive := ContinuousLinearMap.isPositive_one.smul_of_nonneg
    (by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by norm_num))
  tr_op := by
    have h : tr (1 : Spinor →L[ℂ] Spinor) = 2 := by
      change LinearMap.trace ℂ Spinor LinearMap.id = 2
      rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [tr_smul, h]
    norm_num

/-- The weights `p` and `1 - p` form a probability distribution. -/
theorem werner_weights {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ k, 0 ≤ (![p, 1 - p] : Fin 2 → ℝ) k) ∧ ∑ k, (![p, 1 - p] : Fin 2 → ℝ) k = 1 := by
  refine ⟨fun k => ?_, by simp [Fin.sum_univ_two]⟩
  fin_cases k
  · exact h0
  · exact sub_nonneg.mpr h1

/-- **Werner's state** `p |ψ⁻⟩⟨ψ⁻| + (1 - p)/4`. -/
noncomputable def wernerState (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    DensityOperator (Spinor ⊗[ℂ] Spinor) :=
  mix ![p, 1 - p] (werner_weights h0 h1).1 (werner_weights h0 h1).2
    ![ofState singletPureState, mixedQubit.tmul mixedQubit]

variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

/-- `ρ_p = (1 - p ∑ i, σᵢ ⊗ σᵢ)/4`. -/
theorem wernerState_op : (wernerState p h0 h1).op
    = (4⁻¹ : ℂ) • (1 - (p : ℂ) • ∑ i, TensorProduct.mapL (pauliOp i) (pauliOp i)) := by
  have hmixed : (mixedQubit.tmul mixedQubit).op = (4⁻¹ : ℂ) • 1 := by
    change TensorProduct.mapL ((2⁻¹ : ℂ) • (1 : Spinor →L[ℂ] Spinor)) ((2⁻¹ : ℂ) • 1) = _
    rw [TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, mapL_one_one, smul_smul]
    norm_num
  change ∑ k : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  change (p : ℂ) • rankOne ℂ singlet singlet
    + ((1 - p : ℝ) : ℂ) • (mixedQubit.tmul mixedQubit).op = _
  rw [rankOne_singlet, hmixed, Complex.ofReal_sub, Complex.ofReal_one]
  module

/-! ### Separability -/

/-- The unit vector `±eᵢ`. -/
noncomputable def axisVec (i : Fin 3) (s : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  sign s • EuclideanSpace.single i 1

/-- The vectors `±eᵢ` are unit vectors. -/
theorem norm_axisVec (i : Fin 3) (s : Fin 2) : ‖axisVec i s‖ = 1 := by
  fin_cases s <;> simp [axisVec]

/-- `(±eᵢ)·σ = ± σᵢ`. -/
theorem spinOp_axisVec (i : Fin 3) (s : Fin 2) :
    spinOp (axisVec i s) = (sign s : ℂ) • pauliOp i := by
  rw [spinOp, Finset.sum_eq_single i]
  · simp [axisVec]
  · intro j _ hj
    have h : axisVec i s j = 0 := by simp [axisVec, hj]
    rw [h, Complex.ofReal_zero]
    exact zero_smul ℂ (pauliOp j)
  · simp

/-- The pure state of the spin along the unit vector `n`, with the density operator
`(1 + n·σ)/2`. -/
noncomputable def spinDensity (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    DensityOperator Spinor where
  op := (spinMeasurement n hn).proj 0
  isPositive := .of_isStarProjection ((spinMeasurement n hn).isStarProjection 0)
  tr_op := by
    change tr ((2⁻¹ : ℂ) • (1 + (sign 0 : ℂ) • spinOp n)) = 1
    have h : tr (1 + (sign 0 : ℂ) • spinOp n) = 2 := by
      have h1 : tr (1 : Spinor →L[ℂ] Spinor) = 2 := by
        change LinearMap.trace ℂ Spinor LinearMap.id = 2
        rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      have hadd : ∀ S T : Spinor →L[ℂ] Spinor, tr (S + T) = tr S + tr T := fun S T => by
        simp [tr]
      rw [hadd, tr_smul, tr_spinOp, mul_zero, add_zero, h1]
    rw [tr_smul, h]
    norm_num

/-- `ρ(n) = (1 + n·σ)/2`. -/
theorem spinDensity_op (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    (spinDensity n hn).op = (2⁻¹ : ℂ) • (1 + spinOp n) := by
  change (2⁻¹ : ℂ) • (1 + (sign 0 : ℂ) • spinOp n) = _
  rw [Nonlocality.sign_zero, Complex.ofReal_one, one_smul]

/-- The mixture over the two orientations of an axis of the products of opposite spins. -/
private theorem sum_spin_products (i : Fin 3) :
    ∑ s : Fin 2, ((spinDensity (axisVec i s) (norm_axisVec i s)).tmul
        (spinDensity (axisVec i (1 - s)) (norm_axisVec i (1 - s)))).op
      = (2⁻¹ : ℂ) • (1 - TensorProduct.mapL (pauliOp i) (pauliOp i)) := by
  have h : ∀ s : Fin 2, ((spinDensity (axisVec i s) (norm_axisVec i s)).tmul
        (spinDensity (axisVec i (1 - s)) (norm_axisVec i (1 - s)))).op
      = TensorProduct.mapL ((2⁻¹ : ℂ) • (1 + (sign s : ℂ) • pauliOp i))
          ((2⁻¹ : ℂ) • (1 - (sign s : ℂ) • pauliOp i)) := fun s => by
    have hs : sign (1 - s) = -sign s := by
      fin_cases s <;> simp
    change TensorProduct.mapL (spinDensity _ _).op (spinDensity _ _).op = _
    rw [spinDensity_op, spinDensity_op, spinOp_axisVec, spinOp_axisVec, hs, Complex.ofReal_neg]
    congr 1
    module
  rw [Fin.sum_univ_two, h, h, Nonlocality.sign_zero, Nonlocality.sign_one]
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    TensorProduct.mapL_tmul, one_apply_eq_self, Complex.ofReal_one, Complex.ofReal_neg,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, one_smul, neg_smul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  module

/-- **For `p ≤ 1/3` Werner's state is separable**: it is a mixture of the six products of opposite
spins along the axes and of the product of two maximally mixed states. -/
theorem isSeparable_wernerState (hp : p ≤ 1 / 3) : IsSeparable (wernerState p h0 h1) := by
  refine isSeparable_of_eq_sum_tmul (κ := (Fin 3 × Fin 2) ⊕ Unit)
    (Sum.elim (fun _ => p / 2) fun _ => 1 - 3 * p) ?_ ?_
    (Sum.elim (fun k => spinDensity (axisVec k.1 k.2) (norm_axisVec _ _)) fun _ => mixedQubit)
    (Sum.elim (fun k => spinDensity (axisVec k.1 (1 - k.2)) (norm_axisVec _ _))
      fun _ => mixedQubit) ?_
  · rintro (k | k)
    · exact div_nonneg h0 two_pos.le
    · change 0 ≤ 1 - 3 * p
      linarith
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
    push_cast
    ring
  · have hmixed : (mixedQubit.tmul mixedQubit).op = (4⁻¹ : ℂ) • 1 := by
      change TensorProduct.mapL ((2⁻¹ : ℂ) • (1 : Spinor →L[ℂ] Spinor)) ((2⁻¹ : ℂ) • 1) = _
      rw [TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, mapL_one_one,
        smul_smul]
      norm_num
    rw [wernerState_op, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum, sum_spin_products, hmixed,
      Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    module

/-- The transpose of the operator of a matrix is the operator of the transposed matrix. -/
theorem transposeMap_op (A : Matrix (Fin 2) (Fin 2) ℂ) :
    transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ) (op A) = op Aᵀ := by
  have h : ∀ i j, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
      op A (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ = A i j := fun i j => by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp [SpinHalf.op]
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
  rw [show transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ) (op A)
      = ∑ i, ∑ j, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          op A (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
        • rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ j)
          (EuclideanSpace.basisFun (Fin 2) ℂ i) from rfl]
  change _ = Aᵀ.mulVec v.ofLp k
  simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  fin_cases k <;>
    simp [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In the Bell state the partial transpose `σᵢᵀ ⊗ σᵢ` has the mean one for each axis. -/
private theorem expectation_bell_transpose_pauli (i : Fin 3) :
    (ofState bell).expectation (TensorProduct.mapL (op (pauliSigma i)ᵀ) (pauliOp i)) = 1 := by
  have h2 := inv_sqrt_two_mul_self
  have he : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, op A !₂[1, 0] = !₂[A 0 0, A 1 0]
      ∧ op A !₂[0, 1] = !₂[A 0 1, A 1 1] := fun A => by
    constructor <;> (rw [op_apply]; simp)
  rw [expectation_bell_mapL, pauliOp, (he _).1, (he _).2, (he _).1, (he _).2,
    inner_bellVec_tmul, inner_bellVec_tmul, ← mul_add, ← mul_assoc, h2]
  fin_cases i <;> simp [pauliSigma] <;> norm_num

/-- The partial transpose of Werner's state has the mean `(1 - 3p)/4 · 2` in `Φ⁺`. -/
private theorem re_inner_partialTranspose_werner :
    (⟪bellVec, ampl Spinor (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ))
        (wernerState p h0 h1).op bellVec⟫_ℂ).re = (1 - 3 * p) / 4 := by
  set T := transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ) with hT
  have hone : T 1 = 1 := by
    rw [hT, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
    change transposeMap _ (op 1) = op 1
    rw [transposeMap_op, Matrix.transpose_one]
  have hampl : ampl Spinor T (wernerState p h0 h1).op = (4⁻¹ : ℂ)
      • (1 - (p : ℂ) • ∑ i, TensorProduct.mapL (op (pauliSigma i)ᵀ) (pauliOp i)) := by
    rw [wernerState_op, ← mapL_one_one, map_smul, map_sub, map_smul, map_sum,
      ampl_mapL, hone]
    simp only [ampl_mapL, pauliOp, hT, transposeMap_op, mapL_one_one]
  have hbell : ∀ S : Spinor ⊗[ℂ] Spinor →L[ℂ] Spinor ⊗[ℂ] Spinor,
      (⟪bellVec, S bellVec⟫_ℂ).re = (ofState bell).expectation S := fun S => by
    rw [expectation_ofState]
    rfl
  have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hbell, hampl, h4, expectation_smul, expectation_sub, expectation_one, expectation_smul,
    expectation_sum]
  simp only [expectation_bell_transpose_pauli, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- **For `p > 1/3` Werner's state is entangled**: its partial transpose is not positive. -/
theorem not_isSeparable_wernerState (hp : 1 / 3 < p) : ¬ IsSeparable (wernerState p h0 h1) := by
  intro h
  have h2 := (h.isPositive_partialTranspose
    (EuclideanSpace.basisFun (Fin 2) ℂ)).re_inner_nonneg_right bellVec
  rw [RCLike.re_to_complex, re_inner_partialTranspose_werner] at h2
  linarith

/-- **Werner's state is separable exactly for `p ≤ 1/3`.** -/
theorem isSeparable_wernerState_iff : IsSeparable (wernerState p h0 h1) ↔ p ≤ 1 / 3 :=
  ⟨fun h => le_of_not_gt fun hp => not_isSeparable_wernerState h0 h1 hp h,
    isSeparable_wernerState h0 h1⟩

/-! ### Correlations of spin measurements -/

/-- **The correlation of the spins** along `a` and `b` in Werner's state is `-p (a·b)`. -/
theorem expectation_wernerState_spinOp (a b : EuclideanSpace ℝ (Fin 3)) :
    (wernerState p h0 h1).expectation (TensorProduct.mapL (spinOp a) (spinOp b))
      = -p * ⟪a, b⟫_ℝ := by
  have htr : ∀ S T : Spinor →L[ℂ] Spinor, tr (TensorProduct.mapL S T) = tr S * tr T :=
    fun S T => by
      have h : (TensorProduct.mapL S T : Spinor ⊗[ℂ] Spinor →ₗ[ℂ] Spinor ⊗[ℂ] Spinor)
          = TensorProduct.map (S : Spinor →ₗ[ℂ] Spinor) (T : Spinor →ₗ[ℂ] Spinor) :=
        LinearMap.ext fun v => TensorProduct.mapL_apply S T v
      rw [tr, h]
      exact LinearMap.trace_tensorProduct' _ _
  have h : tr ((wernerState p h0 h1).op * TensorProduct.mapL (spinOp a) (spinOp b))
      = ((-p * ⟪a, b⟫_ℝ : ℝ) : ℂ) := by
    have hi : ⟪a, b⟫_ℝ = ∑ i, a i * b i := by
      simp [PiLp.inner_apply, mul_comm]
    have hsum : ∑ i, tr (TensorProduct.mapL (pauliOp i) (pauliOp i)
        * TensorProduct.mapL (spinOp a) (spinOp b)) = 4 * ∑ i, (a i : ℂ) * b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.mapL_mul, htr, tr_pauliOp_mul_spinOp, tr_pauliOp_mul_spinOp]
      ring
    have htr1 : ∀ c d : ℂ, ∀ S T : Spinor ⊗[ℂ] Spinor →L[ℂ] Spinor ⊗[ℂ] Spinor,
        tr ((c • (1 - d • S)) * T) = c * (tr T - d * tr (S * T)) := fun c d S T => by
      have hmul : (c • (1 - d • S)) * T = c • (T - d • (S * T)) := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [mul_apply_eq_comp, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
      rw [hmul, tr_smul]
      simp [tr]
    rw [wernerState_op, htr1, htr, tr_spinOp, zero_mul, Finset.sum_mul, tr_sum, hsum, hi]
    push_cast
    ring
  rw [DensityOperator.expectation, h, Complex.ofReal_re]

/-- The behaviour of spin measurements along the unit vectors `a x` and `b y` in Werner's
state. -/
noncomputable def wernerBehaviour {X Y : Type*} (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (a : X → EuclideanSpace ℝ (Fin 3)) (b : Y → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1) : Behaviour (Fin 2) (Fin 2) X Y :=
  fun i j x y => (wernerState p h0 h1).expectation
    ((jointMeasurement (spinMeasurement (a x) (ha x)) (spinMeasurement (b y) (hb y))).proj (i, j))

/-- `wernerBehaviour` is a quantum model. -/
theorem isQuantumModel_wernerBehaviour {X Y : Type*}
    (a : X → EuclideanSpace ℝ (Fin 3)) (b : Y → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1) :
    IsQuantumModel (wernerState p h0 h1) (fun x => spinMeasurement (a x) (ha x))
      (fun y => spinMeasurement (b y) (hb y)) (wernerBehaviour p h0 h1 a b ha hb) :=
  ⟨fun _ _ => ⟨_, isJointLocalMeasurement_jointMeasurement _ _, fun _ _ => rfl⟩⟩

/-- The correlator of spin measurements in Werner's state is `-p (a·b)`. -/
theorem correlator_wernerState {X Y : Type*} {a : X → EuclideanSpace ℝ (Fin 3)}
    {b : Y → EuclideanSpace ℝ (Fin 3)} {ha : ∀ x, ‖a x‖ = 1} {hb : ∀ y, ‖b y‖ = 1}
    {q : Behaviour (Fin 2) (Fin 2) X Y}
    (hq : IsQuantumModel (wernerState p h0 h1) (fun x => spinMeasurement (a x) (ha x))
      (fun y => spinMeasurement (b y) (hb y)) q) (x : X) (y : Y) :
    correlator q x y = -p * ⟪a x, b y⟫_ℝ := by
  rw [hq.correlator_eq, signed_spinMeasurement, signed_spinMeasurement,
    expectation_wernerState_spinOp]

/-- `‖b₀ + b₁‖ + ‖b₀ - b₁‖ ≤ 2√2` for unit vectors. -/
private theorem norm_add_add_norm_sub_le {b₀ b₁ : EuclideanSpace ℝ (Fin 3)} (h₀ : ‖b₀‖ = 1)
    (h₁ : ‖b₁‖ = 1) : ‖b₀ + b₁‖ + ‖b₀ - b₁‖ ≤ 2 * √2 := by
  have h := parallelogram_law_with_norm ℝ b₀ b₁
  rw [h₀, h₁] at h
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sq_nonneg (‖b₀ + b₁‖ - ‖b₀ - b₁‖), Real.sqrt_nonneg 2, norm_nonneg (b₀ + b₁),
    norm_nonneg (b₀ - b₁)]

/-- The CHSH combination of spin measurements in Werner's state is at most `2√2 p`. -/
private theorem abs_chsh_wernerState_le {a b : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    {ha : ∀ x, ‖a x‖ = 1} {hb : ∀ y, ‖b y‖ = 1}
    {q : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hq : IsQuantumModel (wernerState p h0 h1) (fun x => spinMeasurement (a x) (ha x))
      (fun y => spinMeasurement (b y) (hb y)) q) : |chsh q| ≤ 2 * √2 * p := by
  have h : chsh q = -p * (⟪a 0, b 0 + b 1⟫_ℝ + ⟪a 1, b 0 - b 1⟫_ℝ) := by
    simp only [chsh, correlator_wernerState h0 h1 hq, inner_add_right, inner_sub_right]
    ring
  have hle : ∀ (x : Fin 2) (v : EuclideanSpace ℝ (Fin 3)), |⟪a x, v⟫_ℝ| ≤ ‖v‖ := fun x v => by
    simpa [ha x] using abs_real_inner_le_norm (a x) v
  rw [h, abs_mul, abs_neg, abs_of_nonneg h0, mul_comm (2 * √2)]
  refine mul_le_mul_of_nonneg_left ?_ h0
  exact (abs_add_le _ _).trans <| (add_le_add (hle 0 _) (hle 1 _)).trans
    (norm_add_add_norm_sub_le (hb 0) (hb 1))

/-- **No spin measurements on Werner's state give more than `2√2 p`** in any of the CHSH
combinations. In particular for `p ≤ 1/√2` they do not violate the inequality, although the state
is entangled for `p > 1/3`. -/
theorem abs_chshAt_wernerState_le {a b : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    {ha : ∀ x, ‖a x‖ = 1} {hb : ∀ y, ‖b y‖ = 1}
    {q : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hq : IsQuantumModel (wernerState p h0 h1) (fun x => spinMeasurement (a x) (ha x))
      (fun y => spinMeasurement (b y) (hb y)) q) (x' y' : Fin 2) :
    |chshAt q x' y'| ≤ 2 * √2 * p := by
  rw [chshAt_eq_chsh_relabel]
  exact abs_chsh_wernerState_le h0 h1 (a := fun x => a (x + x' + 1)) (b := fun y => b (y + y' + 1))
    (ha := fun _ => ha _) (hb := fun _ => hb _) ⟨fun _ _ => hq.born _ _⟩

/-- **For `p ≤ 1/√2` the statistics of these measurements have a local hidden variable model**, for
any two settings of each party. -/
theorem isLocal_wernerState (hp : p * √2 ≤ 1) {a b : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    {ha : ∀ x, ‖a x‖ = 1} {hb : ∀ y, ‖b y‖ = 1}
    {q : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hq : IsQuantumModel (wernerState p h0 h1) (fun x => spinMeasurement (a x) (ha x))
      (fun y => spinMeasurement (b y) (hb y)) q) : IsLocal q :=
  isLocal_of_chsh hq.isBehaviour hq.isNoSignalling fun x y =>
    (abs_chshAt_wernerState_le h0 h1 hq x y).trans (by linarith)

/-- **The value `2√2 p` is attained.** -/
theorem exists_chsh_wernerState_eq :
    ∃ (a b : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1),
      chsh (wernerBehaviour p h0 h1 a b ha hb) = 2 * √2 * p := by
  set ex : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with hex
  set ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with hez
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have hxx : ⟪ex, ex⟫_ℝ = 1 := by simp [hex]
  have hzz : ⟪ez, ez⟫_ℝ = 1 := by simp [hez]
  have hxz : ⟪ex, ez⟫_ℝ = 0 := by simp [hex, hez, EuclideanSpace.inner_single_left]
  have hzx : ⟪ez, ex⟫_ℝ = 0 := by rw [real_inner_comm, hxz]
  have ha : ∀ x, ‖(![-ez, -ex] : Fin 2 → EuclideanSpace ℝ (Fin 3)) x‖ = 1 := fun x => by
    fin_cases x <;> simp [hex, hez]
  have hunit : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪v, v⟫_ℝ = 2 → ‖(√2)⁻¹ • v‖ = 1 := by
    intro v hv
    have hn : ‖v‖ = √2 := by rw [norm_eq_sqrt_real_inner, hv]
    rw [norm_smul, hn, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
  have hb : ∀ y, ‖(![(√2)⁻¹ • (ez + ex), (√2)⁻¹ • (ez - ex)] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) y‖ = 1 := fun y => by
    fin_cases y
    · refine hunit _ ?_
      simp only [inner_add_left, inner_add_right, hxx, hzz, hxz, hzx]
      norm_num
    · refine hunit _ ?_
      simp only [inner_sub_left, inner_sub_right, hxx, hzz, hxz, hzx]
      norm_num
  refine ⟨_, _, ha, hb, ?_⟩
  have hq := isQuantumModel_wernerBehaviour h0 h1 _ _ ha hb
  simp only [chsh, correlator_wernerState h0 h1 hq, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_neg_left, real_inner_smul_right, inner_add_right, inner_sub_right, hxx, hzz, hxz, hzx]
  field_simp
  linear_combination (-2 * p) * h2

end PhysicsMath.QuantumMechanics.Entanglement
