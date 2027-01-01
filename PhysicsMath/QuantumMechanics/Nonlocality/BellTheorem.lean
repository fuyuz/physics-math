module

public import PhysicsMath.QuantumMechanics.Composite.Examples.BellState
public import PhysicsMath.QuantumMechanics.Nonlocality.CHSH

/-!
# Bell's theorem

Two qubits in the Bell state `(↑↑ + ↓↓)/√2`. The first party measures `σz` or `σx`, the second
`(σz + σx)/√2` or `(σz - σx)/√2`. Then `CHSH = 2√2 > 2`, so no local hidden variable model
reproduces these quantum probabilities.

The theorem says that the assumptions of a local hidden variable model (measurement independence
and locality, with one outcome per run) cannot all hold together with these predictions of quantum
mechanics. It does not decide which of them nature gives up, and it is not itself a statement
about experiments: their loopholes are not covered.

## Main results
- `chsh_bellBehaviour`: the CHSH value is `2√2`, so Tsirelson's bound is attained
- `bell_theorem`: **Bell's theorem**: there is a quantum behaviour that is not local

## References
- J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics 1, 195 (1964)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.6
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator

/-- Two operators on `ℂ²` that agree on all spinors `(a, b)` are equal. -/
theorem spinor_clm_ext {S T : Spinor →L[ℂ] Spinor} (h : ∀ a b : ℂ, S !₂[a, b] = T !₂[a, b]) :
    S = T := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = !₂[v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  exact h _ _

/-- The operator of `σz`. -/
noncomputable abbrev sZ : Spinor →L[ℂ] Spinor := (pauliZ : Spinor →L[ℂ] Spinor)

/-- The operator of `σx`. -/
noncomputable abbrev sX : Spinor →L[ℂ] Spinor := (pauliX : Spinor →L[ℂ] Spinor)

/-- `σz² = 1`. -/
theorem sZ_mul_sZ : sZ * sZ = 1 :=
  spinor_clm_ext fun a b => by simp [pauliZ_apply]

/-- `σx² = 1`. -/
theorem sX_mul_sX : sX * sX = 1 :=
  spinor_clm_ext fun a b => by simp [pauliX_apply]

/-- `σz` and `σx` anticommute. -/
theorem sZ_mul_sX_add : sZ * sX + sX * sZ = 0 :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliZ_apply, pauliX_apply]

/-- `(1/√2)(σz + c σx)` is an involution for `c = ±1`. -/
theorem tilted_mul_self (c : ℂ) (hc : c * c = 1) :
    ((√2 : ℂ)⁻¹ • (sZ + c • sX)) * ((√2 : ℂ)⁻¹ • (sZ + c • sX)) = 1 := by
  have h : (sZ + c • sX) * (sZ + c • sX) = (2 : ℂ) • 1 := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hc, sZ_mul_sZ, sX_mul_sX, one_smul,
      mul_smul_comm, smul_mul_assoc, eq_neg_of_add_eq_zero_left sZ_mul_sX_add, smul_neg]
    module
  rw [smul_mul_smul_comm, h, smul_smul, inv_sqrt_two_mul_self, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- `(1/√2)(σz + c σx)` is self-adjoint for real `c`. -/
theorem isSelfAdjoint_tilted (c : ℝ) : IsSelfAdjoint ((√2 : ℂ)⁻¹ • (sZ + (c : ℂ) • sX)) := by
  have h1 : IsSelfAdjoint ((√2 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  have h2 : IsSelfAdjoint (c : ℂ) := Complex.conj_ofReal _
  exact h1.smul (pauliZ.2.add (h2.smul pauliX.2))

/-- The measurements of the first party: `σz` for the setting `0`, `σx` for the setting `1`. -/
noncomputable def aliceMeasurement : Fin 2 → ProjectiveMeasurement Spinor (Fin 2) :=
  ![ofInvolution sZ pauliZ.2 sZ_mul_sZ, ofInvolution sX pauliX.2 sX_mul_sX]

/-- The measurements of the second party: `(σz + σx)/√2` for the setting `0`, `(σz - σx)/√2` for
the setting `1`. -/
noncomputable def bobMeasurement : Fin 2 → ProjectiveMeasurement Spinor (Fin 2) :=
  ![ofInvolution _ (isSelfAdjoint_tilted 1) (tilted_mul_self _ (by simp)),
    ofInvolution _ (isSelfAdjoint_tilted (-1)) (tilted_mul_self _ (by simp))]

/-- The probabilities of the outcomes of these measurements in the Bell state. -/
noncomputable def bellBehaviour : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) := fun a b x y =>
  (DensityOperator.ofState bell).expectation
    ((jointMeasurement (aliceMeasurement x) (bobMeasurement y)).proj (a, b))

/-- `bellBehaviour` is a quantum model. -/
theorem isQuantumModel_bellBehaviour :
    IsQuantumModel (DensityOperator.ofState bell) aliceMeasurement bobMeasurement
      bellBehaviour :=
  ⟨fun _ _ => ⟨_, isJointLocalMeasurement_jointMeasurement _ _, fun _ _ => rfl⟩⟩

/-- `bellBehaviour` is a quantum behaviour. -/
theorem isQuantum_bellBehaviour : IsQuantum bellBehaviour :=
  ⟨Spinor, Spinor, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, _, isQuantumModel_bellBehaviour⟩

/-- `⟪bell, a ⊗ b⟫ = (a₀ b₀ + a₁ b₁)/√2`. -/
theorem inner_bellVec_tmul (a₀ a₁ b₀ b₁ : ℂ) :
    ⟪bellVec, (!₂[a₀, a₁] : Spinor) ⊗ₜ[ℂ] (!₂[b₀, b₁] : Spinor)⟫_ℂ
      = (√2 : ℂ)⁻¹ * (a₀ * b₀ + a₁ * b₁) := by
  refine (inner_conj_symm (𝕜 := ℂ) (E := Spinor ⊗[ℂ] Spinor) _ _).symm.trans ?_
  rw [inner_tmul_bellVec]
  simp [map_mul, map_add, map_inv₀, Complex.conj_ofReal]

/-- The expectation value of `S ⊗ T` in the Bell state. -/
theorem expectation_bell_mapL (S T : Spinor →L[ℂ] Spinor) :
    (DensityOperator.ofState bell).expectation (TensorProduct.mapL S T)
      = ((√2 : ℂ)⁻¹ * (⟪bellVec, S !₂[1, 0] ⊗ₜ[ℂ] T !₂[1, 0]⟫_ℂ
        + ⟪bellVec, S !₂[0, 1] ⊗ₜ[ℂ] T !₂[0, 1]⟫_ℂ)).re := by
  rw [DensityOperator.expectation_ofState, Foundations.expectation]
  change (⟪bellVec, TensorProduct.mapL S T bellVec⟫_ℂ).re = _
  have h : TensorProduct.mapL S T bellVec
      = (√2 : ℂ)⁻¹ • (S !₂[1, 0] ⊗ₜ[ℂ] T !₂[1, 0] + S !₂[0, 1] ⊗ₜ[ℂ] T !₂[0, 1]) := by
    rw [bellVec, map_smul, map_add, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul]
  rw [h]
  exact congrArg Complex.re ((inner_smul_right (𝕜 := ℂ) (E := Spinor ⊗[ℂ] Spinor) _ _ _).trans
    (congrArg _ (inner_add_right (𝕜 := ℂ) (E := Spinor ⊗[ℂ] Spinor) _ _ _)))

/-- The correlations of the Pauli observables in the Bell state:
`⟨σz σz⟩ = ⟨σx σx⟩ = 1` and `⟨σz σx⟩ = ⟨σx σz⟩ = 0`. -/
theorem expectation_bell_pauli :
    (DensityOperator.ofState bell).expectation (TensorProduct.mapL sZ sZ) = 1 ∧
    (DensityOperator.ofState bell).expectation (TensorProduct.mapL sX sX) = 1 ∧
    (DensityOperator.ofState bell).expectation (TensorProduct.mapL sZ sX) = 0 ∧
    (DensityOperator.ofState bell).expectation (TensorProduct.mapL sX sZ) = 0 := by
  have h2 := inv_sqrt_two_mul_self
  simp only [expectation_bell_mapL, pauliZ_apply, pauliX_apply, inner_bellVec_tmul]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg, neg_zero, mul_add, h2]
  norm_num

/-- The observables of the first party. -/
theorem signed_aliceMeasurement :
    signed (aliceMeasurement 0) = sZ ∧ signed (aliceMeasurement 1) = sX :=
  ⟨signed_ofInvolution sZ pauliZ.2 sZ_mul_sZ, signed_ofInvolution sX pauliX.2 sX_mul_sX⟩

/-- The observables of the second party. -/
theorem signed_bobMeasurement :
    signed (bobMeasurement 0) = (√2 : ℂ)⁻¹ • (sZ + ((1 : ℝ) : ℂ) • sX) ∧
      signed (bobMeasurement 1) = (√2 : ℂ)⁻¹ • (sZ + ((-1 : ℝ) : ℂ) • sX) :=
  ⟨signed_ofInvolution _ (isSelfAdjoint_tilted 1) (tilted_mul_self _ (by simp)),
    signed_ofInvolution _ (isSelfAdjoint_tilted (-1)) (tilted_mul_self _ (by simp))⟩

/-- **The quantum value of CHSH**: `2√2`, which by Tsirelson's bound is the largest possible. -/
theorem chsh_bellBehaviour : chsh bellBehaviour = 2 * √2 := by
  obtain ⟨hzz, hxx, hzx, hxz⟩ := expectation_bell_pauli
  have hsum : ∀ (S : Spinor →L[ℂ] Spinor) (c : ℝ),
      (DensityOperator.ofState bell).expectation
          (TensorProduct.mapL S ((√2 : ℂ)⁻¹ • (sZ + (c : ℂ) • sX)))
        = (√2)⁻¹ * ((DensityOperator.ofState bell).expectation (TensorProduct.mapL S sZ)
          + c * (DensityOperator.ofState bell).expectation (TensorProduct.mapL S sX)) := by
    intro S c
    rw [TensorProduct.mapL_smul_right, TensorProduct.mapL_add_right,
      TensorProduct.mapL_smul_right, ← Complex.ofReal_inv, expectation_smul, expectation_add,
      expectation_smul]
  have h : (2 : ℝ) * √2 = 4 * (√2)⁻¹ := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
    field_simp
    linear_combination 2 * h2
  simp only [chsh, isQuantumModel_bellBehaviour.correlator_eq, signed_aliceMeasurement.1,
    signed_aliceMeasurement.2, signed_bobMeasurement.1, signed_bobMeasurement.2, hsum, hzz, hxx,
    hzx, hxz]
  rw [h]
  ring

/-- The Bell behaviour violates the CHSH inequality, so it has no local model. -/
theorem not_isLocal_bellBehaviour : ¬ IsLocal bellBehaviour := by
  intro h
  have h1 := h.abs_chsh_le_two
  rw [chsh_bellBehaviour, abs_of_nonneg (by positivity)] at h1
  have h2 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  linarith

/-- **Bell's theorem**: there are quantum correlations that no local hidden variable model
reproduces. -/
theorem bell_theorem :
    ∃ p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2), IsQuantum p ∧ ¬ IsLocal p :=
  ⟨bellBehaviour, isQuantum_bellBehaviour, not_isLocal_bellBehaviour⟩

end PhysicsMath.QuantumMechanics.Nonlocality
