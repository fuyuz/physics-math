module

public import PhysicsMath.QuantumMechanics.OpenSystems.TwoLevel

/-!
# Bloch's equations

A spin ½ in a constant field and a field that rotates at almost its frequency, in the frame that
rotates with the field (`DrivenSystems/Rabi.lean`): the Hamiltonian `(Δ/2) σ_z + (ω₁/2) σ_x`
(`ħ = 1`), where `Δ` is the difference of the two frequencies and `ω₁` the strength of the rotating
field. The surroundings act through the jumps of `OpenSystems/TwoLevel.lean`: emission, absorption
and dephasing. Then the vector `(u, v, w) = (⟨σ_x⟩, ⟨σ_y⟩, ⟨σ_z⟩)` obeys Bloch's equations

`u' = -Δ v - u/T₂`, `v' = Δ u - ω₁ w - v/T₂`, `w' = ω₁ v - (w - w₀)/T₁`.

The level `b 1` is the upper one, `σ_z = |1⟩⟨1| - |0⟩⟨0|`.

## Physical assumptions
Lindblad's equation (`OpenSystems/Postulates.lean`).

## Inputs
The Hamiltonian in the rotating frame and the jumps. The drive does not change the jumps (a weak
drive).

## Main definitions
- `Magnetization`: the triple `(u, v, w)`
- `blochRHS`, `SolvesBloch`: Bloch's equations
- `spinOperator`, `blochVector`: the Pauli operators and their expectation values
- `driveHamiltonian`, `drivenGenerator`

## Main results
- `solvesBloch_blochVector`: **the Bloch vector of the two-level system obeys Bloch's equations**,
  with `1/T₁ = γ↑ + γ↓`, `1/T₂ = (γ↑ + γ↓ + γ₀ + γ₁)/2` and `w₀ = (γ↑ - γ↓)/(γ↑ + γ↓)`

## Not covered
A linearly polarized field (Bloch and Siegert), the general theory of relaxation (Wangsness, Bloch,
Redfield), a change of the jumps by a strong drive, spins larger than ½, spin diffusion.

## References
- F. Bloch, *Nuclear Induction*, Phys. Rev. **70**, 460 (1946)
- F. Bloch, A. Siegert, *Magnetic Resonance for Nonrotating Fields*, Phys. Rev. **57**, 522 (1940)
  (not covered)
- R. K. Wangsness, F. Bloch, *The Dynamical Theory of Nuclear Induction*, Phys. Rev. **89**, 728
  (1953) (not covered)
-/

@[expose] public section

open Set InnerProductSpace
open scoped NNReal InnerProductSpace

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open Foundations MixedStates MixedStates.DensityOperator Channels OpenSystems Mathematics

/-! ### The equations -/

/-- The three components `(u, v, w)` of the magnetization in the rotating frame: `u` along the
rotating field, `w` along the constant field, `v` perpendicular to both. -/
@[ext]
structure Magnetization where
  /-- The transverse component along the rotating field, `⟨σ_x⟩`. -/
  u : ℝ
  /-- The transverse component perpendicular to the rotating field, `⟨σ_y⟩`. -/
  v : ℝ
  /-- The component along the constant field, `⟨σ_z⟩`. -/
  w : ℝ

/-- The right-hand side of Bloch's equations with the detuning `Δ`, the strength `ω₁` of the
rotating field, the relaxation times `T₁`, `T₂` and the equilibrium value `w₀`. -/
noncomputable def blochRHS (Δ ω₁ T₁ T₂ w₀ : ℝ) (m : Magnetization) : Magnetization :=
  ⟨-Δ * m.v - m.u / T₂, Δ * m.u - ω₁ * m.w - m.v / T₂, ω₁ * m.v - (m.w - w₀) / T₁⟩

/-- **Bloch's equations** on the set of times `s`. -/
structure SolvesBloch (Δ ω₁ T₁ T₂ w₀ : ℝ) (m : ℝ → Magnetization) (s : Set ℝ) : Prop where
  /-- `u' = -Δ v - u/T₂`. -/
  u : ∀ t ∈ s, HasDerivWithinAt (fun r => (m r).u) (blochRHS Δ ω₁ T₁ T₂ w₀ (m t)).u s t
  /-- `v' = Δ u - ω₁ w - v/T₂`. -/
  v : ∀ t ∈ s, HasDerivWithinAt (fun r => (m r).v) (blochRHS Δ ω₁ T₁ T₂ w₀ (m t)).v s t
  /-- `w' = ω₁ v - (w - w₀)/T₁`. -/
  w : ∀ t ∈ s, HasDerivWithinAt (fun r => (m r).w) (blochRHS Δ ω₁ T₁ T₂ w₀ (m t)).w s t

/-! ### The two-level system -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (b : OrthonormalBasis (Fin 2) ℂ H)

/-- The Pauli operators `σ_x`, `σ_y`, `σ_z` of the two-level system; `b 1` is the upper level. -/
noncomputable def spinOperator : Fin 3 → Op H :=
  ![rankOne ℂ (b 0) (b 1) + rankOne ℂ (b 1) (b 0),
    Complex.I • rankOne ℂ (b 0) (b 1) - Complex.I • rankOne ℂ (b 1) (b 0),
    rankOne ℂ (b 1) (b 1) - rankOne ℂ (b 0) (b 0)]

/-- **The Bloch vector** `(⟨σ_x⟩, ⟨σ_y⟩, ⟨σ_z⟩)` of a state. -/
noncomputable def blochVector (ρ : DensityOperator H) : Magnetization :=
  ⟨(tr (ρ.op * spinOperator b 0)).re, (tr (ρ.op * spinOperator b 1)).re,
    (tr (ρ.op * spinOperator b 2)).re⟩

omit [CompleteSpace H] in
private theorem tr_mul_rankOne (X : Op H) (x y : H) : tr (X * rankOne ℂ x y) = ⟪y, X x⟫_ℂ := by
  set b := stdOrthonormalBasis ℂ H
  rw [tr, LinearMap.trace_eq_sum_inner _ b]
  have h : ∀ i, ⟪b i, (X * rankOne ℂ x y : Op H) (b i)⟫_ℂ = ⟪y, b i⟫_ℂ * ⟪b i, X x⟫_ℂ := fun i => by
    rw [mul_apply_eq_comp, rankOne_apply, map_smul, inner_smul_right]
  simp only [ContinuousLinearMap.coe_coe, h]
  exact b.sum_inner_mul_inner y (X x)

/-- The components of the Bloch vector from the matrix elements of the state. -/
theorem blochVector_eq (ρ : DensityOperator H) :
    blochVector b ρ = ⟨2 * (⟪b 1, ρ.op (b 0)⟫_ℂ).re, -2 * (⟪b 1, ρ.op (b 0)⟫_ℂ).im,
      population b ρ 1 - population b ρ 0⟩ := by
  have hρ : IsSelfAdjoint ρ.op := ρ.isPositive.isSelfAdjoint
  have h01 : ⟪b 0, ρ.op (b 1)⟫_ℂ = starRingEnd ℂ ⟪b 1, ρ.op (b 0)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hρ (b 0) (b 1)).symm
  have hadd : ∀ A B : Op H, tr (A + B) = tr A + tr B := fun A B => by simp [tr]
  have hsub : ∀ A B : Op H, tr (A - B) = tr A - tr B := fun A B => by simp [tr]
  ext
  · simp only [blochVector, spinOperator, Matrix.cons_val_zero, mul_add, hadd, tr_mul_rankOne,
      h01, Complex.add_re, Complex.conj_re]
    ring
  · simp only [blochVector, spinOperator, Matrix.cons_val_one, Matrix.cons_val_zero, mul_sub,
      mul_smul_comm, hsub, tr_smul, tr_mul_rankOne, h01, Complex.sub_re, Complex.I_mul_re,
      Complex.conj_im]
    ring
  · simp only [blochVector, spinOperator, Matrix.cons_val, mul_sub, hsub, tr_mul_rankOne,
      Complex.sub_re, population]

/-- The coupling `(ω₁/2) σ_x` to the rotating field. -/
noncomputable def driveCoupling (ω₁ : ℝ) : Op H :=
  ((ω₁ / 2 : ℝ) : ℂ) • spinOperator b 0

/-- **The Hamiltonian in the rotating frame**, `(Δ/2) σ_z + (ω₁/2) σ_x`. -/
noncomputable def driveHamiltonian (Δ ω₁ : ℝ) : Op H :=
  (levelHamiltonian b ![-Δ / 2, Δ / 2] : Op H) + driveCoupling b ω₁

omit [FiniteDimensional ℂ H] in
theorem isSelfAdjoint_driveHamiltonian (Δ ω₁ : ℝ) : IsSelfAdjoint (driveHamiltonian b Δ ω₁) := by
  refine (levelHamiltonian b ![-Δ / 2, Δ / 2]).2.add ?_
  refine IsSelfAdjoint.smul (Complex.conj_ofReal _) ?_
  rw [isSelfAdjoint_iff, spinOperator, Matrix.cons_val_zero, star_add,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
    adjoint_rankOne, add_comm]

/-- The generator of the driven two-level system: the Hamiltonian in the rotating frame and the
jumps `c` of emission, absorption and dephasing. -/
noncomputable def drivenGenerator (Δ ω₁ : ℝ) (c : Fin 2 → Fin 2 → ℂ) : SuperOp H H :=
  lindbladian (driveHamiltonian b Δ ω₁) (levelJumps b c)

omit [FiniteDimensional ℂ H] in
private theorem drivenGenerator_apply (Δ ω₁ : ℝ) (c : Fin 2 → Fin 2 → ℂ) (X : Op H) :
    drivenGenerator b Δ ω₁ c X = levelGenerator b ![-Δ / 2, Δ / 2] c X
      + -Complex.I • (driveCoupling b ω₁ * X - X * driveCoupling b ω₁) := by
  simp only [drivenGenerator, levelGenerator, driveHamiltonian, lindbladian_apply, add_mul,
    mul_add]
  rw [add_sub_add_comm, smul_add]
  abel

omit [FiniteDimensional ℂ H] in
private theorem inner_drivenGenerator (Δ ω₁ : ℝ) (c : Fin 2 → Fin 2 → ℂ) (X : Op H)
    (a d : Fin 2) :
    ⟪b a, drivenGenerator b Δ ω₁ c X (b d)⟫_ℂ
      = ⟪b a, levelGenerator b ![-Δ / 2, Δ / 2] c X (b d)⟫_ℂ
        - Complex.I * (ω₁ / 2 : ℝ) * (⟪b (1 - a), X (b d)⟫_ℂ - ⟪b a, X (b (1 - d))⟫_ℂ) := by
  have h1 : ⟪b a, (spinOperator b 0 * X) (b d)⟫_ℂ = ⟪b (1 - a), X (b d)⟫_ℂ := by
    simp only [spinOperator, Matrix.cons_val_zero, mul_apply_eq_comp, _root_.add_apply,
      rankOne_apply, inner_add_right, inner_smul_right, b.inner_eq_ite]
    fin_cases a <;> simp
  have h2 : ⟪b a, (X * spinOperator b 0) (b d)⟫_ℂ = ⟪b a, X (b (1 - d))⟫_ℂ := by
    simp only [spinOperator, Matrix.cons_val_zero, mul_apply_eq_comp, _root_.add_apply,
      rankOne_apply, map_add, map_smul, inner_add_right, inner_smul_right, b.inner_eq_ite]
    fin_cases d <;> simp
  rw [drivenGenerator_apply]
  simp only [driveCoupling, smul_mul_assoc, mul_smul_comm, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, inner_add_right, inner_sub_right, inner_smul_right, h1, h2]
  ring

variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}

private theorem hasDerivWithinAt_inner {L : SuperOp H H} (h : IsGenerator f L)
    (ρ : DensityOperator H) (a d : Fin 2) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s => ⟪b a, (f s.toNNReal ρ).op (b d)⟫_ℂ)
      ⟪b a, L (f t.toNNReal ρ).op (b d)⟫_ℂ (Ici 0) t := by
  let φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b a)).comp (ContinuousLinearMap.apply ℂ H (b d))
  exact (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt ρ ht)

/-- **Bloch's equations**: the Bloch vector of the driven two-level system with emission
(`γ↓ = |c 1 0|²`), absorption (`γ↑ = |c 0 1|²`) and dephasing obeys them, with
`1/T₁ = γ↑ + γ↓`, `1/T₂ = (γ↑ + γ↓ + γ₀ + γ₁)/2` and `w₀ = (γ↑ - γ↓)/(γ↑ + γ↓)`. -/
theorem solvesBloch_blochVector {Δ ω₁ : ℝ} {c : Fin 2 → Fin 2 → ℂ}
    (h : IsGenerator f (drivenGenerator b Δ ω₁ c)) (ρ : DensityOperator H) :
    SolvesBloch Δ ω₁ (levelRates c 0 1 + levelRates c 1 0)⁻¹
      ((levelRates c 0 0 + levelRates c 0 1 + levelRates c 1 0 + levelRates c 1 1) / 2)⁻¹
      ((levelRates c 0 1 - levelRates c 1 0) / (levelRates c 0 1 + levelRates c 1 0))
      (fun t => blochVector b (f t.toNNReal ρ)) (Ici 0) := by
  have hw0 : (levelRates c 0 1 + levelRates c 1 0)
      * ((levelRates c 0 1 - levelRates c 1 0) / (levelRates c 0 1 + levelRates c 1 0))
      = levelRates c 0 1 - levelRates c 1 0 := by
    by_cases h0 : levelRates c 0 1 + levelRates c 1 0 = 0
    · have h1 : (0 : ℝ) ≤ levelRates c 0 1 := sq_nonneg _
      have h2 : (0 : ℝ) ≤ levelRates c 1 0 := sq_nonneg _
      rw [h0, zero_mul]
      linarith
    · rw [mul_div_cancel₀ _ h0]
  -- the matrix elements of the generator
  have hcoh : ∀ X : Op H, ⟪b 1, drivenGenerator b Δ ω₁ c X (b 0)⟫_ℂ
      = (-Complex.I * Δ
          - ((levelRates c 0 0 + levelRates c 0 1 + levelRates c 1 0 + levelRates c 1 1) / 2 : ℝ))
          * ⟪b 1, X (b 0)⟫_ℂ
        - Complex.I * (ω₁ / 2 : ℝ) * (⟪b 0, X (b 0)⟫_ℂ - ⟪b 1, X (b 1)⟫_ℂ) := fun X => by
    rw [inner_drivenGenerator, inner_levelGenerator, ite_eq_right one_ne_zero, add_zero]
    simp only [escapeRate, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self,
      sub_zero]
    push_cast
    ring
  have hpop : ∀ (X : Op H) (a : Fin 2), ⟪b a, drivenGenerator b Δ ω₁ c X (b a)⟫_ℂ
      = -(escapeRate c a : ℂ) * ⟪b a, X (b a)⟫_ℂ
        + ∑ i, (levelRates c i a : ℂ) * ⟪b i, X (b i)⟫_ℂ
        - Complex.I * (ω₁ / 2 : ℝ)
          * (⟪b (1 - a), X (b a)⟫_ℂ - ⟪b a, X (b (1 - a))⟫_ℂ) := fun X a => by
    rw [inner_drivenGenerator, inner_levelGenerator, ite_eq_left rfl]
    ring
  have hherm : ∀ s : ℝ, ⟪b 0, (f s.toNNReal ρ).op (b 1)⟫_ℂ
      = starRingEnd ℂ ⟪b 1, (f s.toNNReal ρ).op (b 0)⟫_ℂ := fun s => by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (f s.toNNReal ρ).isPositive.isSelfAdjoint (b 0) (b 1)).symm
  have hsum : ∀ s : ℝ, population b (f s.toNNReal ρ) 0 + population b (f s.toNNReal ρ) 1 = 1 :=
    fun s => population_zero_add_one b _
  have hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s => ⟪b 1, (f s.toNNReal ρ).op (b 0)⟫_ℂ)
      ⟪b 1, drivenGenerator b Δ ω₁ c (f t.toNNReal ρ).op (b 0)⟫_ℂ (Ici 0) t := fun t ht =>
    hasDerivWithinAt_inner b h ρ 1 0 ht
  have hp : ∀ a, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s => population b (f s.toNNReal ρ) a)
      (⟪b a, drivenGenerator b Δ ω₁ c (f t.toNNReal ρ).op (b a)⟫_ℂ).re (Ici 0) t := fun a t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_inner b h ρ a a ht)
  simp only [blochVector_eq]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).const_mul
      2).congr_deriv ?_
    rw [hcoh]
    simp only [blochRHS, Complex.reCLM_apply, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, div_inv_eq_mul]
    have him : ∀ a, (⟪b a, (f t.toNNReal ρ).op (b a)⟫_ℂ).im = 0 := fun a =>
      (RCLike.nonneg_iff.mp ((f t.toNNReal ρ).isPositive.inner_nonneg_right (b a))).2
    simp only [him]
    ring
  · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).const_mul
      (-2)).congr_deriv ?_
    rw [hcoh]
    simp only [blochRHS, population, Complex.imCLM_apply, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, div_inv_eq_mul]
    ring
  · refine ((hp 1 t ht).sub (hp 0 t ht)).congr_deriv ?_
    have h1 : (1 : Fin 2) - 1 = 0 := rfl
    have h2 : (1 : Fin 2) - 0 = 1 := rfl
    rw [hpop, hpop, h1, h2]
    simp only [blochRHS, escapeRate, population, Fin.sum_univ_two, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      hherm, Complex.conj_re, Complex.conj_im, div_inv_eq_mul]
    have h3 := hsum t
    simp only [population] at h3
    linear_combination (-1 : ℝ) * hw0 + (levelRates c 0 1 - levelRates c 1 0) * h3

end PhysicsMath.QuantumMechanics.MagneticResonance
