module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.Mathematics.OperatorMultiplication
public import PhysicsMath.ParticlePhysics.DiracEquation.Algebra
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The Dirac Hamiltonian in momentum space

`h(ξ) = 2π α·ξ + β M`, with `ħ = c = 1` and `ξ` the momentum divided by `2π`, the variable of
Mathlib's Fourier transform. With `-i ∇` for the momentum `2π ξ` this is the Hamiltonian of the
Dirac equation `i ∂ₜψ = (-i α·∇ + β M) ψ`. Its square is `ω(ξ)²`, so the energies are `±ω`;
`P(ξ) = (1 + h/ω)/2` projects onto `+ω`, and `e^{iht} = e^{iωt} P + e^{-iωt} (1 - P)`.

## Physical assumptions
- Dirac matrices: Hermitian `α₁, α₂, α₃, β` with the relations `IsDiracFamily`.

## Main definitions
- `IsHermitianDirac α β`
- `hamil α β M ξ`, `energyProj α β M ξ`, `evolution α β M t ξ`

## Main results
- `hamil_mul_self`: `h² = ω²`
- `evolution_add`, `star_evolution`, `evolution_mul_energyProj`

## Not covered
Massless fermions.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Matrix SchwartzMap FourierTransform TopologicalSpace
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real Topology ContDiff Distributions

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The space `ℂ^m` of the values of a spinor. -/
abbrev Spinor (m : Type) := EuclideanSpace ℂ m

/-- The space of solutions of the Dirac equation, `L²(ℝ³; ℂ^m)` in momentum space. -/
abbrev Solutions (m : Type) [Fintype m] := Lp (Spinor m) 2 (volume : Measure (Space 3))

/-- **Dirac matrices**: Hermitian matrices with the relations of Dirac. -/
structure IsHermitianDirac (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) : Prop
    extends IsDiracFamily α β where
  /-- The `αᵢ` are Hermitian. -/
  alpha_hermitian : ∀ i, (α i).IsHermitian
  /-- `β` is Hermitian. -/
  beta_hermitian : β.IsHermitian

variable {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-! ### The Hamiltonian in momentum space -/

/-- The **Dirac Hamiltonian** `h(ξ) = 2π α·ξ + β M`. -/
def hamil (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (ξ : Space 3) :
    Spinor m →L[ℂ] Spinor m :=
  toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β M fun i => 2 * π * ξ i)

/-- `h(ξ) = ∑ᵢ 2π ξᵢ αᵢ + M β`, as operators. -/
theorem hamil_eq_sum (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (ξ : Space 3) :
    hamil α β M ξ = (∑ i, ((2 * π * ξ i : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (α i))
      + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β := by
  simp only [hamil, diracMatrix, map_add, map_sum, map_smul]

theorem continuous_hamil : Continuous (hamil α β M) := by
  rw [funext (hamil_eq_sum α β M)]
  fun_prop

/-- `h(ξ)² = ω(ξ)²`. -/
theorem hamil_mul_self (h : IsHermitianDirac α β) (ξ : Space 3) :
    hamil α β M ξ * hamil α β M ξ = ((freq M ξ : ℂ) ^ 2) • 1 := by
  rw [hamil, ← map_mul, h.sq_diracMatrix, map_smul, map_one]
  congr 1
  rw [← Complex.ofReal_pow, freq_sq, mul_pow (2 * π), EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, add_comm (M ^ 2)]
  simp only [mul_pow]

theorem star_hamil (h : IsHermitianDirac α β) (ξ : Space 3) :
    star (hamil α β M ξ) = hamil α β M ξ := by
  rw [hamil, ← map_star, star_eq_conjTranspose]
  congr 1
  simp only [diracMatrix, conjTranspose_add, conjTranspose_sum, conjTranspose_smul,
    (h.alpha_hermitian _).eq, h.beta_hermitian.eq, ← starRingEnd_apply, Complex.conj_ofReal]

/-- `h(ξ) / ω(ξ)`, the sign of the energy. -/
def energySign (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (ξ : Space 3) :
    Spinor m →L[ℂ] Spinor m :=
  ((freq M ξ : ℂ))⁻¹ • hamil α β M ξ

theorem continuous_energySign (hM : 0 < M) : Continuous (energySign α β M) :=
  ((Complex.continuous_ofReal.comp (continuous_freq M)).inv₀ fun ξ =>
    Complex.ofReal_ne_zero.2 (freq_pos hM ξ).ne').smul continuous_hamil

theorem energySign_mul_self (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    energySign α β M ξ * energySign α β M ξ = 1 := by
  have h0 : (freq M ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hM ξ).ne'
  rw [energySign, smul_mul_smul_comm, hamil_mul_self h, smul_smul, ← sq, ← mul_pow,
    inv_mul_cancel₀ h0, one_pow, one_smul]

theorem star_energySign (h : IsHermitianDirac α β) (ξ : Space 3) :
    star (energySign α β M ξ) = energySign α β M ξ := by
  rw [energySign, star_smul, star_hamil h, ← starRingEnd_apply, map_inv₀, Complex.conj_ofReal]

theorem norm_energySign_le (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    ‖energySign α β M ξ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h1 : ‖energySign α β M ξ v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h2 : ⟪energySign α β M ξ v, energySign α β M ξ v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_energySign h, ← mul_apply_eq_comp, energySign_mul_self h hM, one_apply_eq_self]
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, h2]
  rw [h1, one_mul]

/-- The projection `P(ξ) = (1 + h(ξ)/ω(ξ))/2` onto the positive energy. -/
def energyProj (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (ξ : Space 3) :
    Spinor m →L[ℂ] Spinor m :=
  (2 : ℂ)⁻¹ • (1 + energySign α β M ξ)

theorem norm_energyProj_le (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    ‖energyProj α β M ξ‖ ≤ 1 := by
  have h1 : ‖(1 : Spinor m →L[ℂ] Spinor m) + energySign α β M ξ‖ ≤ 2 :=
    (norm_add_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le
      (norm_energySign_le h hM ξ)).trans_eq one_add_one_eq_two)
  rw [energyProj, norm_smul, norm_inv, Complex.norm_two, inv_mul_le_iff₀ two_pos, mul_one]
  exact h1

theorem norm_one_sub_energyProj_le (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    ‖1 - energyProj α β M ξ‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le
    (norm_energyProj_le h hM ξ)).trans_eq one_add_one_eq_two)

theorem isBddContinuous_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) :
    IsBddContinuous (energyProj α β M) :=
  ⟨((continuous_const.add (continuous_energySign (α := α) (β := β) hM)).const_smul
    (2 : ℂ)⁻¹ :), 1, norm_energyProj_le h hM⟩

theorem isBddContinuous_one_sub_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) :
    IsBddContinuous fun ξ => 1 - energyProj α β M ξ :=
  ⟨continuous_const.sub (isBddContinuous_energyProj h hM).continuous, 2,
    norm_one_sub_energyProj_le h hM⟩

theorem energyProj_mul_self (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    energyProj α β M ξ * energyProj α β M ξ = energyProj α β M ξ := by
  simp only [energyProj, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one,
    energySign_mul_self h hM]
  module

theorem star_energyProj (h : IsHermitianDirac α β) (ξ : Space 3) :
    star (energyProj α β M ξ) = energyProj α β M ξ := by
  simp only [energyProj, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, map_add]
  rw [← ContinuousLinearMap.star_eq_adjoint (energySign α β M ξ),
    ← ContinuousLinearMap.star_eq_adjoint 1, star_one, star_energySign h, map_inv₀, map_ofNat]

theorem energySign_mul_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    energySign α β M ξ * energyProj α β M ξ = energyProj α β M ξ := by
  simp only [energyProj, mul_smul_comm, mul_add, mul_one, energySign_mul_self h hM]
  rw [add_comm]

theorem energySign_mul_one_sub_energyProj (h : IsHermitianDirac α β) (hM : 0 < M)
    (ξ : Space 3) :
    energySign α β M ξ * (1 - energyProj α β M ξ) = -(1 - energyProj α β M ξ) := by
  rw [mul_sub, mul_one, energySign_mul_energyProj h hM, energyProj]
  module

theorem energyProj_mul_energySign (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    energyProj α β M ξ * energySign α β M ξ = energyProj α β M ξ := by
  refine Eq.trans ?_ (energySign_mul_energyProj h hM ξ)
  simp only [energyProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]

theorem hamil_eq_freq_smul_energySign (hM : 0 < M) (ξ : Space 3) :
    hamil α β M ξ = (freq M ξ : ℂ) • energySign α β M ξ := by
  rw [energySign, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (freq_pos hM ξ).ne'), one_smul]

/-- `h P = ω P`. -/
theorem hamil_mul_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    hamil α β M ξ * energyProj α β M ξ = (freq M ξ : ℂ) • energyProj α β M ξ := by
  rw [hamil_eq_freq_smul_energySign hM, smul_mul_assoc, energySign_mul_energyProj h hM]

/-- `h (1 - P) = -ω (1 - P)`. -/
theorem hamil_mul_one_sub_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    hamil α β M ξ * (1 - energyProj α β M ξ)
      = (-(freq M ξ : ℂ)) • (1 - energyProj α β M ξ) := by
  rw [hamil_eq_freq_smul_energySign hM, smul_mul_assoc, energySign_mul_one_sub_energyProj h hM,
    smul_neg]
  exact (neg_smul _ _).symm

/-- `P h = ω P`. -/
theorem energyProj_mul_hamil (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    energyProj α β M ξ * hamil α β M ξ = (freq M ξ : ℂ) • energyProj α β M ξ := by
  rw [hamil_eq_freq_smul_energySign hM, mul_smul_comm, energyProj_mul_energySign h hM]

/-- `(1 - P) h = -ω (1 - P)`. -/
theorem one_sub_energyProj_mul_hamil (h : IsHermitianDirac α β) (hM : 0 < M) (ξ : Space 3) :
    (1 - energyProj α β M ξ) * hamil α β M ξ
      = (-(freq M ξ : ℂ)) • (1 - energyProj α β M ξ) := by
  have h1 : (1 - energyProj α β M ξ) * energySign α β M ξ = -(1 - energyProj α β M ξ) := by
    rw [sub_mul, one_mul, energyProj_mul_energySign h hM, energyProj]
    module
  rw [hamil_eq_freq_smul_energySign hM, mul_smul_comm, h1, smul_neg]
  exact (neg_smul _ _).symm

/-! ### The time evolution in momentum space -/

/-- The phase `e^{iω(ξ)t}`. -/
def freqPhase (M t : ℝ) (ξ : Space 3) : ℂ := Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I)

theorem freqPhase_add (M s t : ℝ) (ξ : Space 3) :
    freqPhase M (s + t) ξ = freqPhase M s ξ * freqPhase M t ξ := by
  rw [freqPhase, freqPhase, freqPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem freqPhase_zero (M : ℝ) (ξ : Space 3) : freqPhase M 0 ξ = 1 := by
  simp [freqPhase]

theorem conj_freqPhase (M t : ℝ) (ξ : Space 3) : conj (freqPhase M t ξ) = freqPhase M (-t) ξ := by
  rw [freqPhase, freqPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, ← neg_mul, ← Complex.ofReal_neg, mul_neg]

theorem norm_freqPhase (M t : ℝ) (ξ : Space 3) : ‖freqPhase M t ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_freqPhase (M t : ℝ) : Continuous (freqPhase M t) := by
  have := continuous_freq (d := 3) M
  unfold freqPhase
  fun_prop

/-- The evolution `e^{ih(ξ)t} = e^{iωt} P + e^{-iωt} (1 - P)`. -/
def evolution (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M t : ℝ) (ξ : Space 3) :
    Spinor m →L[ℂ] Spinor m :=
  freqPhase M t ξ • energyProj α β M ξ + freqPhase M (-t) ξ • (1 - energyProj α β M ξ)

theorem evolution_add (h : IsHermitianDirac α β) (hM : 0 < M) (s t : ℝ) (ξ : Space 3) :
    evolution α β M (s + t) ξ = evolution α β M s ξ * evolution α β M t ξ := by
  have hP := energyProj_mul_self h hM ξ
  have h1 : energyProj α β M ξ * (1 - energyProj α β M ξ) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  have h2 : (1 - energyProj α β M ξ) * energyProj α β M ξ = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have h3 : (1 - energyProj α β M ξ) * (1 - energyProj α β M ξ) = 1 - energyProj α β M ξ := by
    rw [mul_sub, mul_one, h2, sub_zero]
  simp only [evolution, add_mul, mul_add, smul_mul_smul_comm, hP, h1, h2, h3, neg_add,
    freqPhase_add]
  module

@[simp]
theorem evolution_zero (ξ : Space 3) : evolution α β M 0 ξ = 1 := by
  simp [evolution]

theorem star_evolution (h : IsHermitianDirac α β) (t : ℝ) (ξ : Space 3) :
    star (evolution α β M t ξ) = evolution α β M (-t) ξ := by
  simp only [evolution, ContinuousLinearMap.star_eq_adjoint, map_add, map_smulₛₗ, map_sub]
  rw [← ContinuousLinearMap.star_eq_adjoint (energyProj α β M ξ),
    ← ContinuousLinearMap.star_eq_adjoint 1, star_one, star_energyProj h, conj_freqPhase,
    conj_freqPhase]

/-- **The evolution does not increase the norm**: it is unitary. -/
theorem norm_evolution_le_one (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (ξ : Space 3) :
    ‖evolution α β M t ξ‖ ≤ 1 := by
  have e : star (evolution α β M t ξ) * evolution α β M t ξ = 1 := by
    rw [star_evolution h, ← evolution_add h hM, neg_add_cancel, evolution_zero]
  have h1 := CStarRing.norm_star_mul_self (x := evolution α β M t ξ)
  rw [e] at h1
  have h2 : ‖(1 : Spinor m →L[ℂ] Spinor m)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (evolution α β M t ξ)]

theorem norm_evolution_le (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (ξ : Space 3) :
    ‖evolution α β M t ξ‖ ≤ 3 :=
  (norm_evolution_le_one h hM t ξ).trans (by norm_num)

theorem isBddContinuous_evolution (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) :
    IsBddContinuous (evolution α β M t) := by
  have hP := (isBddContinuous_energyProj h hM).continuous
  exact ⟨((continuous_freqPhase M t).smul hP).add
    ((continuous_freqPhase M (-t)).smul (continuous_const.sub hP)), 3,
    norm_evolution_le h hM t⟩

theorem evolution_mul_energyProj (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (ξ : Space 3) :
    evolution α β M t ξ * energyProj α β M ξ = freqPhase M t ξ • energyProj α β M ξ := by
  have hP := energyProj_mul_self h hM ξ
  rw [evolution, add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, one_mul, hP, sub_self,
    smul_zero, add_zero]

theorem energyProj_mul_evolution (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (ξ : Space 3) :
    energyProj α β M ξ * evolution α β M t ξ = evolution α β M t ξ * energyProj α β M ξ := by
  have hP := energyProj_mul_self h hM ξ
  rw [evolution_mul_energyProj h hM, evolution, mul_add, mul_smul_comm, mul_smul_comm, mul_sub,
    mul_one, hP, sub_self, smul_zero, add_zero]

end PhysicsMath.QuantumFieldTheory.DiracField
