module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.QuantumMechanics.Metrology.QuantumFisher

/-!
# Parameters encoded by a unitary rotation, and error propagation

For the states `ρ(θ) = e^{-iθG} ρ e^{iθG}` the derivative is `-i [G, ρ]`, and in an eigenbasis of
`ρ` the quantum Fisher information is `F = 2 ∑ (λᵢ - λⱼ)²/(λᵢ + λⱼ) |Gᵢⱼ|²`, the same for every
`θ`. It is at most `4 Var G`, with equality for pure states. For every observable `A` the error
propagation formula gives a lower bound, `F ≥ |⟨[A, G]⟩|²/Var A`.

## Physical assumptions
The probabilities of generalized measurements (`Metrology/Measurement`); the parameter enters by
the unitary rotation with the generator `G`, which describes the apparatus. No new postulate.

## Main definitions
- `rotatedState ρ G θ`, `rotationDeriv ρ G`
- `stateVariance ρ A`: `⟨(A - ⟨A⟩)²⟩`

## Main results
- `hasDerivAt_rotatedState`
- `quantumFisher_rotationDeriv`, `quantumFisher_rotatedState`
- `quantumFisher_rotationDeriv_le_variance`: `F ≤ 4 Var G`
- `quantumFisher_rotationDeriv_le_width`: `F ≤ (g_max - g_min)²`
- `quantumFisher_ofState`: `F = 4 Var G` for pure states
- `IsTangent.sq_re_tr_le`, `norm_sq_tr_commutator_le`: error propagation

## References
- S. L. Braunstein, C. M. Caves, *Statistical distance and the geometry of quantum states*,
  Phys. Rev. Lett. 72, 3439 (1994)
- V. Giovannetti, S. Lloyd, L. Maccone, *Quantum Metrology*, Phys. Rev. Lett. 96, 010401 (2006)
-/

@[expose] public section

open Finset InnerProductSpace NormedSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics MixedStates MixedStates.DensityOperator Channels Information Entropy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- The variance `⟨(A - ⟨A⟩)²⟩` of the observable `A` in the state `ρ`. -/
noncomputable def stateVariance (ρ : DensityOperator H) (A : Op H) : ℝ :=
  ρ.expectation ((A - (ρ.expectation A : ℂ) • 1) * (A - (ρ.expectation A : ℂ) • 1))

/-- The derivative `-i [G, ρ]` of a state under the rotation with the generator `G`. -/
noncomputable def rotationDeriv (ρ : DensityOperator H) (G : Op H) : Op H :=
  (-Complex.I) • (G * ρ.op - ρ.op * G)

/-- The unitary `e^{-iθG}`. -/
noncomputable def rotation (G : Observable H) (θ : ℝ) : unitary (Op H) :=
  selfAdjoint.expUnitary (θ • -G)

/-- The state `e^{-iθG} ρ e^{iθG}`. -/
noncomputable def rotatedState (ρ : DensityOperator H) (G : Observable H) (θ : ℝ) :
    DensityOperator H :=
  ρ.conjUnitary (rotation G θ)

/-! ### The rotated states -/

theorem conjUnitary_op (ρ : DensityOperator H) (U : unitary (Op H)) :
    (ρ.conjUnitary U).op = (U : Op H) * ρ.op * star (U : Op H) := rfl

omit [FiniteDimensional ℂ H] in
theorem coe_rotation (G : Observable H) (θ : ℝ) :
    (rotation G θ : Op H) = exp (θ • ((-Complex.I) • (G : Op H))) := by
  change exp (Complex.I • (θ • -(G : Op H))) = _
  rw [smul_comm, smul_neg, neg_smul]

omit [FiniteDimensional ℂ H] in
theorem star_coe_rotation (G : Observable H) (θ : ℝ) :
    star (rotation G θ : Op H) = exp (θ • -((-Complex.I) • (G : Op H))) := by
  rw [coe_rotation, star_exp, star_smul, star_smul, G.2.star_eq, star_trivial]
  congr 2
  simp

theorem rotatedState_zero (ρ : DensityOperator H) (G : Observable H) :
    rotatedState ρ G 0 = ρ := by
  refine DensityOperator.ext ?_
  rw [rotatedState, conjUnitary_op, star_coe_rotation, coe_rotation, zero_smul, zero_smul,
    exp_zero, one_mul, mul_one]

/-- **The von Neumann equation of the rotation**: `dρ/dθ = -i [G, ρ(θ)]`. -/
theorem hasDerivAt_rotatedState (ρ : DensityOperator H) (G : Observable H) (θ : ℝ) :
    HasDerivAt (fun t => (rotatedState ρ G t).op)
      (rotationDeriv (rotatedState ρ G θ) (G : Op H)) θ := by
  set A : Op H := (-Complex.I) • (G : Op H) with hA
  have h : (fun t => (rotatedState ρ G t).op) = fun t => exp (t • A) * ρ.op * exp (t • -A) :=
    funext fun t => by
      rw [rotatedState, conjUnitary_op, star_coe_rotation, coe_rotation]
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A θ
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) θ
  rw [h]
  refine ((h1.mul_const ρ.op).mul h2).congr_deriv ?_
  have h3 := congrFun h θ
  rw [rotationDeriv, h3, hA]
  simp only [smul_sub, mul_smul_comm, neg_smul, mul_neg, mul_assoc]
  simp only [neg_mul, smul_mul_assoc]
  abel

theorem isTangent_rotationDeriv (ρ : DensityOperator H) (G : Observable H) :
    IsTangent ρ (rotationDeriv ρ (G : Op H)) := by
  have h := isTangent_of_hasDerivAt (hasDerivAt_rotatedState ρ G 0)
  rwa [rotatedState_zero] at h

omit [CompleteSpace H] in
/-- **The quantum Fisher information of a rotation**:
`F = 2 ∑ (λᵢ - λⱼ)²/(λᵢ + λⱼ) |Gᵢⱼ|²`. -/
theorem quantumFisher_rotationDeriv (ρ : DensityOperator H) (G : Op H) :
    quantumFisher ρ (rotationDeriv ρ G)
      = ∑ i, ∑ j, 2 * ((ρ.eigenvalues i - ρ.eigenvalues j) ^ 2
          / (ρ.eigenvalues i + ρ.eigenvalues j))
          * ‖⟪ρ.eigenvectorBasis i, G (ρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : ⟪ρ.eigenvectorBasis i, rotationDeriv ρ G (ρ.eigenvectorBasis j)⟫_ℂ
      = -Complex.I * ((ρ.eigenvalues j - ρ.eigenvalues i : ℝ)
        * ⟪ρ.eigenvectorBasis i, G (ρ.eigenvectorBasis j)⟫_ℂ) := by
    rw [rotationDeriv, _root_.smul_apply, _root_.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, inner_smul_right, inner_sub_right, inner_eigenvectorBasis_op,
      ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right]
    push_cast
    ring
  rw [h, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← neg_sub, neg_sq]
  ring

/-- The quantum Fisher information does not depend on the angle of the rotation. -/
theorem quantumFisher_rotatedState (ρ : DensityOperator H) (G : Observable H) (θ : ℝ) :
    quantumFisher (rotatedState ρ G θ) (rotationDeriv (rotatedState ρ G θ) (G : Op H))
      = quantumFisher ρ (rotationDeriv ρ (G : Op H)) := by
  obtain ⟨L, hL⟩ := (isTangent_rotationDeriv ρ G).exists_isSLD
  set U : Op H := (rotation G θ : Op H) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self (rotation G θ)
  have hUG : Commute (G : Op H) U := by
    rw [hU, coe_rotation]
    exact (((Commute.refl (G : Op H)).smul_right (-Complex.I)).smul_right θ).exp_right
  have hUG' : Commute (G : Op H) (star U) := by
    have := hUG.star_star
    rw [G.2.star_eq] at this
    exact this
  have hconj : ∀ X Y : Op H, (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
    intro X Y
    simp only [mul_assoc]
    rw [← mul_assoc (star U) U, hUU, one_mul]
  have hρ : (rotatedState ρ G θ).op = U * ρ.op * star U := rfl
  have hD : rotationDeriv (rotatedState ρ G θ) (G : Op H)
      = U * rotationDeriv ρ (G : Op H) * star U := by
    have h1 : (G : Op H) * (U * ρ.op * star U) = U * ((G : Op H) * ρ.op) * star U := by
      rw [← mul_assoc, ← mul_assoc, hUG.eq]
      simp only [mul_assoc]
    have h2 : (U * ρ.op * star U) * (G : Op H) = U * (ρ.op * (G : Op H)) * star U := by
      rw [mul_assoc _ (star U), ← hUG'.eq]
      simp only [mul_assoc]
    rw [rotationDeriv, rotationDeriv, hρ, h1, h2, mul_smul_comm, smul_mul_assoc, mul_sub,
      sub_mul]
  have hL' : IsSLD (rotatedState ρ G θ) (rotationDeriv (rotatedState ρ G θ) (G : Op H))
      (U * L * star U) := by
    refine ⟨hL.isSelfAdjoint.conjugate U, ?_⟩
    rw [hD, hρ, hconj, hconj, ← add_mul, ← mul_add, hL.eq, mul_smul_comm, smul_mul_assoc]
  rw [← hL.expectation_mul_self, ← hL'.expectation_mul_self, hconj, DensityOperator.expectation,
    DensityOperator.expectation, hρ, hconj, tr_mul_comm, ← mul_assoc, hUU, one_mul]

/-! ### Upper bound by the variance -/

/-- `⟨A²⟩ = ∑ λᵢ ∑ⱼ |Aⱼᵢ|²`. -/
private theorem expectation_mul_self_eq_sum (ρ : DensityOperator H) {A : Op H}
    (hA : IsSelfAdjoint A) :
    ρ.expectation (A * A) = ∑ i, ∑ j,
      ρ.eigenvalues i * ‖⟪ρ.eigenvectorBasis j, A (ρ.eigenvectorBasis i)⟫_ℂ‖ ^ 2 := by
  rw [DensityOperator.expectation, tr_op_mul_eq_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ⟪A (ρ.eigenvectorBasis i), A (ρ.eigenvectorBasis i)⟫_ℂ
      = ⟪ρ.eigenvectorBasis i, A (A (ρ.eigenvectorBasis i))⟫_ℂ :=
    hA.isSymmetric _ _
  rw [Complex.re_ofReal_mul, mul_apply_eq_comp, ← h, ← mul_sum,
    ρ.eigenvectorBasis.sum_sq_norm_inner_right]
  exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- `F ≤ 4 ⟨(G - c)²⟩` for every number `c`. -/
theorem quantumFisher_rotationDeriv_le_expectation (ρ : DensityOperator H) (G : Observable H)
    (c : ℝ) :
    quantumFisher ρ (rotationDeriv ρ (G : Op H))
      ≤ 4 * ρ.expectation (((G : Op H) - (c : ℂ) • 1) * ((G : Op H) - (c : ℂ) • 1)) := by
  set A : Op H := (G : Op H) - (c : ℂ) • 1 with hA
  have hAsa : IsSelfAdjoint A :=
    G.2.sub (IsSelfAdjoint.smul (Complex.conj_ofReal c) (.one _))
  have hshift : rotationDeriv ρ (G : Op H) = rotationDeriv ρ A := by
    simp only [rotationDeriv, hA, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, sub_sub_sub_cancel_right]
  set a := fun i j => ‖⟪ρ.eigenvectorBasis i, A (ρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2 with ha
  have hasymm : ∀ i j, a i j = a j i := fun i j => by
    have h : ⟪A (ρ.eigenvectorBasis i), ρ.eigenvectorBasis j⟫_ℂ
        = ⟪ρ.eigenvectorBasis i, A (ρ.eigenvectorBasis j)⟫_ℂ := hAsa.isSymmetric _ _
    simp only [ha]
    rw [← h, norm_inner_symm]
  have h1 : ρ.expectation (A * A) = ∑ i, ∑ j, ρ.eigenvalues i * a j i :=
    expectation_mul_self_eq_sum ρ hAsa
  have h2 : ρ.expectation (A * A) = ∑ i, ∑ j, ρ.eigenvalues j * a i j := by
    rw [h1, sum_comm]
  have h3 : 4 * ρ.expectation (A * A)
      = ∑ i, ∑ j, 2 * (ρ.eigenvalues i + ρ.eigenvalues j) * a i j := by
    have h4 : 4 * ρ.expectation (A * A)
        = 2 * ρ.expectation (A * A) + 2 * ρ.expectation (A * A) := by ring
    rw [h4]
    nth_rewrite 1 [h1]
    rw [h2]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hasymm j i]
    ring
  rw [hshift, quantumFisher_rotationDeriv, h3]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (sq_nonneg _)
  have hi := ρ.eigenvalues_nonneg i
  have hj := ρ.eigenvalues_nonneg j
  exact div_le_of_le_mul₀ (add_nonneg hi hj) (add_nonneg hi hj)
    (by nlinarith [mul_nonneg hi hj])

/-- **`F ≤ 4 Var G`**. -/
theorem quantumFisher_rotationDeriv_le_variance (ρ : DensityOperator H) (G : Observable H) :
    quantumFisher ρ (rotationDeriv ρ (G : Op H)) ≤ 4 * stateVariance ρ (G : Op H) :=
  quantumFisher_rotationDeriv_le_expectation ρ G _

/-- `F ≤ 4 r²` if the generator differs from a number by at most `r` in norm; for the largest
and smallest values of `G` this is `F ≤ (g_max - g_min)²`. -/
theorem quantumFisher_rotationDeriv_le_norm (ρ : DensityOperator H) (G : Observable H) {c r : ℝ}
    (h : ∀ v, ‖(G : Op H) v - (c : ℂ) • v‖ ≤ r * ‖v‖) :
    quantumFisher ρ (rotationDeriv ρ (G : Op H)) ≤ 4 * r ^ 2 := by
  refine (quantumFisher_rotationDeriv_le_expectation ρ G c).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_four)
  have hsa : IsSelfAdjoint ((G : Op H) - (c : ℂ) • 1) :=
    G.2.sub (IsSelfAdjoint.smul (Complex.conj_ofReal c) (.one _))
  rw [expectation_mul_self_eq_sum ρ hsa]
  calc ∑ i, ∑ j, ρ.eigenvalues i * ‖⟪ρ.eigenvectorBasis j,
        ((G : Op H) - (c : ℂ) • 1) (ρ.eigenvectorBasis i)⟫_ℂ‖ ^ 2
      ≤ ∑ i, ρ.eigenvalues i * r ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum, ρ.eigenvectorBasis.sum_sq_norm_inner_right]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          (ρ.eigenvalues_nonneg i)
        have h1 := h (ρ.eigenvectorBasis i)
        rwa [ρ.eigenvectorBasis.norm_eq_one, mul_one] at h1
    _ = r ^ 2 := by rw [← sum_mul, ρ.sum_eigenvalues, one_mul]

/-- **`F ≤ (g_max - g_min)²`**: if all eigenvalues of the generator lie in `[a, b]`. -/
theorem quantumFisher_rotationDeriv_le_width (ρ : DensityOperator H) (G : Observable H) {a b : ℝ}
    (h : ∀ i, a ≤ (G.2.isSymmetric).eigenvalues rfl i ∧ (G.2.isSymmetric).eigenvalues rfl i ≤ b) :
    quantumFisher ρ (rotationDeriv ρ (G : Op H)) ≤ (b - a) ^ 2 := by
  have hsymm : ((G : Op H) : H →ₗ[ℂ] H).IsSymmetric := G.2.isSymmetric
  set f := hsymm.eigenvectorBasis rfl with hf
  set g := hsymm.eigenvalues rfl with hg
  have hGf : ∀ i, (G : Op H) (f i) = (g i : ℂ) • f i := fun i =>
    hsymm.apply_eigenvectorBasis rfl i
  have key : ∀ v, ‖(G : Op H) v - (((a + b) / 2 : ℝ) : ℂ) • v‖ ≤ (b - a) / 2 * ‖v‖ := by
    intro v
    have hab : 0 ≤ (b - a) / 2 := by
      rcases isEmpty_or_nonempty (Fin (Module.finrank ℂ H)) with h0 | ⟨⟨i⟩⟩
      · have : Subsingleton H := Module.finrank_zero_iff.mp
          (Nat.eq_zero_of_not_pos fun hp => h0.false ⟨0, hp⟩)
        exact absurd (Subsingleton.elim ρ.op 0) fun h1 => by
          have h2 := ρ.tr_op
          rw [h1] at h2
          simp [tr] at h2
      · linarith [(h i).1, (h i).2]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hab (norm_nonneg _)) ?_
    rw [mul_pow, ← f.sum_sq_norm_inner_right v, mul_sum, ← f.sum_sq_norm_inner_right]
    refine sum_le_sum fun i _ => ?_
    have h1 : ⟪f i, (G : Op H) v - (((a + b) / 2 : ℝ) : ℂ) • v⟫_ℂ
        = ((g i - (a + b) / 2 : ℝ) : ℂ) * ⟪f i, v⟫_ℂ := by
      have h2 : ⟪(G : Op H) (f i), v⟫_ℂ = ⟪f i, (G : Op H) v⟫_ℂ := hsymm (f i) v
      rw [inner_sub_right, inner_smul_right, ← h2, hGf, inner_smul_left, Complex.conj_ofReal]
      push_cast
      ring
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
    rw [abs_le]
    constructor <;> linarith [(h i).1, (h i).2]
  refine (quantumFisher_rotationDeriv_le_norm ρ G key).trans_eq ?_
  ring

/-- The variance of the density operator of a pure state is the variance of the state. -/
theorem stateVariance_ofState (ψ : State H) (A : Observable H) :
    stateVariance (ofState ψ) (A : Op H) = variance (A : Op H) ψ.vec := by
  set m := Foundations.expectation (A : Op H) ψ.vec with hm
  have hsa : IsSelfAdjoint ((A : Op H) - (m : ℂ) • 1) :=
    A.2.sub (IsSelfAdjoint.smul (Complex.conj_ofReal m) (.one _))
  have h : ⟪((A : Op H) - (m : ℂ) • 1) ψ.vec, ((A : Op H) - (m : ℂ) • 1) ψ.vec⟫_ℂ
      = ⟪ψ.vec, ((A : Op H) - (m : ℂ) • 1) (((A : Op H) - (m : ℂ) • 1) ψ.vec)⟫_ℂ :=
    hsa.isSymmetric _ _
  rw [stateVariance, expectation_ofState, expectation_ofState, ← hm, Foundations.expectation,
    mul_apply_eq_comp, ← h, variance, ← hm]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- **For pure states `F = 4 Var G`**. -/
theorem quantumFisher_ofState (ψ : State H) (G : Observable H) :
    quantumFisher (ofState ψ) (rotationDeriv (ofState ψ) (G : Op H))
      = 4 * variance (G : Op H) ψ.vec := by
  set ρ := ofState ψ with hρ
  set D := rotationDeriv ρ (G : Op H) with hD
  have hDsa : IsSelfAdjoint D := by
    have h1 := (isTangent_rotationDeriv ρ G).exists_isSLD
    obtain ⟨L, hL⟩ := h1
    have h2 := (hasDerivAt_rotatedState ρ G 0).star
    simp only [fun t => ((rotatedState ρ G t).isPositive.isSelfAdjoint).star_eq,
      rotatedState_zero] at h2
    have h3 := hasDerivAt_rotatedState ρ G 0
    rw [rotatedState_zero] at h3
    exact h2.unique h3
  have hpure : ρ.op * ρ.op = ρ.op := by
    have h1 : ρ.op = rankOne ℂ ψ.vec ψ.vec := rfl
    rw [h1, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, ψ.norm_vec]
    simp
  have hsld : IsSLD ρ D ((2 : ℂ) • D) := by
    refine ⟨IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hDsa, ?_⟩
    have h1 : D * ρ.op + ρ.op * D = D := by
      simp only [hD, rotationDeriv, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub,
        mul_assoc, hpure]
      rw [← mul_assoc ρ.op ρ.op, hpure]
      congr 1
      abel
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h1, inv_smul_smul₀ two_ne_zero]
  have hDψ : D ψ.vec = (-Complex.I)
      • ((G : Op H) ψ.vec - (Foundations.expectation (G : Op H) ψ.vec : ℂ) • ψ.vec) := by
    have h1 : ρ.op = rankOne ℂ ψ.vec ψ.vec := rfl
    rw [hD, rotationDeriv, _root_.smul_apply, _root_.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, h1, rankOne_apply, rankOne_apply, inner_self_eq_norm_sq_to_K,
      ψ.norm_vec, inner_apply_eq_expectation]
    simp
  have h4 : ((2 : ℂ) • D) * ((2 : ℂ) • D) = ((4 : ℝ) : ℂ) • (D * D) := by
    rw [smul_mul_smul_comm]
    norm_num
  have h5 : ⟪D ψ.vec, D ψ.vec⟫_ℂ = ⟪ψ.vec, D (D ψ.vec)⟫_ℂ := hDsa.isSymmetric _ _
  rw [← hsld.expectation_mul_self, h4, expectation_smul, hρ, expectation_ofState,
    Foundations.expectation, mul_apply_eq_comp, ← h5, variance]
  congr 1
  refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans ?_
  rw [hDψ, norm_smul, norm_neg, Complex.norm_I, one_mul]

/-! ### Error propagation -/

/-- **Error propagation**: measuring the observable `A` gives `F ≥ (d⟨A⟩/dθ)²/Var A`. -/
theorem IsTangent.sq_re_tr_le {ρ : DensityOperator H} {D : Op H} (h : IsTangent ρ D)
    (A : Observable H) :
    (tr (D * (A : Op H))).re ^ 2 ≤ stateVariance ρ (A : Op H) * quantumFisher ρ D := by
  have hsymm : ((A : Op H) : H →ₗ[ℂ] H).IsSymmetric := A.2.isSymmetric
  set f := hsymm.eigenvectorBasis rfl with hf
  set a := hsymm.eigenvalues rfl with ha
  have hAf : ∀ i, (A : Op H) (f i) = (a i : ℂ) • f i := fun i =>
    hsymm.apply_eigenvectorBasis rfl i
  set M := (ProjectiveMeasurement.ofBasis f).toEffects with hM
  have hdecomp : ∀ c : ℝ, ∑ i, (((a i - c) ^ 2 : ℝ) : ℂ) • M.effect i
      = ((A : Op H) - (c : ℂ) • 1) * ((A : Op H) - (c : ℂ) • 1) := by
    intro c
    refine ContinuousLinearMap.ext fun v => ?_
    have hf2 : ∀ i, (((A : Op H) - (c : ℂ) • 1) * ((A : Op H) - (c : ℂ) • 1)) (f i)
        = (((a i - c) ^ 2 : ℝ) : ℂ) • f i := fun i => by
      have h1 : ((A : Op H) - (c : ℂ) • 1) (f i) = ((a i - c : ℝ) : ℂ) • f i := by
        rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, hAf, ← sub_smul,
          ← Complex.ofReal_sub]
      rw [mul_apply_eq_comp, h1, map_smul, h1, smul_smul, ← Complex.ofReal_mul, sq]
    conv_rhs => rw [← f.sum_repr' v]
    rw [map_sum, _root_.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hf2, smul_comm]
    rfl
  have hdecomp1 : ∑ i, (a i : ℂ) • M.effect i = (A : Op H) := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_rhs => rw [← f.sum_repr' v]
    rw [map_sum, _root_.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hAf, smul_comm]
    rfl
  have hsum : ∀ (X : Op H) (c : Fin (Module.finrank ℂ H) → ℝ),
      (tr (X * ∑ i, (c i : ℂ) • M.effect i)).re = ∑ i, c i * (tr (X * M.effect i)).re := by
    intro X c
    simp only [mul_sum, mul_smul_comm, tr_sum, tr_smul, Complex.re_sum, Complex.re_ofReal_mul]
  have hmean : outcomeMean (M.prob ρ) a = ρ.expectation (A : Op H) := by
    rw [DensityOperator.expectation, ← hdecomp1, hsum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hvar : outcomeVariance (M.prob ρ) a = stateVariance ρ (A : Op H) := by
    rw [stateVariance, DensityOperator.expectation, ← hdecomp, hsum, outcomeVariance, hmean]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hd : ∑ i, a i * effectDeriv M D i = (tr (D * (A : Op H))).re := by
    rw [← hdecomp1, hsum]
    rfl
  have h1 := (h.isFisherTangent M).sq_sum_le a
  rw [hd, hvar] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (h.fisherInformation_le M) ?_)
  rw [← hvar]
  exact outcomeVariance_nonneg (M.isDistribution_prob ρ).nonneg _

/-- **Error propagation for a rotation**: `|⟨[A, G]⟩|² ≤ Var A · F`. -/
theorem norm_sq_tr_commutator_le (ρ : DensityOperator H) (G A : Observable H) :
    ‖tr (ρ.op * ((A : Op H) * (G : Op H) - (G : Op H) * (A : Op H)))‖ ^ 2
      ≤ stateVariance ρ (A : Op H) * quantumFisher ρ (rotationDeriv ρ (G : Op H)) := by
  have h := (isTangent_rotationDeriv ρ G).sq_re_tr_le A
  have h1 : tr (rotationDeriv ρ (G : Op H) * (A : Op H))
      = -Complex.I * tr (ρ.op * ((A : Op H) * (G : Op H) - (G : Op H) * (A : Op H))) := by
    have h2 : tr ((G : Op H) * ρ.op * (A : Op H)) = tr (ρ.op * ((A : Op H) * (G : Op H))) := by
      rw [mul_assoc, tr_mul_comm, mul_assoc]
    rw [rotationDeriv, smul_mul_assoc, tr_smul, sub_mul]
    congr 1
    rw [mul_sub]
    have h3 : ∀ X Y : Op H, tr (X - Y) = tr X - tr Y := fun X Y => by simp [tr]
    rw [h3, h3, h2, mul_assoc]
  have h4 : conj (tr (rotationDeriv ρ (G : Op H) * (A : Op H)))
      = tr (rotationDeriv ρ (G : Op H) * (A : Op H)) := by
    have h5 := hasDerivAt_rotatedState ρ G 0
    rw [rotatedState_zero] at h5
    have h6 := h5.star
    simp only [fun t => ((rotatedState ρ G t).isPositive.isSelfAdjoint).star_eq] at h6
    rw [← tr_star, star_mul, A.2.star_eq, h6.unique h5, tr_mul_comm]
  have h7 : ‖tr (rotationDeriv ρ (G : Op H) * (A : Op H))‖
      = ‖tr (ρ.op * ((A : Op H) * (G : Op H) - (G : Op H) * (A : Op H)))‖ := by
    rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h8 := Complex.conj_eq_iff_re.mp h4
  rw [← h7, ← h8, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact h

end PhysicsMath.QuantumMechanics.Metrology
