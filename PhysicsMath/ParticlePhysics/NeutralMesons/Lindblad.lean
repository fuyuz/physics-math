module

public import PhysicsMath.ParticlePhysics.NeutralMesons.Basic
public import PhysicsMath.QuantumMechanics.OpenSystems.LindbladForm

/-!
# Where the non-Hermitian matrix comes from

Let the Hilbert space, here of finite dimension, contain the states of the mesons and the states of
the decay products, and let `P` be the projection onto the mesons. The whole system follows a
Lindblad equation with a Hamiltonian that does not mix the two parts and with jump operators `L k`
that lead from the mesons to the products. Then the block `σ = PρP` of the density operator obeys a
closed equation, `iħ σ' = 𝓗 σ - σ 𝓗†` with `𝓗 = M - iΓ/2`, `M = ħK` and `Γ = ħ ∑ (L k)† L k`. Its
solution is `σ(t) = U(t) σ(0) U(t)†` with `U(t) = exp (-i t 𝓗/ħ)`: a pure state of the mesons stays
pure and follows the equation of `Basic.lean`.

`lindbladian K L` is written in units with `ħ = 1`: `K` is the Hamiltonian divided by `ħ`, and the
`L k` have the dimension of a root of a rate.

## Physical assumptions
The Lindblad equation of the whole system (`OpenSystems/Postulates.lean` with `LindbladForm.lean`).
The operators `K` and `L k`, and that they respect the splitting into mesons and products, are
inputs that describe the system.

## Main definitions
- `decayOperator L = ∑ (L k)† L k`

## Main results
- `isPositive_decayOperator`: `Γ ≥ 0` follows
- `hasDerivAt_mesonBlock`: **the block on the mesons obeys `iħ σ' = 𝓗σ - σ𝓗†`**
- `mesonBlock_expMap`: its solution
- `mesonBlock_expMap_rankOne`: a pure state follows `iħ ψ' = 𝓗ψ`

## Not covered
The Lindblad equation and the jump operators are not derived from a coupling of the mesons to a
field of the decay products.

## References
- V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen
  Lichttheorie*, Z. Phys. 63, 54 (1930)
-/

@[expose] public section

open Complex NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.ParticlePhysics.NeutralMesons

open PhysicsMath.QuantumMechanics.Channels PhysicsMath.QuantumMechanics.OpenSystems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {κ : Type*} [Fintype κ] {K P : Op H} {L : κ → Op H}

/-- The operator `∑ (L k)† L k` of the total decay rates. -/
noncomputable def decayOperator (L : κ → Op H) : Op H := ∑ k, star (L k) * L k

omit [FiniteDimensional ℂ H] in
/-- The decay rates are not negative. -/
theorem isPositive_decayOperator (L : κ → Op H) : (decayOperator L).IsPositive :=
  nonneg_iff_isPositive.1 (Finset.sum_nonneg fun k _ => star_mul_self_nonneg (L k))

omit [FiniteDimensional ℂ H] in
/-- The block equation in units with `ħ = 1`. -/
private theorem block_lindbladian (hK : IsSelfAdjoint K) (hP : IsStarProjection P)
    (hKP : Commute P K) (hL : ∀ k, (1 - P) * L k * P = L k) (X : Op H) :
    P * lindbladian K L X * P
      = (-I) • (effectiveHamiltonian K (decayOperator L) * (P * X * P)
        - P * X * P * star (effectiveHamiltonian K (decayOperator L))) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  set W := decayOperator L with hW
  have hWs : star W = W := (isPositive_decayOperator L).isSelfAdjoint.star_eq
  have hPL : ∀ k, P * L k = 0 := fun k => by
    rw [← hL k, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hPP, sub_self, zero_mul, zero_mul]
  have hLP : ∀ k, L k * P = L k := fun k => by
    conv_lhs => rw [← hL k, mul_assoc, hPP, hL k]
  have hLsP : ∀ k, P * star (L k) = star (L k) := fun k => by
    have h := congrArg star (hLP k)
    rwa [star_mul, hPs] at h
  have hPW : P * W = W := by
    simp only [hW, decayOperator, Finset.mul_sum, ← mul_assoc, hLsP]
  have hWP : W * P = W := by
    simp only [hW, decayOperator, Finset.sum_mul, mul_assoc, hLP]
  have hjump : ∀ k, P * (L k * X * star (L k)) * P = 0 := fun k => by
    rw [← mul_assoc, ← mul_assoc, hPL, zero_mul, zero_mul, zero_mul]
  have h1 : P * (K * X - X * K) * P = K * (P * X * P) - P * X * P * K := by
    rw [mul_sub, sub_mul]
    congr 1
    · rw [← mul_assoc, hKP.eq]
      simp only [mul_assoc]
    · simp only [mul_assoc]
      rw [← hKP.eq]
  have h2 : P * (W * X + X * W) * P = W * (P * X * P) + P * X * P * W := by
    have a : P * (W * X) * P = W * (P * X * P) := by
      have e : W * (P * X * P) = P * (W * X) * P := by
        rw [← mul_assoc, ← mul_assoc, hWP, ← mul_assoc, hPW]
      exact e.symm
    have b : P * (X * W) * P = P * X * P * W := by
      rw [mul_assoc (P * X) P W, hPW, mul_assoc, mul_assoc X W P, hWP, ← mul_assoc]
    rw [mul_add, add_mul, a, b]
  have hsum : lindbladian K L X = -I • (K * X - X * K)
      + (∑ k, L k * X * star (L k) - (1 / 2 : ℂ) • (W * X + X * W)) := by
    rw [lindbladian_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hW, decayOperator]
  have hstar : star (effectiveHamiltonian K W) = K + (I / 2) • W := by
    have h2I : star (I / 2) = -(I / 2) := by
      rw [star_def, map_div₀, conj_I, map_ofNat, neg_div]
    rw [effectiveHamiltonian, star_sub, star_smul, hK.star_eq, hWs, h2I, neg_smul,
      sub_neg_eq_add]
  rw [hsum, hstar, effectiveHamiltonian]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul, hjump, Finset.sum_const_zero, zero_sub] at h1 h2 ⊢
  rw [h1, h2]
  match_scalars <;> ring_nf <;> rw [I_sq] <;> ring

/-- **The density operator of the mesons** obeys `iħ σ' = 𝓗σ - σ𝓗†` with `𝓗 = M - iΓ/2`,
`M = ħK` and `Γ = ħ ∑ (L k)† L k`: an equation with a Hamiltonian that is not self-adjoint. -/
theorem hasDerivAt_mesonBlock (hK : IsSelfAdjoint K) (hP : IsStarProjection P)
    (hKP : Commute P K) (hL : ∀ k, (1 - P) * L k * P = L k) {ħ : ℝ} (hħ : ħ ≠ 0) (X : Op H)
    (t : ℝ) :
    let heff := effectiveHamiltonian ((ħ : ℂ) • K) ((ħ : ℂ) • decayOperator L)
    let σ := fun s => P * expMap (lindbladian K L) s X * P
    HasDerivAt σ ((-(I / ħ)) • (heff * σ t - σ t * star heff)) t := by
  intro heff σ
  have h := ((hasDerivAt_expMap (lindbladian K L) X t).const_mul P).mul_const P
  refine h.congr_deriv ?_
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have e : heff = (ħ : ℂ) • effectiveHamiltonian K (decayOperator L) := by
    simp only [heff, effectiveHamiltonian, smul_sub, smul_comm (ħ : ℂ)]
  rw [block_lindbladian hK hP hKP hL, e, star_smul, star_def, conj_ofReal, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, smul_smul, neg_mul, div_mul_cancel₀ I hħ']

/-- **The solution**: `PρP (t) = U(t) (PρP (0)) U(t)†` with `U(t) = exp (-i t 𝓗/ħ)`. -/
theorem mesonBlock_expMap (hK : IsSelfAdjoint K) (hP : IsStarProjection P)
    (hKP : Commute P K) (hL : ∀ k, (1 - P) * L k * P = L k) {ħ : ℝ} (hħ : ħ ≠ 0) (X : Op H)
    (t : ℝ) :
    let heff := effectiveHamiltonian ((ħ : ℂ) • K) ((ħ : ℂ) • decayOperator L)
    let U := exp ((t : ℂ) • (-(I / ħ)) • heff)
    P * expMap (lindbladian K L) t X * P = U * (P * X * P) * star U := by
  intro heff U
  set A : Op H := (-(I / ħ)) • heff with hA
  set V : ℝ → Op H := fun s => exp ((s : ℂ) • A) with hV
  have hVd : ∀ s : ℝ, HasDerivAt V (A * V s) s := fun s => by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (s : ℂ)
    refine ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
      ofRealCLM.hasDerivAt).congr_deriv ?_
    simp [hV]
  set F : Op H →L[ℝ] Op H := ContinuousLinearMap.mul ℝ (Op H) A
    + (ContinuousLinearMap.mul ℝ (Op H)).flip (star A) with hF
  have hFapp : ∀ Y, F Y = A * Y + Y * star A := fun Y => rfl
  have h1 : ∀ s, HasDerivAt (fun s => P * expMap (lindbladian K L) s X * P)
      (F (P * expMap (lindbladian K L) s X * P)) s := fun s => by
    refine (hasDerivAt_mesonBlock hK hP hKP hL hħ X s).congr_deriv ?_
    have hc : star (-(I / ħ)) = - -(I / ħ) := by
      rw [star_def, map_neg, map_div₀, conj_I, conj_ofReal, neg_div]
    rw [hFapp, hA, star_smul, hc, smul_mul_assoc, mul_smul_comm, neg_smul (-(I / (ħ : ℂ))),
      ← sub_eq_add_neg, ← smul_sub]
  have h2 : ∀ s, HasDerivAt (fun s => V s * (P * X * P) * star (V s))
      (F (V s * (P * X * P) * star (V s))) s := fun s => by
    refine (((hVd s).mul_const (P * X * P)).mul (hVd s).star).congr_deriv ?_
    rw [hFapp, star_mul]
    simp only [mul_assoc]
  have h0 : P * expMap (lindbladian K L) 0 X * P = V 0 * (P * X * P) * star (V 0) := by
    simp only [expMap_zero, hV, ofReal_zero, zero_smul ℂ A, NormedSpace.exp_zero, star_one,
      one_mul, mul_one]
  have h := ODE_solution_unique_univ (v := fun _ Y => F Y) (s := fun _ => Set.univ) (t₀ := 0)
    (K := ‖F‖₊) (fun _ => F.lipschitzWith.lipschitzOnWith) (fun s => ⟨h1 s, trivial⟩)
    (fun s => ⟨h2 s, trivial⟩) h0
  exact congrFun h t

/-- **A pure state of the mesons stays pure and follows `iħ ψ' = 𝓗ψ`**: if `ρ` starts with the
block `|ψ₀⟩⟨ψ₀|`, then its block at the time `t` is `|ψ(t)⟩⟨ψ(t)|`. The missing trace
`‖ψ₀‖² - ‖ψ(t)‖²` is the probability that the meson has decayed. -/
theorem mesonBlock_expMap_rankOne (hK : IsSelfAdjoint K) (hP : IsStarProjection P)
    (hKP : Commute P K) (hL : ∀ k, (1 - P) * L k * P = L k) {ħ : ℝ} (hħ : ħ ≠ 0) {X : Op H}
    {ψ₀ : H} (hX : P * X * P = InnerProductSpace.rankOne ℂ ψ₀ ψ₀) (t : ℝ) :
    let ψ := decayEvolution ħ ((ħ : ℂ) • K) ((ħ : ℂ) • decayOperator L) ψ₀
    P * expMap (lindbladian K L) t X * P = InnerProductSpace.rankOne ℂ (ψ t) (ψ t) := by
  intro ψ
  rw [mesonBlock_expMap hK hP hKP hL hħ, hX, mul_def, mul_def, InnerProductSpace.comp_rankOne,
    star_eq_adjoint, InnerProductSpace.rankOne_comp, adjoint_adjoint]
  rfl

end PhysicsMath.ParticlePhysics.NeutralMesons
