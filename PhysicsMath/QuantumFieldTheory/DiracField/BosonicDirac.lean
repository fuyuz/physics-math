module

public import PhysicsMath.QuantumFieldTheory.DiracField.Field
public import PhysicsMath.QuantumFieldTheory.FermionicFock.ScalarField
public import PhysicsMath.QuantumFieldTheory.FockSpace.Field

/-!
# The Dirac field quantized with commutators is not local

The same particles and antiparticles as for the Dirac field are now described by bosonic
operators `b` on the Fock space `Γ_s(L₊ ⊕ L₋)`: `Ψ(f) = b(P f, 0) + b(0, κ (1 - P) f)†`. Then

`[Ψ(f), Ψ(g)†] = ⟪f, P g⟫ - ⟪f, (1 - P) g⟫ = ⟪f, (h/ω) g⟫`,

with `h/ω` in place of the identity of the fermionic case. The operator `1/ω` is not local: for
`f = g₁ u`, `g = g₂ u` with `β u = u` and nonnegative test functions `g₁, g₂ ≠ 0` the commutator is
`M ∫ conj ĝ₁ ĝ₂ / ω dξ > 0`, also when the supports are disjoint and hence spacelike separated.

The operators are unbounded. As in `FockSpace/Field.lean` they are defined on the exponential
vectors and the commutator is stated as the matrix element
`⟪Ψ(f)† e(k₁), Ψ(g)† e(k₂)⟫ - ⟪Ψ(g) e(k₁), Ψ(f) e(k₂)⟫`.

## Physical assumptions
- The single-particle space and the splitting into particles and antiparticles of the free Dirac
  field.
- The bosonic quantization defined here. It is the hypothesis that is to be refuted.

## Main definitions
- `chargedExp κ N f`, `chargedStarExp κ N f`: `Ψ(f) e(k)` and `Ψ(f)† e(k)`
- `bosonicDiracExp`, `bosonicDiracStarExp`: these for the Dirac field at the time `t`
- `spinorTest u g`: the test function `g u`

## Main results
- `inner_expVec_chargedExp`: `Ψ(f)†` is the adjoint of `Ψ(f)`
- `commutator_charged`: `[Ψ(f), Ψ(g)†] = ⟪f, P g⟫ - ⟪f, (1 - P) g⟫`
- `commutator_bosonicDirac_eq`: its value for `f = g₁ u`, `g = g₂ u`
- `commutator_bosonicDirac_ne_zero`: **the bosonic field is not local**
- `exists_beta_eq_self`: there is a unit spinor with `β u = u`

## Not covered
Other fields than the one above; interactions; the general spin–statistics theorem.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
- W. Pauli, *The connection between spin and statistics*, Phys. Rev. **58**, 716 (1940)
-/

@[expose] public noncomputable section

open MeasureTheory Matrix FourierTransform
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FermionicFock PhysicsMath.QuantumFieldTheory.FreeField
open PhysicsMath.QuantumFieldTheory.FockSpace
open scoped InnerProductSpace ComplexConjugate Real Distributions SchwartzMap

namespace PhysicsMath.QuantumFieldTheory.DiracField

/-! ### A charged field quantized with commutators -/

section Charged

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (κ : L ≃ₗᵢ⋆[ℂ] L) (N : Submodule ℂ L) [N.HasOrthogonalProjection]

/-- `Ψ(f) e(k) = b(P f, 0) e(k) + b(0, κ (1 - P) f)† e(k)`. -/
def chargedExp (f : L) (k : ParticleSpace κ N) : Fock (ParticleSpace κ N) :=
  annihilationExp (particlePart κ N f) k + creationExp (antiPart κ N f) k

/-- `Ψ(f)† e(k) = b(P f, 0)† e(k) + b(0, κ (1 - P) f) e(k)`. -/
def chargedStarExp (f : L) (k : ParticleSpace κ N) : Fock (ParticleSpace κ N) :=
  creationExp (particlePart κ N f) k + annihilationExp (antiPart κ N f) k

omit [CompleteSpace L] in
/-- `Ψ(f)†` is the adjoint of `Ψ(f)` on the exponential vectors. -/
theorem inner_expVec_chargedExp (f : L) (k₁ k₂ : ParticleSpace κ N) :
    ⟪expVec k₁, chargedExp κ N f k₂⟫_ℂ = ⟪chargedStarExp κ N f k₁, expVec k₂⟫_ℂ := by
  have h : ⟪creationExp (particlePart κ N f) k₁, expVec k₂⟫_ℂ
      = ⟪particlePart κ N f, k₂⟫_ℂ * Complex.exp ⟪k₁, k₂⟫_ℂ := by
    rw [← inner_conj_symm, inner_expVec_creationExp, map_mul, ← Complex.exp_conj,
      inner_conj_symm, inner_conj_symm]
  simp only [chargedExp, chargedStarExp, annihilationExp, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_expVec, inner_expVec_creationExp, h,
    inner_conj_symm]

omit [CompleteSpace L] in
/-- **The commutator** `[Ψ(f), Ψ(g)†] = ⟪f, P g⟫ - ⟪f, (1 - P) g⟫`. -/
theorem commutator_charged (f g : L) (k₁ k₂ : ParticleSpace κ N) :
    ⟪chargedStarExp κ N f k₁, chargedStarExp κ N g k₂⟫_ℂ
        - ⟪chargedExp κ N g k₁, chargedExp κ N f k₂⟫_ℂ
      = (⟪f, N.starProjection g⟫_ℂ - ⟪f, Nᗮ.starProjection g⟫_ℂ)
        * ⟪expVec k₁, expVec k₂⟫_ℂ := by
  have hc : ∀ x h k : ParticleSpace κ N,
      ⟪creationExp x h, expVec k⟫_ℂ = ⟪x, k⟫_ℂ * Complex.exp ⟪h, k⟫_ℂ := by
    intro x h k
    rw [← inner_conj_symm, inner_expVec_creationExp, map_mul, ← Complex.exp_conj,
      inner_conj_symm, inner_conj_symm]
  rw [← inner_particlePart κ N, ← inner_antiPart κ N g f]
  simp only [chargedExp, chargedStarExp, annihilationExp, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_expVec, inner_expVec_creationExp, hc,
    inner_creationExp_creationExp, inner_conj_symm]
  ring

end Charged

/-! ### The Dirac field -/

variable {m : Type} [Fintype m] [DecidableEq m]
  {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-- The Dirac field **quantized with commutators**, `Ψ(t, f) e(k)`. -/
def bosonicDiracExp (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m) (α : Fin 3 → Matrix m m ℂ)
    (β : Matrix m m ℂ) (M t : ℝ) (f : SpinorTest m)
    (k : ParticleSpace κ (positiveSubspace α β M)) :
    Fock (ParticleSpace κ (positiveSubspace α β M)) :=
  chargedExp κ (positiveSubspace α β M) (mulFamily (evolution α β M t) (testState f)) k

/-- The adjoint of the Dirac field quantized with commutators, `Ψ(t, f)† e(k)`. -/
def bosonicDiracStarExp (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m) (α : Fin 3 → Matrix m m ℂ)
    (β : Matrix m m ℂ) (M t : ℝ) (f : SpinorTest m)
    (k : ParticleSpace κ (positiveSubspace α β M)) :
    Fock (ParticleSpace κ (positiveSubspace α β M)) :=
  chargedStarExp κ (positiveSubspace α β M) (mulFamily (evolution α β M t) (testState f)) k

/-- At equal times `⟪W f̂, P W ĝ⟫ - ⟪W f̂, (1 - P) W ĝ⟫ = ∫ f̂† (h/ω) ĝ dξ`. -/
theorem inner_sub_projections_eq (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ)
    (f g : SpinorTest m) :
    ⟪mulFamily (evolution α β M t) (testState f), (positiveSubspace α β M).starProjection
          (mulFamily (evolution α β M t) (testState g))⟫_ℂ
        - ⟪mulFamily (evolution α β M t) (testState f), (positiveSubspace α β M)ᗮ.starProjection
          (mulFamily (evolution α β M t) (testState g))⟫_ℂ
      = ∫ ξ, ⟪𝓕 (spinorSchwartz f) ξ, energySign α β M ξ (𝓕 (spinorSchwartz g) ξ)⟫_ℂ := by
  have hP := isBddContinuous_energyProj h hM
  have hE := isBddContinuous_evolution (α := α) (β := β) h hM t
  set x := mulFamily (ν := volume) (evolution α β M t) (testState f) with hx
  have hcomm : mulFamily (energyProj α β M) (mulFamily (evolution α β M t) (testState g))
      = mulFamily (evolution α β M t) (mulFamily (energyProj α β M) (testState g)) := by
    rw [← mul_apply_eq_comp, ← mulFamily_mul hP hE, ← mul_apply_eq_comp, ← mulFamily_mul hE hP]
    congr 2
    funext ξ
    rw [energyProj_mul_evolution h hM, evolution_mul_energyProj h hM]
  rw [Submodule.starProjection_orthogonal_val, starProjection_positiveSubspace h hM, inner_sub_right,
    hcomm, hx, ← evolutionEquiv_apply h hM, ← evolutionEquiv_apply h hM,
    ← evolutionEquiv_apply h hM, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  set p := mulFamily (ν := volume) (energyProj α β M) (testState g) with hp
  have e : ⟪testState f, p⟫_ℂ - (⟪testState f, testState g⟫_ℂ - ⟪testState f, p⟫_ℂ)
      = ⟪testState f, (p + p) - testState g⟫_ℂ := by
    rw [inner_sub_right, inner_add_right]
    ring
  rw [e, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testState_ae f, testState_ae g, mulFamily_ae hP (testState g),
    Lp.coeFn_sub (p + p) (testState g), Lp.coeFn_add p p] with ξ h1 h2 h3 h4 h5
  rw [h4, Pi.sub_apply, h5, Pi.add_apply, hp, h3, h1, h2, energyProj, _root_.smul_apply,
    _root_.add_apply, one_apply_eq_self, ← add_smul]
  rw [show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul, add_sub_cancel_left]

/-- The test function `g u` with the constant spinor `u`. -/
def spinorTest (u : Spinor m) (g : TestFunction 3) : SpinorTest m :=
  ⟨fun x => (g x : ℂ) • u,
    (Complex.ofRealCLM.contDiff.comp g.contDiff).smul contDiff_const,
    (g.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).smul_right,
    Set.subset_univ _⟩

omit [DecidableEq m] in
@[simp]
theorem spinorTest_apply (u : Spinor m) (g : TestFunction 3) (x : Space 3) :
    spinorTest u g x = (g x : ℂ) • u := rfl

omit [DecidableEq m] in
/-- `(g u)^ = ĝ u`. -/
theorem fourier_spinorTest (u : Spinor m) (g : TestFunction 3) (ξ : Space 3) :
    𝓕 (spinorSchwartz (spinorTest u g)) ξ = testFourier g ξ • u := by
  rw [testFourier, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq, ← integral_smul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [spinorSchwartz_apply, spinorTest_apply, toSchwartz_apply, Circle.smul_def,
    smul_eq_mul, smul_smul]

/-- For `β u = u` the expectation value `u† h u` is `M u† u`, because `u† αᵢ u = 0`. -/
theorem inner_hamil_of_beta_eq (h : IsHermitianDirac α β) {u : Spinor m}
    (hu : toEuclideanCLM (𝕜 := ℂ) β u = u) (ξ : Space 3) :
    ⟪u, hamil α β M ξ u⟫_ℂ = (M : ℂ) * ⟪u, u⟫_ℂ := by
  set B := toEuclideanCLM (𝕜 := ℂ) β with hB
  have hs : star B = B := by
    rw [hB, ← map_star, star_eq_conjTranspose, h.beta_hermitian.eq]
  have h0 : ∀ i, ⟪u, toEuclideanCLM (𝕜 := ℂ) (α i) u⟫_ℂ = 0 := by
    intro i
    set A := toEuclideanCLM (𝕜 := ℂ) (α i) with hA
    have hAB : A * B + B * A = 0 := by
      rw [hA, hB, ← map_mul, ← map_mul, ← map_add, h.alpha_beta_anticomm, map_zero]
    have h1 : B (A u) = -A u := by
      have h2 := congrArg (fun T => T u) hAB
      simp only [_root_.add_apply, mul_apply_eq_comp, hu, _root_.zero_apply] at h2
      exact eq_neg_of_add_eq_zero_right h2
    have h3 : ⟪u, A u⟫_ℂ = -⟪u, A u⟫_ℂ := by
      conv_lhs => rw [← hu]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hs,
        hu, h1, inner_neg_right]
    exact self_eq_neg.1 h3
  have h5 : hamil α β M ξ = (∑ i, ((2 * π * ξ i : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (α i))
      + (M : ℂ) • B := by
    simp only [hB, hamil, diracMatrix, map_add, map_sum, map_smul]
  rw [h5, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, hu, inner_add_right, inner_sum,
    inner_smul_right, Finset.sum_eq_zero fun i _ => by
      rw [_root_.smul_apply, inner_smul_right, h0, mul_zero], zero_add]

/-- **The commutator of the bosonic field** for `f = g₁ u`, `g = g₂ u`:
`M ∫ conj ĝ₁ ĝ₂ / ω dξ` times `⟪e(k₁), e(k₂)⟫`. -/
theorem commutator_bosonicDirac_eq (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) {u : Spinor m}
    (hu : toEuclideanCLM (𝕜 := ℂ) β u = u) (hu1 : ‖u‖ = 1) (g₁ g₂ : TestFunction 3)
    (k₁ k₂ : ParticleSpace κ (positiveSubspace α β M)) :
    ⟪bosonicDiracStarExp κ α β M t (spinorTest u g₁) k₁,
          bosonicDiracStarExp κ α β M t (spinorTest u g₂) k₂⟫_ℂ
        - ⟪bosonicDiracExp κ α β M t (spinorTest u g₂) k₁,
          bosonicDiracExp κ α β M t (spinorTest u g₁) k₂⟫_ℂ
      = (M : ℂ) * (∫ ξ, FreeField.pairing g₁ g₂ ξ / (freq M ξ : ℂ))
        * ⟪expVec k₁, expVec k₂⟫_ℂ := by
  unfold bosonicDiracStarExp bosonicDiracExp
  rw [commutator_charged, inner_sub_projections_eq h hM, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1]
    norm_num
  beta_reduce
  rw [fourier_spinorTest, fourier_spinorTest, energySign, _root_.smul_apply, map_smul,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_hamil_of_beta_eq h hu, huu,
    FreeField.pairing]
  ring

/-- **The Dirac field quantized with commutators is not local**: the commutator of `Ψ(t, g₁ u)`
and `Ψ(t, g₂ u)†` does not vanish for any nonnegative test functions `g₁, g₂ ≠ 0`, also when their
supports are disjoint. -/
theorem commutator_bosonicDirac_ne_zero (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) {u : Spinor m}
    (hu : toEuclideanCLM (𝕜 := ℂ) β u = u) (hu1 : ‖u‖ = 1) {g₁ g₂ : TestFunction 3}
    (h₁ : ∀ x, 0 ≤ g₁ x) (h₂ : ∀ x, 0 ≤ g₂ x) (h₁0 : (g₁ : Space 3 → ℝ) ≠ 0)
    (h₂0 : (g₂ : Space 3 → ℝ) ≠ 0) (k₁ k₂ : ParticleSpace κ (positiveSubspace α β M)) :
    ⟪bosonicDiracStarExp κ α β M t (spinorTest u g₁) k₁,
          bosonicDiracStarExp κ α β M t (spinorTest u g₂) k₂⟫_ℂ
        - ⟪bosonicDiracExp κ α β M t (spinorTest u g₂) k₁,
          bosonicDiracExp κ α β M t (spinorTest u g₁) k₂⟫_ℂ ≠ 0 := by
  rw [commutator_bosonicDirac_eq κ h hM t hu hu1]
  have h1 := integral_pairing_div_freq_pos hM h₁ h₂ h₁0 h₂0
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hM.ne') fun h2 => ?_) ?_
  · rw [h2, Complex.zero_re] at h1
    exact lt_irrefl 0 h1
  · rw [inner_expVec]
    exact Complex.exp_ne_zero _

/-- There is a unit spinor with `β u = u`. -/
theorem exists_beta_eq_self [Nonempty m] (h : IsHermitianDirac α β) :
    ∃ u : Spinor m, toEuclideanCLM (𝕜 := ℂ) β u = u ∧ ‖u‖ = 1 := by
  have h1 : (1 : Matrix m m ℂ) + β ≠ 0 := by
    intro h0
    have hβ : β = -1 := eq_neg_of_add_eq_zero_right h0
    have h2 := h.alpha_beta_anticomm 0
    rw [hβ, mul_neg, mul_one, neg_mul, one_mul] at h2
    have h3 : (2 : ℂ) • α 0 = 0 := by
      rw [two_smul, ← neg_eq_zero, neg_add]
      exact h2
    have h4 := h.alpha_mul_self 0
    rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, mul_zero] at h4
    exact zero_ne_one h4
  set T := toEuclideanCLM (𝕜 := ℂ) (1 + β) with hT
  have hT0 : T ≠ 0 := fun h0 => h1 (by
    have := congrArg (toEuclideanCLM (𝕜 := ℂ)).symm h0
    rwa [hT, StarAlgEquiv.symm_apply_apply, map_zero] at this)
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hT0
  rw [_root_.zero_apply] at hw
  have h5 : toEuclideanCLM (𝕜 := ℂ) β (T w) = T w := by
    rw [hT, ← mul_apply_eq_comp, ← map_mul, mul_add, mul_one, h.beta_mul_self, add_comm]
  refine ⟨(‖T w‖⁻¹ : ℂ) • T w, by rw [map_smul, h5], ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

end PhysicsMath.QuantumFieldTheory.DiracField
