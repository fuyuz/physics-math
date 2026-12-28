module

public import PhysicsMath.Mathematics.OctetMaps
public import PhysicsMath.ParticlePhysics.QuarkModel.Multiplets

/-!
# Mass relations of the ground state baryons

If the mass of a decuplet baryon is the sum of the masses of its quarks and `m_u = m_d`, the
decuplet is equally spaced: `Σ* - Δ = Ξ* - Σ* = Ω - Ξ*`. For the octet, if the mass operator is an
`SU(3)` invariant part plus a part that transforms like the hypercharge component of an octet, then
`2 (m_N + m_Ξ) = 3 m_Λ + m_Σ` (Gell-Mann–Okubo).

## Physical assumptions
Both relations assume a form of the mass operator, stated as definitions or hypotheses. Neither
form is derived from the strong interaction. Additive quark masses give the equal spacing only for
the decuplet; no statement about the masses of the octet follows from them here.

## Main definitions
- `quarkMassOp m`: the additive mass operator on three quarks
- `hyperchargeState`: the hypercharge matrix as an element of the octet

## Main results
- `quarkMassOp_of_mem_flavourWeight`, `decuplet_equal_spacing`
- `gellMann_okubo`: the octet mass formula and the degeneracy of the isospin multiplets

## References
- M. Gell-Mann, *Symmetries of baryons and mesons*, Phys. Rev. 125, 1067 (1962)
- S. Okubo, *Note on unitary symmetry in strong interactions*, Prog. Theor. Phys. 27, 949 (1962)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix PhysicsMath.Mathematics

/-! ### Additive quark masses and the decuplet -/

/-- The mass operator `∑_i m(f_i)` of three quarks. -/
def quarkMassOp (m : Fin 3 → ℂ) (T : (Fin 3 → Fin 3) → ℂ) : (Fin 3 → Fin 3) → ℂ :=
  fun a => (∑ i, m (a i)) * T a

/-- A state with a definite flavour content is an eigenstate of the additive mass operator. -/
theorem quarkMassOp_of_mem_flavourWeight (m : Fin 3 → ℂ) {c : Fin 3 → ℕ}
    {T : (Fin 3 → Fin 3) → ℂ} (hT : T ∈ flavourWeight c) :
    quarkMassOp m T = (∑ x, c x * m x) • T := by
  funext a
  rw [quarkMassOp, Pi.smul_apply, smul_eq_mul]
  by_cases h : letterCount a = c
  · have e : ∑ i, m (a i) = ∑ x, c x * m x := by
      rw [← h, ← Finset.sum_fiberwise Finset.univ a]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [letterCount, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [e]
  · rw [mem_flavourWeight.1 hT a h, mul_zero, mul_zero]

/-- **The equal spacing rule.** Let `m_u = m_d` and let `T k` be a nonzero state of three quarks
with `k` strange quarks and the eigenvalue `M k` of the additive mass operator (`Δ, Σ*, Ξ*, Ω`
for `k = 0, 1, 2, 3`). Then `M k = 3 m_u + k (m_s - m_u)`. -/
theorem decuplet_equal_spacing {m : Fin 3 → ℂ} (hm : m 1 = m 0) {c : Fin 3 → ℕ}
    (hc : ∑ x, c x = 3) {T : (Fin 3 → Fin 3) → ℂ} (hT : T ∈ flavourWeight c) (h0 : T ≠ 0)
    {M : ℂ} (hM : quarkMassOp m T = M • T) : M = 3 * m 0 + c 2 * (m 2 - m 0) := by
  have h := (quarkMassOp_of_mem_flavourWeight m hT).symm.trans hM
  rw [← smul_left_injective ℂ h0 h]
  have h3 : (c 0 : ℂ) + c 1 + c 2 = 3 := by
    rw [Fin.sum_univ_three] at hc
    exact_mod_cast hc
  rw [Fin.sum_univ_three, hm]
  linear_combination m 0 * h3

/-! ### The Gell-Mann–Okubo formula -/

/-- The hypercharge matrix `diag(1/3, 1/3, -2/3)` as an element of the octet. -/
noncomputable def hyperchargeState : tracelessMatrices (Fin 3) :=
  (3 : ℂ)⁻¹ • octetState .lambda

theorem coe_hyperchargeState :
    (hyperchargeState : Matrix (Fin 3) (Fin 3) ℂ)
      = diagonal fun x => (hypercharge x : ℂ) := by
  change (3 : ℂ)⁻¹ • diagonal ![1, 1, -2] = _
  rw [← diagonal_smul]
  congr 1
  funext x
  fin_cases x <;> norm_num [hypercharge]

/-- The eigenvalues of `[Y, ·]` on the octet baryons. -/
private def fValue : OctetBaryon → ℂ
  | .proton => 1
  | .neutron => 1
  | .xiZero => -1
  | .xiMinus => -1
  | _ => 0

/-- The eigenvalues of the symmetric coupling of `Y` on the octet baryons. -/
private noncomputable def dValue : OctetBaryon → ℂ
  | .proton => -(1 / 3)
  | .neutron => -(1 / 3)
  | .lambda => -(2 / 3)
  | .xiZero => -(1 / 3)
  | .xiMinus => -(1 / 3)
  | _ => 2 / 3

private theorem octetF_hypercharge (B : OctetBaryon) :
    octetF hyperchargeState (octetState B) = fValue B • octetState B := by
  refine Subtype.ext ?_
  rw [coe_octetF, hyperchargeState]
  change ((3 : ℂ)⁻¹ • diagonal ![1, 1, -2]) * octetMatrix B
    - octetMatrix B * ((3 : ℂ)⁻¹ • diagonal ![1, 1, -2]) = fValue B • octetMatrix B
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
  cases B <;> fin_cases i <;> fin_cases j <;> simp [octetMatrix, fValue] <;> ring

private theorem octetD_hypercharge (B : OctetBaryon) :
    octetD hyperchargeState (octetState B) = dValue B • octetState B := by
  refine Subtype.ext ?_
  rw [coe_octetD, hyperchargeState]
  change ((3 : ℂ)⁻¹ • diagonal ![1, 1, -2]) * octetMatrix B
    + octetMatrix B * ((3 : ℂ)⁻¹ • diagonal ![1, 1, -2])
    - (2 / 3 : ℂ) • trace (((3 : ℂ)⁻¹ • diagonal ![1, 1, -2]) * octetMatrix B) • 1
    = dValue B • octetMatrix B
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul, trace_smul,
    trace_fin_three]
  cases B <;> fin_cases i <;> fin_cases j <;> simp [octetMatrix, dValue] <;> ring

/-- **The Gell-Mann–Okubo mass formula.** Let the mass operator on the octet be `M₀ + L(Y)`, where
`M₀` commutes with `SU(3)` and `L(T)` is a family of operators, linear in the octet index `T`,
that commutes with `SU(3)` (so `L(Y)` transforms like the hypercharge component of an octet).
Then every octet baryon is an eigenstate, the members of an isospin multiplet have equal masses,
and `2 (m_N + m_Ξ) = 3 m_Λ + m_Σ`. -/
theorem gellMann_okubo {M₀ : tracelessMatrices (Fin 3) →ₗ[ℂ] tracelessMatrices (Fin 3)}
    (hM₀ : ∀ g (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) B,
      M₀ (adjointSU g hg B) = adjointSU g hg (M₀ B))
    {L : tracelessMatrices (Fin 3) →ₗ[ℂ] tracelessMatrices (Fin 3)
      →ₗ[ℂ] tracelessMatrices (Fin 3)} (hL : IsAdjointEquivariant L) :
    ∃ m : OctetBaryon → ℂ,
      (∀ B, (M₀ + L hyperchargeState) (octetState B) = m B • octetState B)
      ∧ m .neutron = m .proton
      ∧ (m .sigmaZero = m .sigmaPlus ∧ m .sigmaMinus = m .sigmaPlus)
      ∧ m .xiMinus = m .xiZero
      ∧ 2 * (m .proton + m .xiZero) = 3 * m .lambda + m .sigmaPlus := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_adjointSU_comm hM₀
  obtain ⟨α, β, rfl⟩ := hL.exists_eq_octetF_add_octetD
  refine ⟨fun B => c + α * fValue B + β * dValue B, fun B => ?_, rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      octetF_hypercharge, octetD_hypercharge, smul_smul, ← add_smul, ← add_assoc]
  · simp only [fValue, dValue]
    ring

end PhysicsMath.ParticlePhysics.QuarkModel
