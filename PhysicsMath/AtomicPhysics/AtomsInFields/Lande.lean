module

public import PhysicsMath.AtomicPhysics.Transitions.ProjectionTheorem
public import PhysicsMath.QuantumMechanics.AngularMomentum.Addition
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Degenerate

/-!
# Landé's factor: the weak-field Zeeman effect

An atom with orbital angular momentum `l` and spin `s` is coupled by spin-orbit interaction to the
total angular momentum `J = L + S`. In a weak magnetic field along `z` it is perturbed by
`B (μ_B/ħ)(L₃ + 2 S₃)`. Inside a level with angular momentum `j` this operator is `g μ_B B J₃/ħ`
with Landé's factor `g = 1 + (j(j+1) + s(s+1) - l(l+1)) / (2j(j+1))`: to first order the level splits
into `2j + 1` equidistant levels `g μ_B B m`.

## Physical assumptions
The inputs describe the system; no postulate is added. The angular momenta `L` and `S` act on the
two factors of the state space and have `L² = ħ² l(l+1)`, `S² = ħ² s(s+1)`. The magnetic moment is
`-(μ_B/ħ)(L + 2 S)`, so `g = 2` for the spin (see `ParticlePhysics/DiracEquation/` for that value).
The unperturbed level is one multiplet `j` (this is the effect of spin-orbit coupling). The result
is first order in `B`.

## Main definitions
- `landeFactor j l s`
- `zeemanOperator L S`: `L₃ ⊗ 1 + 2 (1 ⊗ S₃)`

## Main results
- `inner_zeemanOperator_eq_landeFactor`: **Landé's factor**: inside the multiplet
  `L₃ + 2 S₃ = g J₃`
- `inner_zeemanOperator_vec`: its matrix in the level is diagonal with the entries `g ħm`
- `eq_landeFactor_of_branch`: **the first-order shifts are `g μ_B B m`**
- `landeFactor_three_halves`, `landeFactor_one_half`: `g = 4/3` and `2/3` for `p_{3/2}`, `p_{1/2}`
- `exists_multiplet_stretched`: the multiplet `j = l + s` occurs

## Not covered
Higher orders in `B` (the Paschen-Back region), the term quadratic in the vector potential, the
decomposition of `l ⊗ s` into all its multiplets, and that a branch of eigenvalues exists.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §113
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct Topology
open Filter

namespace PhysicsMath.AtomicPhysics.AtomsInFields

open QuantumMechanics QuantumMechanics.AngularMomentum QuantumMechanics.Composite
  QuantumMechanics.Foundations QuantumMechanics.PerturbationTheory Transitions

/-- **Landé's factor** `g = 1 + (j(j+1) + s(s+1) - l(l+1)) / (2j(j+1))`. -/
noncomputable def landeFactor (j l s : ℝ) : ℝ :=
  1 + (j * (j + 1) + s * (s + 1) - l * (l + 1)) / (2 * j * (j + 1))

/-- `g = 4/3` for the level `p_{3/2}`. -/
theorem landeFactor_three_halves : landeFactor (3 / 2) 1 (1 / 2) = 4 / 3 := by
  rw [landeFactor]; norm_num

/-- `g = 2/3` for the level `p_{1/2}`. -/
theorem landeFactor_one_half : landeFactor (1 / 2) 1 (1 / 2) = 2 / 3 := by
  rw [landeFactor]; norm_num

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ħ : ℝ} (L : Triple ħ H₁) (S : Triple ħ H₂)

/-- The operator `L₃ + 2 S₃` to which a magnetic field along `z` couples. -/
noncomputable def zeemanOperator : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ :=
  (L.J 2).rTensor H₂ + (2 : ℂ) • (S.J 2).lTensor H₁

/-- The spin `1 ⊗ S` is a vector operator for the total angular momentum. -/
theorem isVectorOperator_lTensor :
    IsVectorOperator (L.add S) fun i => (S.J i).lTensor H₁ := by
  intro i j
  have h := isVectorOperator_J S i j
  have h1 : ⁅(L.J i).rTensor H₂, (S.J j).lTensor H₁⁆ = 0 := by
    rw [Ring.lie_def, (commute_rTensor_lTensor (L.J i) (S.J j)).eq, sub_self]
  have h2 : ⁅(L.add S).J i, (S.J j).lTensor H₁⁆ = (⁅S.J i, S.J j⁆).lTensor H₁ := by
    have e : ⁅(L.J i).rTensor H₂ + (S.J i).lTensor H₁, (S.J j).lTensor H₁⁆
        = ⁅(L.J i).rTensor H₂, (S.J j).lTensor H₁⁆
          + ⁅(S.J i).lTensor H₁, (S.J j).lTensor H₁⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add]; abel
    rw [Triple.J_add, e, h1, zero_add, Ring.lie_def, Ring.lie_def,
      ContinuousLinearMap.lTensor_sub, ContinuousLinearMap.lTensor_mul,
      ContinuousLinearMap.lTensor_mul]
  rw [h2, h]
  simp only [ContinuousLinearMap.lTensor_smul, Fin.sum_univ_three,
    ContinuousLinearMap.lTensor_add]

variable {L S}

/-- **Landé's factor**: inside a multiplet with `j = n/2 > 0` of the total angular momentum,
`L₃ + 2 S₃ = g J₃`, for `L² = ħ² l(l+1)` and `S² = ħ² s(s+1)` with `l = a/2`, `s = b/2`. -/
theorem inner_zeemanOperator_eq_landeFactor {a b n : ℕ} (hL : L.sq = casimir ħ a • 1)
    (hS : S.sq = casimir ħ b • 1) (hn : 0 < n) (M : Multiplet (L.add S) n)
    {v w : H₁ ⊗[ℂ] H₂} (hv : v ∈ M.space) (hw : w ∈ M.space) :
    ⟪w, zeemanOperator L S v⟫_ℂ
      = landeFactor (n / 2) (a / 2) (b / 2) * ⟪w, (L.add S).J 2 v⟫_ℂ := by
  obtain ⟨c, hc⟩ := exists_inner_vector_eq_mul (isVectorOperator_lTensor L S) M
  have hdot := sum_inner_J_vector M hc (M.vec_mem_space (Nat.zero_le _))
  rw [M.norm_vec 0 (Nat.zero_le _), Complex.ofReal_one, one_pow, mul_one] at hdot
  set e := M.vec 0 with he
  -- `J · S = coupling + S²`
  have hsum : ∑ i, (L.add S).J i * (S.J i).lTensor H₁ = L.coupling S + S.sq.lTensor H₁ := by
    have key : ∀ i, (L.add S).J i * (S.J i).lTensor H₁
        = (L.J i).rTensor H₂ * (S.J i).lTensor H₁ + (S.J i * S.J i).lTensor H₁ := fun i => by
      rw [Triple.J_add, add_mul, ← ContinuousLinearMap.lTensor_mul]
    simp only [key, Finset.sum_add_distrib, Triple.coupling]
    congr 1
    simp only [Triple.sq, Fin.sum_univ_three, ContinuousLinearMap.lTensor_add]
  have hLt : L.sq.rTensor H₂ = casimir ħ a • 1 := by
    rw [hL, ContinuousLinearMap.rTensor_smul, ContinuousLinearMap.one_def,
      ContinuousLinearMap.rTensor_id]
    rfl
  have hSt : S.sq.lTensor H₁ = casimir ħ b • 1 := by
    rw [hS, ContinuousLinearMap.lTensor_smul, ContinuousLinearMap.one_def,
      ContinuousLinearMap.lTensor_id]
    rfl
  have hJ := M.isMultipletSpace.sq_apply e (M.vec_mem_space (Nat.zero_le _))
  rw [Triple.sq_add, add_apply, add_apply, smul_apply, hLt, hSt, smul_apply, smul_apply,
    one_apply_eq_self] at hJ
  have hcoup : L.coupling S e = ((casimir ħ n - casimir ħ a - casimir ħ b) / 2) • e := by
    have : (2 : ℂ) • L.coupling S e = (casimir ħ n - casimir ħ a - casimir ħ b) • e := by
      rw [sub_smul, sub_smul, ← hJ]; abel
    rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ two_ne_zero]
  have hdot' : ∑ i, ⟪e, (L.add S).J i ((S.J i).lTensor H₁ e)⟫_ℂ
      = (casimir ħ n - casimir ħ a + casimir ħ b) / 2 := by
    have h := congrArg (fun X : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ => ⟪e, X e⟫_ℂ) hsum
    simp only [sum_apply, inner_sum, mul_apply_eq_comp, add_apply,
      inner_add_right] at h
    have hee : ⟪e, e⟫_ℂ = 1 :=
      inner_self_eq_one_of_norm_eq_one (M.norm_vec 0 (Nat.zero_le _))
    have hsmul : ∀ z : ℂ, ⟪e, z • e⟫_ℂ = z := fun z => by
      have h := inner_smul_right (𝕜 := ℂ) e e z
      rwa [hee, mul_one] at h
    rw [h, hcoup, hSt, smul_apply, one_apply_eq_self, hsmul, hsmul]
    ring
  rw [hdot'] at hdot
  -- the factor
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc' : c = ((landeFactor (n / 2) (a / 2) (b / 2) - 1 : ℝ) : ℂ) := by
    have h0 : casimir ħ n ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos L.hbar_pos 2)
      (mul_pos (div_pos hn' two_pos) (by positivity))).ne'
    refine mul_right_cancel₀ h0 ?_
    rw [← hdot, landeFactor, add_sub_cancel_left]
    have hħ := L.hbar_ne_zero
    have h1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    simp only [casimir]
    push_cast
    field_simp
    ring
  have e1 : zeemanOperator L S = (L.add S).J 2 + (S.J 2).lTensor H₁ := by
    rw [zeemanOperator, Triple.J_add]
    module
  rw [e1, add_apply, inner_add_right, hc 2 v hv w hw, hc']
  push_cast
  ring

/-- **The matrix of `L₃ + 2 S₃` in the level** is diagonal in the standard basis, with the entries
`g ħm`, `m = j - k`. -/
theorem inner_zeemanOperator_vec {a b n : ℕ} (hL : L.sq = casimir ħ a • 1)
    (hS : S.sq = casimir ħ b • 1) (hn : 0 < n) (M : Multiplet (L.add S) n) {k k' : ℕ}
    (hk : k ≤ n) (hk' : k' ≤ n) :
    ⟪M.vec k', zeemanOperator L S (M.vec k)⟫_ℂ
      = if k' = k then ((landeFactor (n / 2) (a / 2) (b / 2) * (ħ * (n / 2 - k)) : ℝ) : ℂ)
        else 0 := by
  rw [inner_zeemanOperator_eq_landeFactor hL hS hn M (M.vec_mem_space hk) (M.vec_mem_space hk'),
    M.third k hk, inner_smul_right]
  split_ifs with h
  · rw [h, inner_self_eq_one_of_norm_eq_one (M.norm_vec k hk), mul_one]
    push_cast
    ring
  · have h' := M.orthonormal.2
      (i := ⟨k', Nat.lt_succ_of_le hk'⟩) (j := ⟨k, Nat.lt_succ_of_le hk⟩)
      (fun he => h (congrArg Fin.val he))
    rw [h', mul_zero, mul_zero]

/-- **The first-order Zeeman shifts are `g μ m`** with `μ = μ_B` times the field. Let the multiplet
be the eigenspace of the unperturbed Hamiltonian `H₀` with the energy `E₀`, and let `V` be the
perturbation `(μ/ħ)(L₃ + 2 S₃)` per unit strength. Every differentiable branch of eigenvalues
`E(λ)` of `H₀ + λV` with a continuous eigenvector that does not vanish at `0` has `E'(0) = g μ m`
for one of the values `m = j, j-1, …, -j`. -/
theorem eq_landeFactor_of_branch {a b n : ℕ} (hL : L.sq = casimir ħ a • 1)
    (hS : S.sq = casimir ħ b • 1) (hn : 0 < n) (M : Multiplet (L.add S) n)
    {H₀ V : Observable (H₁ ⊗[ℂ] H₂)} {μ E₀ E₁ : ℝ} {E : ℝ → ℝ} {ψ : ℝ → H₁ ⊗[ℂ] H₂}
    (hlevel : Module.End.eigenspace (H₀ : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂).toLinearMap E₀ = M.space)
    (hV : (V : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂) = ((μ / ħ : ℝ) : ℂ) • zeemanOperator L S)
    (hψ : ContinuousAt ψ 0) (hE : HasDerivAt E E₁ 0) (h0 : E 0 = E₀)
    (heig : ∀ᶠ l in 𝓝 0, perturbed H₀ V l (ψ l) = (E l : ℂ) • ψ l) (hne : ψ 0 ≠ 0) :
    ∃ k ≤ n, E₁ = landeFactor (n / 2) (a / 2) (b / 2) * μ * (n / 2 - k) := by
  have hmem : ψ 0 ∈ M.space := by
    rw [← hlevel, Module.End.mem_eigenspace_iff]
    simpa [perturbed, h0] using heig.self_of_nhds
  have hex : ∃ k ≤ n, ⟪M.vec k, ψ 0⟫_ℂ ≠ 0 := by
    by_contra! hc
    refine hne (inner_self_eq_zero.mp (?_ : ⟪ψ 0, ψ 0⟫_ℂ = 0))
    have : ∀ w ∈ M.space, ⟪w, ψ 0⟫_ℂ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact hc k (Nat.le_of_lt_succ k.2)
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact this _ hmem
  obtain ⟨k, hk, h⟩ := hex
  refine ⟨k, hk, ?_⟩
  have hχ : M.vec k ∈ Module.End.eigenspace
      (H₀ : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂).toLinearMap E₀ := hlevel ▸ M.vec_mem_space hk
  have h1 := inner_perturbation_eq_of_branch hψ hE h0 heig (Module.End.mem_eigenspace_iff.mp hχ)
  rw [hV, smul_apply, inner_smul_right, inner_zeemanOperator_eq_landeFactor hL hS hn M hmem
    (M.vec_mem_space hk), ← (L.add S).inner_J, M.third k hk, inner_smul_left,
    Complex.conj_ofReal, ← mul_assoc, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ h h1
  have hħ := L.hbar_ne_zero
  apply Complex.ofReal_injective
  rw [← h2]
  push_cast
  field_simp

/-- **The multiplet `j = l + s` occurs** in the product of the multiplets `l` and `s`. -/
theorem exists_multiplet_stretched {a b : ℕ} (M : Multiplet L a) (N : Multiplet S b) :
    ∃ P : Multiplet (L.add S) (a + b), P.vec 0 ≠ 0 := by
  set v := M.vec 0 ⊗ₜ[ℂ] N.vec 0 with hv
  have hv0 : v ≠ 0 := by
    rw [← norm_ne_zero_iff, hv, TensorProduct.norm_tmul, M.norm_vec 0 (Nat.zero_le _),
      N.norm_vec 0 (Nat.zero_le _), mul_one]
    exact one_ne_zero
  have h3 : (L.add S).J 2 v = ((ħ * (a / 2 + b / 2) : ℝ) : ℂ) • v := by
    rw [Triple.J_add, add_apply, hv, ContinuousLinearMap.rTensor_tmul,
      ContinuousLinearMap.lTensor_tmul, M.third 0 (Nat.zero_le _), N.third 0 (Nat.zero_le _),
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
    push_cast
    ring_nf
  have hr : (L.add S).raise v = 0 := by
    have e : (L.add S).raise = L.raise.rTensor H₂ + S.raise.lTensor H₁ := by
      simp only [Triple.raise, Triple.J_add, ContinuousLinearMap.rTensor_add,
        ContinuousLinearMap.lTensor_add, ContinuousLinearMap.rTensor_smul,
        ContinuousLinearMap.lTensor_smul]
      module
    rw [e, add_apply, hv, ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.lTensor_tmul,
      M.raise 0 (Nat.zero_le _), N.raise 0 (Nat.zero_le _)]
    simp [ladderCoeff_self]
  have hsq : (L.add S).sq v = casimir ħ (a + b) • v := by
    have h : (L.add S).sq = (L.add S).lower * (L.add S).raise + (L.add S).J 2 * (L.add S).J 2
        + (ħ : ℂ) • (L.add S).J 2 := by
      rw [(L.add S).lower_mul_raise]; abel
    rw [h, add_apply, add_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, hr, map_zero,
      h3, map_smul, h3, smul_smul, smul_smul, zero_add, ← add_smul, casimir]
    congr 1
    push_cast
    ring
  obtain ⟨P, -⟩ := exists_multiplet
    ((L.add S).isMultipletSpace_eigenspace (casimir ħ (a + b)))
    ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr hsq, hv0⟩)
  refine ⟨P, fun h => ?_⟩
  simpa [h] using P.norm_vec 0 (Nat.zero_le _)

end PhysicsMath.AtomicPhysics.AtomsInFields
