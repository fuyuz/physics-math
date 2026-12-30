module

public import PhysicsMath.CondensedMatter.HubbardModel.Spin
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg

/-!
# One electron on every site: a chain of spins `½`

The states with exactly one electron on every site are the states of spins `½`, one at each site.
An electron operator that changes only the spin of the electron at a site acts on them as an
operator of that spin, and the total spin of the electrons is the total spin of the chain.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `singleState σ`: the basis state with one electron on every site with the spins `σ`
- `spinEmbedding N`: the isometry `J` of the spin chain into the Fock space

## Main results
- `hop_mulVec_occupationKet`: the action of `c†_p c_q` on a basis state
- `conjTranspose_mul_spinEmbedding`: `J† J = 1`
- `hop_mul_spinEmbedding`: `c†_{xα} c_{xβ} J = J E_x^{αβ}`
- `electronSpin_mul_spinEmbedding`: `S^a J = J S^a_{spins}`

## References
- P. W. Anderson, Phys. Rev. **115**, 2 (1959)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-- **The action of `c†_p c_q` on a basis state**: the electron of the mode `q` moves to `p`. -/
theorem hop_mulVec_occupationKet (p q : Fin N × Fin 2) (T : ModeSet N) :
    ((electron p)ᴴ * electron q) *ᵥ occupationKet T
      = if mode q ∈ T ∧ mode p ∉ T.erase (mode q) then
          (jwSign (mode q) T * jwSign (mode p) (T.erase (mode q)))
            • occupationKet (insert (mode p) (T.erase (mode q)))
        else 0 := by
  rw [← mulVec_mulVec, electron_mulVec_ket, ite_and]
  by_cases hq : mode q ∈ T
  · rw [ite_eq_left hq, ite_eq_left hq, mulVec_smul, conjTranspose_electron_mulVec_ket, ite_not]
    split_ifs
    · rw [smul_zero]
    · rw [smul_smul]
  · rw [ite_eq_right hq, ite_eq_right hq, mulVec_zero]

/-- The basis state with one electron on every site, with the spin `σ x` at the site `x`. -/
def singleState (σ : Config fun _ : Fin N => Fin (1 + 1)) : ModeSet N :=
  univ.image fun x => mode (x, σ x)

theorem mode_mem_singleState (p : Fin N × Fin 2) (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    mode p ∈ singleState σ ↔ p.2 = σ p.1 := by
  rw [singleState, mem_image]
  constructor
  · rintro ⟨x, -, h⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact h2.symm
  · intro h
    exact ⟨p.1, mem_univ _, by rw [← h]⟩

theorem spinSet_singleState (σ : Config fun _ : Fin N => Fin (1 + 1)) (α : Fin 2) :
    spinSet (singleState σ) α = univ.filter fun x => σ x = α := by
  ext x
  rw [mem_spinSet, mode_mem_singleState, mem_filter]
  exact ⟨fun h => ⟨mem_univ _, h.symm⟩, fun h => h.2.symm⟩

theorem singleState_injective : Function.Injective (singleState (N := N)) := fun σ τ h => by
  funext x
  have := (mode_mem_singleState (x, σ x) σ).2 rfl
  rw [h, mode_mem_singleState] at this
  exact this

theorem card_singleState (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    (singleState σ).card = N := by
  rw [singleState, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun x y h => (Prod.mk.inj (finProdFinEquiv.injective h)).1

theorem doubleCount_singleState (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    doubleCount (singleState σ) = 0 := by
  rw [doubleCount, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_inter, spinSet_singleState, spinSet_singleState, mem_filter, mem_filter] at hx
  exact zero_ne_one (hx.1.2.symm.trans hx.2.2)

/-- The isometry of the states of the spin chain into the Fock space. -/
def spinEmbedding (N : ℕ) : Matrix (ModeSet N) (Config fun _ : Fin N => Fin (1 + 1)) ℂ :=
  Matrix.of fun S σ => if S = singleState σ then 1 else 0

theorem spinEmbedding_mulVec_ket (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    spinEmbedding N *ᵥ ket σ = occupationKet (singleState σ) := by
  funext S
  rw [ket, mulVec_single_one, col_apply, spinEmbedding, of_apply, occupationKet, Pi.single_apply]

theorem spinEmbedding_mulVec_singleState (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ)
    (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    (spinEmbedding N *ᵥ v) (singleState σ) = v σ := by
  simp only [mulVec, dotProduct, spinEmbedding, of_apply, singleState_injective.eq_iff, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem spinEmbedding_mulVec_of_notMem (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ)
    {S : ModeSet N} (h : ∀ σ, S ≠ singleState σ) : (spinEmbedding N *ᵥ v) S = 0 := by
  simp only [mulVec, dotProduct, spinEmbedding, of_apply]
  exact sum_eq_zero fun σ _ => by rw [ite_eq_right (h σ), zero_mul]

/-- **`J` is an isometry.** -/
theorem conjTranspose_mul_spinEmbedding : (spinEmbedding N)ᴴ * spinEmbedding N = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, conjTranspose_apply, spinEmbedding, of_apply]
  rw [sum_eq_single (singleState σ)]
  · simp only [ite_true, star_one, one_mul, singleState_injective.eq_iff, Matrix.one_apply]
  · intro S _ hS
    rw [ite_eq_right hS, star_zero, zero_mul]
  · simp

theorem sqNorm_spinEmbedding_mulVec (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    sqNorm (spinEmbedding N *ᵥ v) = sqNorm v := by
  rw [sqNorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul_spinEmbedding,
    one_mulVec, sqNorm]

/-- The states of the chain are states of `N` electrons. -/
theorem isSupported_spinEmbedding_mulVec (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    IsSupported (fun S : ModeSet N => S.card = N) (spinEmbedding N *ᵥ v) := fun _ hS =>
  spinEmbedding_mulVec_of_notMem v fun σ h => hS (h ▸ card_singleState σ)

private theorem erase_insert_singleState (x : Fin N) (α : Fin 2)
    (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    insert (mode (x, α)) ((singleState σ).erase (mode (x, σ x)))
      = singleState (Function.update σ x α) := by
  ext j
  obtain ⟨⟨y, τ⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [mem_insert, mem_erase, mode_mem_singleState, mode_mem_singleState,
    finProdFinEquiv.injective.eq_iff, Ne, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
    Prod.mk.injEq]
  rcases eq_or_ne y x with rfl | h
  · rw [Function.update_self]
    exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd ⟨rfl, h.2⟩ h.1,
      fun h => Or.inl ⟨rfl, h⟩⟩
  · rw [Function.update_of_ne h]
    simp [h]

/-- The sign of a mode does not depend on the spin of the electron at its site. -/
private theorem jwSign_erase_singleState (x : Fin N) (α : Fin 2)
    (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    jwSign (mode (x, α)) ((singleState σ).erase (mode (x, σ x)))
      = jwSign (mode (x, σ x)) (singleState σ) := by
  refine congrArg (fun s : ModeSet N => (-1 : ℂ) ^ s.card) ?_
  ext j
  obtain ⟨⟨y, τ⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [mem_filter, mem_filter, mem_erase, mode_mem_singleState, Ne,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  have hlt : ∀ β : Fin 2, y ≠ x → (mode (y, τ) < mode (x, β) ↔ y < x) := by
    intro β h
    rw [Fin.lt_def, Fin.lt_def, mode, mode, finProdFinEquiv_apply_val,
      finProdFinEquiv_apply_val]
    have h1 := τ.2
    have h2 := β.2
    have h3 : (y : ℕ) ≠ x := Fin.val_ne_of_ne h
    dsimp only
    omega
  rcases eq_or_ne y x with rfl | h
  · constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact absurd ⟨rfl, h2⟩ h1
    · rintro ⟨h2, h3⟩
      dsimp only at h2
      subst h2
      exact absurd h3 (lt_irrefl _)
  · rw [hlt α h, hlt (σ x) h]
    simp [h]

/-- A hop at one site flips the spin there. -/
theorem hop_mulVec_singleState (x : Fin N) (α β : Fin 2)
    (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    ((electron (x, α))ᴴ * electron (x, β)) *ᵥ occupationKet (singleState σ)
      = if σ x = β then occupationKet (singleState (Function.update σ x α)) else 0 := by
  rw [hop_mulVec_occupationKet]
  by_cases h : σ x = β
  · subst h
    have h1 : mode (x, σ x) ∈ singleState σ := (mode_mem_singleState (x, σ x) σ).2 rfl
    have h2 : mode (x, α) ∉ (singleState σ).erase (mode (x, σ x)) := by
      rw [mem_erase, mode_mem_singleState]
      exact fun h => h.1 (by rw [show α = σ x from h.2])
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left rfl, jwSign_erase_singleState, jwSign_mul_self,
      one_smul, erase_insert_singleState]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, -⟩
    rw [mode_mem_singleState] at h1
    exact h h1.symm

/-- **The electron operators of one site are the operators of its spin.** -/
theorem hop_mul_spinEmbedding (x : Fin N) (α β : Fin 2) :
    (electron (x, α))ᴴ * electron (x, β) * spinEmbedding N
      = spinEmbedding N * onSite x (Matrix.single α β 1) := by
  refine ext_iff_mulVec.2 fun v => ?_
  have hket : ∀ σ : Config fun _ : Fin N => Fin (1 + 1),
      ((electron (x, α))ᴴ * electron (x, β) * spinEmbedding N) *ᵥ ket σ
        = (spinEmbedding N * onSite x (Matrix.single α β 1)) *ᵥ ket σ := by
    intro σ
    rw [← mulVec_mulVec, spinEmbedding_mulVec_ket, hop_mulVec_singleState,
      ← mulVec_mulVec _ (spinEmbedding N), onSite_mulVec_ket]
    rcases eq_or_ne (σ x) β with h | h
    · rw [ite_eq_left h, sum_eq_single α, h, single_apply_same, one_smul,
        spinEmbedding_mulVec_ket]
      · intro q _ hq
        rw [single_apply_of_row_ne (Ne.symm hq), zero_smul]
      · simp
    · rw [ite_eq_right h, sum_eq_zero, mulVec_zero]
      intro q _
      rw [single_apply_of_col_ne _ _ (Ne.symm h), zero_smul]
  have hv : v = ∑ σ : Config fun _ : Fin N => Fin (1 + 1), v σ • ket σ := by
    funext τ
    simp [ket, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [mulVec_sum, mulVec_smul, hket]

theorem spinBilinear_mul_spinEmbedding (B : Matrix (Fin 2) (Fin 2) ℂ) :
    spinBilinear B * spinEmbedding N = spinEmbedding N * ∑ x, onSite x B := by
  have h : ∀ x : Fin N, ∑ α, ∑ β, B α β • ((electron (x, α))ᴴ * electron (x, β)
      * spinEmbedding N) = spinEmbedding N * onSite x B := by
    intro x
    conv_rhs => rw [matrix_eq_sum_single B]
    simp only [hop_mul_spinEmbedding, map_sum, Matrix.mul_sum]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    rw [← Matrix.mul_smul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have hsum : (spinBilinear B : HubbardOp N)
      = ∑ x, ∑ α, ∑ β, B α β • ((electron (x, α))ᴴ * electron (x, β)) := by
    rw [spinBilinear, dGamma, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single x]
    · simp only [kroneckerMap_apply, one_apply_eq, one_mul]
    · intro y _ hy
      exact sum_eq_zero fun β _ => by
        rw [kroneckerMap_apply, one_apply_ne hy.symm, zero_mul, zero_smul]
    · simp
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← h x]
  simp only [Matrix.sum_mul, Matrix.smul_mul]

/-- The spin `½` of the library is `σ/2`. -/
theorem spinMatrix_one_eq_pauli (a : Fin 3) :
    spinMatrix 1 a = (2⁻¹ : ℂ) • pauliSigma a := by
  have hr : PhysicsMath.QuantumMechanics.AngularMomentum.raiseMatrix 1 1
      = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PhysicsMath.QuantumMechanics.AngularMomentum.raiseMatrix]
  have h1 := spinMatrix_raise 1
  have h2 := spinMatrix_lower 1
  rw [hr] at h1 h2
  have h0 : spinMatrix 1 0 = (2⁻¹ : ℂ) • pauliSigma 0 := by
    have h : (2 : ℂ) • spinMatrix 1 0 = !![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix _ _ ℂ)ᴴ := by
      rw [← h2, ← h1]
      module
    have e : !![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = pauliSigma 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    rw [← e, ← h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  fin_cases a
  · exact h0
  · have h : (2 * Complex.I) • spinMatrix 1 1
        = !![0, 1; 0, 0] - (!![0, 1; 0, 0] : Matrix _ _ ℂ)ᴴ := by
      rw [← h2, ← h1]
      module
    have e : !![0, 1; 0, 0] - (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        = Complex.I • pauliSigma 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    rw [e] at h
    have h' := congrArg (fun M => (2 * Complex.I)⁻¹ • M) h
    simp only [smul_smul] at h'
    rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul, mul_inv,
      mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one] at h'
    exact h'
  · simp only [Fin.reduceFinMk]
    rw [spinMatrix_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    norm_num

/-- **The total spin of the electrons is the total spin of the chain.** -/
theorem electronSpin_mul_spinEmbedding (a : Fin 3) :
    electronSpin a * spinEmbedding N = spinEmbedding N * totalSpin 1 univ a := by
  rw [electronSpin, spinBilinear_mul_spinEmbedding, ← spinMatrix_one_eq_pauli]
  rfl

theorem electronSpinSq_mul_spinEmbedding :
    electronSpinSq N * spinEmbedding N = spinEmbedding N * totalSpinSq 1 univ := by
  rw [electronSpinSq, totalSpinSq, Matrix.sum_mul, Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc, electronSpin_mul_spinEmbedding, ← Matrix.mul_assoc,
    electronSpin_mul_spinEmbedding, Matrix.mul_assoc]

end PhysicsMath.CondensedMatter.HubbardModel
