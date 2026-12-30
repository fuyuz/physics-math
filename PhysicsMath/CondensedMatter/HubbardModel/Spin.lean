module

public import PhysicsMath.CondensedMatter.HubbardModel.PairRepresentation

/-!
# The total spin of some states

States without down electrons have the largest total spin, `N_e / 2`. States in which every site
is empty or doubly occupied are singlets.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `electronSpinSq_mulVec_polarized`: the states with `N_↑ = n`, `N_↓ = 0` have the spin `n / 2`
- `electronSpinSq_mulVec_ofPairs_diagonal`: diagonal matrices `W` are singlets
- `preservesSupport_electronSpinSq`: `S²` does not change `N_↑` and `N_↓`

## References
- E. H. Lieb, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- A state is the sum of its basis states. -/
theorem eq_sum_smul_occupationKet (ψ : ModeSet N → ℂ) : ψ = ∑ S, ψ S • occupationKet S := by
  funext T
  simp [occupationKet, Finset.sum_apply, Pi.single_apply]

/-! ### Polarized states -/

/-- `S^z` counts half the difference of the numbers of up and down electrons. -/
theorem electronSpin_two_mulVec_apply (ψ : ModeSet N → ℂ) (S : ModeSet N) :
    (electronSpin 2 *ᵥ ψ) S
      = 2⁻¹ * (((spinSet S 0).card : ℂ) - (spinSet S 1).card) * ψ S := by
  rw [electronSpin_two_eq, smul_mulVec, sub_mulVec, spinNumber_eq_diagonal,
    spinNumber_eq_diagonal, Pi.smul_apply, Pi.sub_apply, mulVec_diagonal, mulVec_diagonal,
    smul_eq_mul]
  ring

theorem electronSpin_two_mulVec_of_sector {ψ : ModeSet N → ℂ} {a b : ℕ}
    (h : IsSupported (fun S => (spinSet S 0).card = a ∧ (spinSet S 1).card = b) ψ) :
    electronSpin 2 *ᵥ ψ = (2⁻¹ * ((a : ℂ) - b)) • ψ := by
  funext S
  rw [electronSpin_two_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : (spinSet S 0).card = a ∧ (spinSet S 1).card = b
  · rw [hS.1, hS.2]
  · rw [h S hS, mul_zero, mul_zero]

/-- Without down electrons there is nothing to raise. -/
theorem spinRaise_mulVec_of_no_down {ψ : ModeSet N → ℂ}
    (h : IsSupported (fun S => (spinSet S 1).card = 0) ψ) : spinRaise *ᵥ ψ = 0 := by
  rw [eq_sum_smul_occupationKet ψ, mulVec_sum]
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : (spinSet S 1).card = 0
  swap
  · rw [h S hS, zero_smul, mulVec_zero]
  rw [mulVec_smul, spinRaise, spinBilinear_single, sum_mulVec, sum_eq_zero, smul_zero]
  intro x _
  have hx : mode (x, 1) ∉ S := fun hx => by
    rw [card_eq_zero] at hS
    exact notMem_empty x (hS ▸ mem_spinSet.2 hx)
  rw [← mulVec_mulVec, electron_mulVec_ket, ite_eq_right hx, mulVec_zero]

/-- **States without down electrons have the largest total spin.** -/
theorem electronSpinSq_mulVec_polarized {ψ : ModeSet N → ℂ} {n : ℕ}
    (h : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = 0) ψ) :
    electronSpinSq N *ᵥ ψ = ((n / 2 : ℂ) * (n / 2 + 1)) • ψ := by
  refine electronSpinSq_mulVec_of_raise (spinRaise_mulVec_of_no_down fun S hS =>
    h S fun h' => hS h'.2) ?_
  rw [electronSpin_two_mulVec_of_sector h, Nat.cast_zero, sub_zero, div_eq_inv_mul]

/-! ### Singlets -/

private theorem hop_mulVec_pairedSet (x : Fin N) (σ τ : Fin 2) (A : Finset (Fin N)) :
    ((electron (x, σ))ᴴ * electron (x, τ)) *ᵥ occupationKet (pairedSet A)
      = if σ = τ ∧ x ∈ A then occupationKet (pairedSet A) else 0 := by
  rcases eq_or_ne σ τ with rfl | h
  · rw [← density, density_eq_diagonal]
    funext S
    rw [mulVec_diagonal]
    rcases eq_or_ne S (pairedSet A) with rfl | hS
    · simp only [mode_mem_pairedSet, true_and]
      split_ifs
      · rw [one_mul]
      · rw [zero_mul, Pi.zero_apply]
    · have h0 : occupationKet (pairedSet A) S = 0 := by rw [occupationKet, Pi.single_eq_of_ne hS]
      rw [h0, mul_zero]
      split_ifs
      exacts [h0.symm, rfl]
  rw [ite_eq_right fun h' => h h'.1, ← mulVec_mulVec, electron_mulVec_ket]
  simp only [mode_mem_pairedSet]
  split_ifs with hx
  swap
  · rw [mulVec_zero]
  have hmem : mode (x, σ) ∈ (pairedSet A).erase (mode (x, τ)) := by
    refine mem_erase.2 ⟨fun e => h (Prod.mk.inj (finProdFinEquiv.injective e)).2, ?_⟩
    exact (mode_mem_pairedSet (x, σ) A).2 hx
  rw [mulVec_smul, conjTranspose_electron_mulVec_ket, ite_eq_left hmem, smul_zero]

/-- A spin matrix acts on a paired basis state by its trace. -/
theorem spinBilinear_mulVec_pairedSet (B : Matrix (Fin 2) (Fin 2) ℂ) (A : Finset (Fin N)) :
    spinBilinear B *ᵥ occupationKet (pairedSet A)
      = (A.card * B.trace) • occupationKet (pairedSet A) := by
  have h : ∀ x : Fin N, ∀ σ τ : Fin 2,
      (((1 : Matrix (Fin N) (Fin N) ℂ) x x * B σ τ) • ((electron (x, σ))ᴴ * electron (x, τ)))
        *ᵥ occupationKet (pairedSet A)
      = if σ = τ then (if x ∈ A then B σ τ • occupationKet (pairedSet A) else 0) else 0 := by
    intro x σ τ
    rw [one_apply_eq, one_mul, smul_mulVec, hop_mulVec_pairedSet, ite_and]
    split_ifs <;> simp
  have h0 : ∀ x y : Fin N, x ≠ y → ∀ σ τ : Fin 2,
      (((1 : Matrix (Fin N) (Fin N) ℂ) x y * B σ τ) • ((electron (x, σ))ᴴ * electron (y, τ)))
        = 0 := fun x y hxy σ τ => by rw [one_apply_ne hxy, zero_mul, zero_smul]
  have hx : ∀ x : Fin N, ∀ σ : Fin 2,
      ∑ q : Fin N × Fin 2, (((1 : Matrix (Fin N) (Fin N) ℂ) x q.1 * B σ q.2)
          • ((electron (x, σ))ᴴ * electron q)) *ᵥ occupationKet (pairedSet A)
        = if x ∈ A then B σ σ • occupationKet (pairedSet A) else 0 := by
    intro x σ
    rw [Fintype.sum_prod_type, sum_eq_single x]
    · simp only [h, sum_ite_eq, mem_univ, ite_true]
    · intro y _ hy
      exact sum_eq_zero fun τ _ => by rw [h0 x y hy.symm, zero_mulVec]
    · simp
  simp only [spinBilinear, dGamma, sum_mulVec, kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp only [hx, Fin.sum_univ_two]
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, sum_const, sum_const, trace_fin_two,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← add_smul,
    mul_add]

/-- **A state in which every site is empty or doubly occupied is a singlet.** -/
theorem electronSpin_mulVec_ofPairs_diagonal (a : Fin 3) (d : Finset (Fin N) → ℂ) :
    electronSpin a *ᵥ ofPairs (diagonal d) = 0 := by
  rw [eq_sum_smul_occupationKet (ofPairs (diagonal d)), mulVec_sum]
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : spinSet S 0 = spinSet S 1
  swap
  · rw [ofPairs_apply, diagonal_apply_ne _ hS, mul_zero, zero_smul, mulVec_zero]
  have hP : S = pairedSet (spinSet S 0) := by
    have h : pairedSet (spinSet S 0) = pairSet (spinSet S 0) (spinSet S 1) := by
      rw [← hS, pairedSet, pairSet]
      simp only [ite_self]
    rw [h, pairSet_spinSet]
  have ht : ((2⁻¹ : ℂ) • pauliSigma a).trace = 0 := by
    rw [trace_smul, trace_fin_two]
    fin_cases a <;> simp [pauliSigma]
  rw [mulVec_smul, hP, electronSpin, spinBilinear_mulVec_pairedSet, ht, mul_zero, zero_smul,
    smul_zero]

theorem electronSpinSq_mulVec_ofPairs_diagonal (d : Finset (Fin N) → ℂ) :
    electronSpinSq N *ᵥ ofPairs (diagonal d) = 0 := by
  rw [electronSpinSq, sum_mulVec]
  exact sum_eq_zero fun a _ => by
    rw [← mulVec_mulVec, electronSpin_mulVec_ofPairs_diagonal, mulVec_zero]

/-! ### `S²` and the numbers of electrons -/

theorem isHermitian_electronSpinSq : (electronSpinSq N).IsHermitian := by
  rw [IsHermitian, electronSpinSq, conjTranspose_sum]
  exact sum_congr rfl fun a _ => by
    rw [conjTranspose_mul, (isHermitian_electronSpin a).eq]

/-- `S²` changes neither `N_↑` nor `N_↓`. -/
theorem preservesSupport_electronSpinSq (p : ℕ → ℕ → Prop) :
    PreservesSupport (fun S : ModeSet N => p (spinSet S 0).card (spinSet S 1).card)
      (electronSpinSq N) := by
  intro S T hT hS
  by_contra h
  have hdiag : ∀ (B : HubbardOp N) (d : ModeSet N → ℂ), Commute (electronSpinSq N) B →
      B = diagonal d → d S = d T := by
    intro B d hc hB
    have h1 := congrFun (congrFun hc.eq S) T
    rw [hB, mul_diagonal, diagonal_mul, mul_comm (d S)] at h1
    exact (mul_left_cancel₀ h h1).symm
  have hsum : ∀ σ, Commute (electronSpinSq N) (spinNumber σ) := fun σ => by
    have hz : Commute (electronSpinSq N) (spinNumber 0 - spinNumber 1 : HubbardOp N) := by
      have h := (commute_electronSpinSq_electronSpin (N := N) 2).smul_right (2 : ℂ)
      rwa [electronSpin_two_eq, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h
    have ht : Commute (electronSpinSq N) (spinNumber 0 + spinNumber 1 : HubbardOp N) := by
      have e : (spinNumber 0 + spinNumber 1 : HubbardOp N) = spinBilinear 1 := by
        simp only [spinNumber_eq_spinBilinear, spinBilinear, dGamma, ← sum_add_distrib,
          ← add_smul, kroneckerMap_apply, ← mul_add]
        have : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) + Matrix.single 1 1 1) = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        simp only [← Matrix.add_apply, this]
      rw [e]
      refine Commute.sum_left _ _ _ fun a _ => ?_
      have : Commute (electronSpin a : HubbardOp N) (spinBilinear 1) := by
        refine sub_eq_zero.1 ((spinBilinear_commutator _ _).trans ?_)
        rw [Matrix.mul_one, Matrix.one_mul, sub_self, ← zero_smul ℂ (0 : Matrix _ _ ℂ),
          spinBilinear_smul, zero_smul]
      exact this.mul_left this
    have h2 : (spinNumber σ : HubbardOp N) = (2⁻¹ : ℂ) • ((spinNumber 0 + spinNumber 1)
        + (if σ = 0 then (1 : ℂ) else -1) • (spinNumber 0 - spinNumber 1)) := by
      fin_cases σ
      · simp only [Fin.zero_eta, ite_true]
        module
      · simp only [Fin.mk_one, one_ne_zero, ite_false]
        module
    rw [h2]
    exact (ht.add_right (hz.smul_right _)).smul_right _
  have hn : ∀ σ, (spinSet S σ).card = (spinSet T σ).card := fun σ => by
    exact_mod_cast hdiag _ (fun S => ((spinSet S σ).card : ℂ)) (hsum σ)
      (spinNumber_eq_diagonal σ)
  dsimp only at hT hS
  rw [hn 0, hn 1] at hS
  exact hS hT

end PhysicsMath.CondensedMatter.HubbardModel
