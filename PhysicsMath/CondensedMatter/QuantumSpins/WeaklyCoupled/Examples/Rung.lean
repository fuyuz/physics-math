module

public import PhysicsMath.CondensedMatter.HubbardModel.SinglyOccupied
public import PhysicsMath.CondensedMatter.QuantumSpins.WeaklyCoupled.Ring
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.WeaklyCoupled

/-!
# Two spins ½ with a strong antiferromagnetic bond

The unit `J' (S₀ · S₁ + ¾)` of the ladder and of the dimerized chain: its ground state is the
singlet with the energy `0`, and the triplet lies at `J'`. Chains of such units, on the sites
`(x, s) ∈ ℤ/2L × {0, 1}`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `rungTerm J'`, `rungSinglet`
- `rungSites`: the sites `ℤ/2L × {0, 1}` as `L` pairs of units

## Main results
- `isGroundStateWithGap_rungTerm`
- `norm_spin_kronecker_le`: the norm of a product of two spin components is at most `¼`
- `sum_rungSites_rungs`, `rungBonds_hamiltonian_submatrix`
- `exists_isGroundStateWithGap_rungBonds`: a gap for weak bonds between the units

## References
- E. Dagotto, T. M. Rice, *Surprises on the Way from One- to Two-Dimensional Quantum Magnets: The
  Ladder Materials*, Science 271, 618 (1996)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
open PhysicsMath.CondensedMatter.HubbardModel
open scoped Kronecker ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-- The term `J' (S₀ · S₁ + ¾)` of two spins ½. -/
noncomputable def rungTerm (J' : ℝ) : SpinOp (Fin 2) 1 :=
  (J' : ℂ) • (spinDot 1 0 1 + (3 / 4 : ℂ) • 1)

/-- The term is Hermitian. -/
theorem isHermitian_rungTerm (J' : ℝ) : (rungTerm J').IsHermitian := by
  refine IsHermitian.smul ((isHermitian_spinDot 1 0 1).add ?_) (conj_ofReal J')
  refine isHermitian_one.smul ?_
  rw [isSelfAdjoint_iff, star_div₀, star_ofNat, star_ofNat]

/-- The singlet `(|↑↓⟩ - |↓↑⟩)/√2`. -/
noncomputable def rungSinglet (c : Config fun _ : Fin 2 => Fin (1 + 1)) : ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ *
    (if c 0 = 0 ∧ c 1 = 1 then 1 else if c 0 = 1 ∧ c 1 = 0 then -1 else 0)

private theorem sqrt_two_inv_sq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]

private theorem star_singlet_dotProduct : star rungSinglet ⬝ᵥ rungSinglet = 1 := by
  rw [dotProduct, ← (finTwoArrowEquiv (Fin (1 + 1))).symm.sum_comp, Fintype.sum_prod_type]
  simp [rungSinglet, Fin.sum_univ_two, sqrt_two_inv_sq]
  norm_num

/-- `S₀ · S₁ + ¾` is the projection on the orthogonal complement of the singlet. -/
private theorem spinDot_add_eq :
    spinDot 1 (0 : Fin 2) 1 + (3 / 4 : ℂ) • 1 = 1 - vecMulVec rungSinglet (star rungSinglet) := by
  have hdot : spinDot 1 (0 : Fin 2) 1
      = ∑ a, siteProduct fun _ : Fin 2 => spinMatrix 1 a := by
    refine sum_congr rfl fun a _ => ?_
    rw [spin, spin, ← siteProduct_update_one, ← siteProduct_update_one, siteProduct_mul]
    congr 1
    funext x
    fin_cases x <;> simp
  ext c d
  have hone : (1 : SpinOp (Fin 2) 1) c d = if c 0 = d 0 ∧ c 1 = d 1 then 1 else 0 := by
    simp only [Matrix.one_apply, funext_iff, Fin.forall_fin_two]
  rw [hdot]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, hone,
    vecMulVec_apply, Pi.star_apply, siteProduct_apply, Fin.prod_univ_two, rungSinglet,
    spinMatrix_one_eq_pauli, star_mul', star_inv₀, Complex.star_def, conj_ofReal,
    mul_mul_mul_comm _ _ ((√2 : ℝ) : ℂ)⁻¹, sqrt_two_inv_sq]
  generalize c 0 = a, c 1 = b, d 0 = a', d 1 = b'
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Fin.sum_univ_three, PhysicsMath.Mathematics.pauliSigma] <;> ring_nf <;>
    simp only [I_sq] <;> norm_num

/-- **The unit has a simple ground state**, the singlet of energy `0`, and a gap `J'`. -/
theorem isGroundStateWithGap_rungTerm (J' : ℝ) :
    IsGroundStateWithGap (rungTerm J') 0 J' rungSinglet := by
  have h : ∀ v, rungTerm J' *ᵥ v = (J' : ℂ) • (v - (star rungSinglet ⬝ᵥ v) • rungSinglet) := by
    intro v
    rw [rungTerm, spinDot_add_eq, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul]
  refine ⟨star_singlet_dotProduct, ?_, fun v hv => ?_⟩
  · rw [h, star_singlet_dotProduct, one_smul, sub_self, smul_zero, ofReal_zero, zero_smul]
  · rw [h, hv, zero_smul, sub_zero, zero_add, dotProduct_smul, smul_eq_mul, re_ofReal_mul]

/-- The square of a component of a spin ½ is `¼`. -/
private theorem spin_half_mul_self {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (x : Λ) (a : Fin 3) :
    spin 1 x a * spin 1 x a = (4⁻¹ : ℂ) • 1 := by
  have h : spinMatrix 1 a * spinMatrix 1 a = (4⁻¹ : ℂ) • 1 := by
    rw [spinMatrix_one_eq_pauli, smul_mul_smul_comm, PhysicsMath.Mathematics.pauliSigma_mul_self]
    congr 1
    norm_num
  rw [spin, ← map_mul, h, map_smul, map_one]

/-- The product of components of two spins ½ on two units has a norm of at most `¼`. -/
theorem norm_spin_kronecker_le {σ : Type*} [Fintype σ] [DecidableEq σ] (s t : σ) (a b : Fin 3) :
    ‖spin 1 s a ⊗ₖ spin 1 t b‖ ≤ 1 / 4 := by
  set M := spin 1 s a ⊗ₖ spin 1 t b with hM
  have hH : star M = M := by
    rw [hM, star_eq_conjTranspose, conjTranspose_kronecker, (isHermitian_spin 1 s a).eq,
      (isHermitian_spin 1 t b).eq]
  have hsq : M * M = (16⁻¹ : ℂ) • 1 := by
    rw [hM, ← mul_kronecker_mul, spin_half_mul_self, spin_half_mul_self, smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul]
    congr 1
    norm_num
  have h := CStarRing.norm_star_mul_self (x := M)
  rw [hH, hsq, norm_smul, norm_one, mul_one] at h
  have h16 : ‖(16⁻¹ : ℂ)‖ = 1 / 16 := by
    rw [norm_inv, Complex.norm_ofNat, one_div]
  rw [h16] at h
  nlinarith [norm_nonneg M]

/-! ### Chains of rungs -/

variable {L : ℕ} [NeZero L]

/-- The sites `ℤ/2L × {0, 1}` as `L` pairs of units: the spin `s` of the unit `(j, b)` sits at
`(2j + b, s)`. -/
noncomputable def rungSites : ZMod L × Fin 2 × Fin 2 ≃ ZMod (2 * L) × Fin 2 :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr ringSites (Equiv.refl _))

/-- The spin `s` of the unit `(j, b)` sits at the site `(2j + b, s)`. -/
theorem rungSites_apply (j : ZMod L) (b s : Fin 2) :
    rungSites (j, b, s) = (ringSites (j, b), s) := rfl

/-- A sum over the sites is a sum over the rungs. -/
theorem sum_rungSites {M : Type*} [AddCommMonoid M] (F : ZMod (2 * L) × Fin 2 → M) :
    ∑ x, F x = ∑ j : ZMod L, ∑ s, F (ringSites (j, 0), s)
      + ∑ j : ZMod L, ∑ s, F (ringSites (j, 1), s) := by
  rw [Fintype.sum_prod_type, sum_ringSites]

/-- The strong bonds `J' (S · S + ¾)` of all units, as a sum over the rungs of the sites. -/
theorem sum_rungSites_rungs (J' : ℝ) :
    (J' : ℂ) • ∑ j : ZMod L, ∑ b : Fin 2,
        (spinDot 1 (rungSites (j, b, 0)) (rungSites (j, b, 1)) + (3 / 4 : ℂ) • 1)
      = (J' : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 0) (x, 1)
        + ((J' * (3 / 2 * L) : ℝ) : ℂ) • 1 := by
  have hconst : (J' : ℂ) • ∑ _j : ZMod L, ∑ _b : Fin 2,
        (3 / 4 : ℂ) • (1 : SpinOp (ZMod (2 * L) × Fin 2) 1)
      = ((J' * (3 / 2 * L) : ℝ) : ℂ) • 1 := by
    simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 1
    push_cast
    ring
  have h := sum_ringSites (L := L) fun x => spinDot 1 (x, (0 : Fin 2)) (x, 1)
  refine Eq.trans ?_ (congrArg
    (fun S => (J' : ℂ) • S + ((J' * (3 / 2 * L) : ℝ) : ℂ) • 1) h.symm)
  rw [← hconst, ← smul_add]
  simp only [rungSites_apply, Fin.sum_univ_two (f := fun b : Fin 2 => _ + _),
    Fin.sum_univ_two (f := fun _ : Fin 2 => _), sum_add_distrib]
  congr 1
  abel

/-- The mirror image of a rung is a rung, whether or not the two spins are exchanged. -/
theorem mirror_rungTerm (π : Equiv.Perm (Fin 2)) (J' : ℝ) :
    mirror (unitReversal 1 π) (rungTerm J') = rungTerm J' := by
  have h : mirror (unitReversal 1 π) (spinDot 1 0 1) = spinDot 1 0 1 := by
    have h1 : spinDot 1 (π 0) (π 1) = spinDot 1 (0 : Fin 2) 1 := by
      have h2 : ∀ x y : Fin 2, x ≠ y → spinDot 1 x y = spinDot 1 0 1 := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl hxy
          | rfl
          | exact spinDot_comm 1 _ _
      exact h2 _ _ (π.injective.ne zero_ne_one)
    conv_rhs => rw [← h1]
    rw [spinDot, spinDot, map_sum]
    exact sum_congr rfl fun a _ => by
      rw [map_mul, mirror_unitReversal_spin, mirror_unitReversal_spin, neg_mul_neg]
  have h34 : mirror (unitReversal 1 π) ((3 / 4 : ℂ) • 1) = (3 / 4 : ℂ) • 1 := by
    rw [mirror_smul, map_one, map_div₀, map_ofNat, map_ofNat]
  rw [rungTerm, mirror_smul, conj_ofReal, map_add, h, h34]

/-- **The Hamiltonian of a chain of rungs on the sites**: the rungs `J' (S · S + ¾)` and the
antiferromagnetic bonds `J S · S` between neighbouring units. -/
theorem rungBonds_hamiltonian_submatrix (J' : ℝ) (π : Equiv.Perm (Fin 2)) (Se So : Finset (Fin 2))
    {J : ℝ} (hJ : 0 ≤ J) :
    ((spinBonds 1 (rungTerm J') (isHermitian_rungTerm J') π Se So J).hamiltonian L).submatrix
        (pairConfig 1 rungSites) (pairConfig 1 rungSites)
      = (J' : ℂ) • ∑ j : ZMod L, ∑ b : Fin 2,
          (spinDot 1 (rungSites (j, b, 0)) (rungSites (j, b, 1)) + (3 / 4 : ℂ) • 1)
        + (J : ℂ) • ∑ j : ZMod L, ∑ s ∈ Se,
            spinDot 1 (rungSites (j, 0, s)) (rungSites (j, 1, π s))
        + (J : ℂ) • ∑ j : ZMod L, ∑ s ∈ So,
            spinDot 1 (rungSites (j + 1, 0, s)) (rungSites (j, 1, π s)) := by
  rw [spinBonds_hamiltonian_submatrix 1 _ _ _ _ _ hJ]
  congr 2
  set f : ZMod L × Fin 2 × Fin 2 ≃ ZMod (2 * L) × Fin 2 := rungSites with hf
  -- the term of one rung, on the sites
  have hbond : ∀ (j : ZMod L) (a : Fin 3),
      (onSite (Q := fun _ => (Config fun _ : Fin 2 => Fin (1 + 1))
            × Config fun _ : Fin 2 => Fin (1 + 1)) j
          ((spin 1 0 a * spin 1 1 a) ⊗ₖ 1)).submatrix (pairConfig 1 f) (pairConfig 1 f)
        = spin 1 (f (j, 0, 0)) a * spin 1 (f (j, 0, 1)) a
      ∧ (onSite (Q := fun _ => (Config fun _ : Fin 2 => Fin (1 + 1))
            × Config fun _ : Fin 2 => Fin (1 + 1)) j
          (1 ⊗ₖ (spin 1 0 a * spin 1 1 a))).submatrix (pairConfig 1 f) (pairConfig 1 f)
        = spin 1 (f (j, 1, 0)) a * spin 1 (f (j, 1, 1)) a := by
    intro j a
    have h1 : (spin 1 (0 : Fin 2) a * spin 1 1 a) ⊗ₖ (1 : SpinOp (Fin 2) 1)
        = (spin 1 0 a ⊗ₖ 1) * (spin 1 1 a ⊗ₖ 1) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have h2 : (1 : SpinOp (Fin 2) 1) ⊗ₖ (spin 1 (0 : Fin 2) a * spin 1 1 a)
        = (1 ⊗ₖ spin 1 0 a) * (1 ⊗ₖ spin 1 1 a) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    constructor
    · rw [h1, map_mul, ← submatrix_mul_equiv _ _ _ (pairConfig 1 f),
        onSite_left_submatrix_pairConfig, onSite_left_submatrix_pairConfig]
    · rw [h2, map_mul, ← submatrix_mul_equiv _ _ _ (pairConfig 1 f),
        onSite_right_submatrix_pairConfig, onSite_right_submatrix_pairConfig]
  -- the sum of the two terms of a pair of units
  set e := pairConfig 1 f with he
  set T : Op (fun _ : ZMod L => (Config fun _ : Fin 2 => Fin (1 + 1))
        × Config fun _ : Fin 2 => Fin (1 + 1)) →ₗ[ℂ] SpinOp (ZMod (2 * L) × Fin 2) 1 :=
    { toFun := fun M => M.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } with hT
  change T (∑ j, onSite j _) = _
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hpair : (spinBonds 1 (rungTerm J') (isHermitian_rungTerm J') π Se So J).pairOnSite
      = (J' : ℂ) • ((∑ a, (spin 1 0 a * spin 1 1 a) ⊗ₖ (1 : SpinOp (Fin 2) 1)
          + (3 / 4 : ℂ) • 1) + (∑ a, (1 : SpinOp (Fin 2) 1) ⊗ₖ (spin 1 0 a * spin 1 1 a)
          + (3 / 4 : ℂ) • 1)) := by
    change rungTerm J' ⊗ₖ (1 : SpinOp (Fin 2) 1)
      + (1 : SpinOp (Fin 2) 1) ⊗ₖ mirror (unitReversal 1 π) (rungTerm J') = _
    rw [mirror_rungTerm, rungTerm, smul_kronecker, kronecker_smul, ← smul_add, add_kronecker,
      kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one, spinDot]
    congr 3
    · ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, sum_mul]
    · ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, mul_sum]
  have h1 : ∀ M, T (onSite j M) = (onSite j M).submatrix e e := fun _ => rfl
  rw [hpair, map_smul, map_smul, Fin.sum_univ_two]
  congr 1
  simp only [map_add, map_sum, map_smul, map_one, h1, (hbond _ _).1, (hbond _ _).2, spinDot]
  have h2 : T 1 = 1 := submatrix_one_equiv e
  rw [h2]

/-- **A gap for weakly coupled rungs**: if at most `m` spins of a unit have a bond of either kind
and `J · 3m/4 ≤ J' / (3200 log 4800)`, every ring of `2L ≥ 4` units has a unique ground state and
a gap of at least `J' log 19 / log 4800`. -/
theorem exists_isGroundStateWithGap_rungBonds {J' J : ℝ} (hJ' : 0 < J') (hJ : 0 ≤ J)
    (π : Equiv.Perm (Fin 2)) {Se So : Finset (Fin 2)} {m : ℕ} (he : Se.card ≤ m)
    (ho : So.card ≤ m) (hweak : J * (3 * m / 4) ≤ J' / (3200 * Real.log 4800)) (hL : 2 ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap
      (((spinBonds 1 (rungTerm J') (isHermitian_rungTerm J') π Se So J).hamiltonian L).submatrix
        (pairConfig 1 rungSites) (pairConfig 1 rungSites))
      E₀ (J' * Real.log 19 / Real.log 4800) ψ := by
  set B := spinBonds 1 (rungTerm J') (isHermitian_rungTerm J') π Se So J with hB
  have hbond : ∀ S : Finset (Fin 2), S.card ≤ m →
      ‖-((J : ℂ) • ∑ s ∈ S, ∑ a, spin 1 s a ⊗ₖ spin 1 (π s) a)‖ ≤ J * (3 * m / 4) := by
    intro S hS
    rw [norm_neg, norm_smul, norm_real, Real.norm_of_nonneg hJ]
    refine mul_le_mul_of_nonneg_left ?_ hJ
    have h1 : ∀ s : Fin 2, ‖∑ a, spin 1 s a ⊗ₖ spin 1 (π s) a‖ ≤ 3 / 4 := fun s => by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ =>
        norm_spin_kronecker_le s (π s) a a).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin]
      norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => h1 s).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) ≤ m := Nat.cast_le.2 hS
    linarith
  have hcard : ((Fintype.card (Config fun _ : Fin 2 => Fin (1 + 1)) - 1 : ℕ) : ℝ) = 3 := by
    norm_num [Fintype.card_fun]
  have h4800 : (1600 : ℝ) * 3 = 4800 := by norm_num
  obtain ⟨E₀, ψ, h⟩ := B.exists_isGroundStateWithGap_of_coupling_le
    (isGroundStateWithGap_rungTerm J') hJ' (by norm_num [Fintype.card_fun])
    (v := J * (3 * m / 4))
    (hB ▸ (spinBonds_evenBond 1 _ _ π Se So hJ).symm ▸ hbond Se he)
    (hB ▸ (spinBonds_oddBond 1 _ _ π Se So hJ).symm ▸ hbond So ho)
    (by rwa [hcard, h4800]) L hL
  rw [hcard, h4800] at h
  exact ⟨E₀, _, h.submatrix _⟩

end PhysicsMath.CondensedMatter.QuantumSpins
