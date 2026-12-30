module

public import PhysicsMath.CondensedMatter.QuantumSpins.WeaklyCoupled.Examples.Rung

/-!
# The Ising ring in a strong transverse field, by the finite size criterion

The ring `H = -J ∑_x σᶻ_x σᶻ_(x+1) - h ∑_x σˣ_x` of `2L` spins, `σ = 2S`. The units are single
spins, mirrored by complex conjugation in the basis of `σᶻ`, and `J σᶻ σᶻ' = A ⊗ Â` with
`A = √J σᶻ`.

**If `0 ≤ J ≤ h / (1600 log 1600)`, every ring of `2L ≥ 4` spins has a unique ground state and a
gap of at least `2h log 19 / log 1600`.** The exact gap of the ring tends to `2 (h - J)`
(`QuantumPhaseTransitions/RingEnergies`), so this is far from optimal, and consistent with it.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `transverseIsingRing J h`

## Main results
- `transverseIsingRing_gap`

## Not covered
The formal comparison with the free fermion solution, which describes the ring in another basis.

## References
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
open scoped Kronecker ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-- The Ising ring of `N` spins ½ in a transverse field,
`-J ∑ σᶻ_x σᶻ_(x+1) - h ∑ σˣ_x` with `σ = 2S`. -/
noncomputable def transverseIsingRing (J h : ℝ) {N : ℕ} [NeZero N] : SpinOp (ZMod N) 1 :=
  -((4 * J : ℝ) : ℂ) • ∑ x : ZMod N, spin 1 x 2 * spin 1 (x + 1) 2
    - ((2 * h : ℝ) : ℂ) • ∑ x : ZMod N, spin 1 x 0

/-- The term `h (1 - σˣ)` of one spin. -/
private noncomputable def fieldTerm (h : ℝ) : SpinOp Unit 1 :=
  (h : ℂ) • (1 - (2 : ℂ) • spin 1 () 0)

private theorem isHermitian_fieldTerm (h : ℝ) : (fieldTerm h).IsHermitian := by
  refine (isHermitian_one.sub ((isHermitian_spin 1 () 0).smul ?_)).smul (conj_ofReal h)
  rw [isSelfAdjoint_iff, star_ofNat]

/-- The chain of single spins with the operators `A = C = √J σᶻ`. -/
private noncomputable def isingBonds (J h : ℝ) :
    ReflectionBonds (Config fun _ : Unit => Fin (1 + 1)) Unit Unit where
  D := fieldTerm h
  A _ := ((2 * √J : ℝ) : ℂ) • spin 1 () 2
  C _ := ((2 * √J : ℝ) : ℂ) • spin 1 () 2
  U := 1
  isHermitian_D := isHermitian_fieldTerm h
  isHermitian_A _ := (isHermitian_spin 1 () 2).smul (conj_ofReal _)
  isHermitian_C _ := (isHermitian_spin 1 () 2).smul (conj_ofReal _)

/-- `σˣ` and `σᶻ` are real matrices. -/
private theorem mirror_one_spin (a : Fin 3) (ha : a ≠ 1) :
    mirror 1 (spin 1 () a) = spin 1 () a := by
  have h : (spinMatrix 1 a).map (starRingEnd ℂ) = spinMatrix 1 a := by
    rw [HubbardModel.spinMatrix_one_eq_pauli]
    ext i j
    fin_cases a <;> first
      | exact absurd rfl ha
      | (fin_cases i <;> fin_cases j <;> simp [pauliSigma, map_ofNat])
  rw [mirror_apply, OneMemClass.coe_one, Matrix.one_mul, star_one, Matrix.mul_one]
  ext c d
  simp only [map_apply, spin, onSite_apply, apply_ite (starRingEnd ℂ), map_zero]
  split_ifs
  · exact congrFun (congrFun h _) _
  · rfl

private theorem mirror_fieldTerm (h : ℝ) : mirror 1 (fieldTerm h) = fieldTerm h := by
  rw [fieldTerm, mirror_smul, conj_ofReal, map_sub, map_one, mirror_smul, map_ofNat,
    mirror_one_spin 0 (by decide)]

/-- The ground state `|→⟩` of one spin in the field. -/
private noncomputable def rightState : (Config fun _ : Unit => Fin (1 + 1)) → ℂ :=
  fun _ => ((√2 : ℝ) : ℂ)⁻¹

private theorem isGroundStateWithGap_fieldTerm (h : ℝ) :
    IsGroundStateWithGap (fieldTerm h) 0 (2 * h) rightState := by
  have hsq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  have hstar : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, conj_ofReal]
  let e : (Config fun _ : Unit => Fin (1 + 1)) ≃ Fin 2 := Equiv.funUnique Unit (Fin 2)
  have hnorm : star rightState ⬝ᵥ rightState = 1 := by
    simp only [dotProduct, rightState, Pi.star_apply, hstar, hsq, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, pow_one]
    norm_num
  have hD : fieldTerm h
      = ((2 * h : ℝ) : ℂ) • (1 - vecMulVec rightState (star rightState)) := by
    have hx : ∀ c d, spin 1 () 0 c d = (2⁻¹ : ℂ) * pauliSigma 0 (c ()) (d ()) := fun c d => by
      rw [spin, onSite_apply, ite_eq_left fun y hy => absurd rfl hy,
        HubbardModel.spinMatrix_one_eq_pauli, Matrix.smul_apply, smul_eq_mul]
    ext c d
    have h1 : (1 : SpinOp Unit 1) c d = if e c = e d then 1 else 0 := by
      simp only [Matrix.one_apply, e.apply_eq_iff_eq]
    have hc : c () = e c := rfl
    have hd : d () = e d := rfl
    simp only [fieldTerm, Matrix.smul_apply, Matrix.sub_apply, hx, h1, vecMulVec_apply,
      Pi.star_apply, rightState, hstar, hsq, hc, hd, smul_eq_mul]
    generalize e c = a, e d = b
    fin_cases a <;> fin_cases b <;> simp [pauliSigma] <;> ring
  have happ : ∀ v, fieldTerm h *ᵥ v
      = ((2 * h : ℝ) : ℂ) • (v - (star rightState ⬝ᵥ v) • rightState) := fun v => by
    rw [hD, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  refine ⟨hnorm, ?_, fun v hv => ?_⟩
  · rw [happ, hnorm, one_smul, sub_self, smul_zero, ofReal_zero, zero_smul]
  · rw [happ, hv, zero_smul, sub_zero, zero_add, dotProduct_smul, smul_eq_mul, re_ofReal_mul]

private theorem bond_eq {J : ℝ} (hJ : 0 ≤ J) :
    (((2 * √J : ℝ) : ℂ) • spin 1 () 2) ⊗ₖ mirror 1 (((2 * √J : ℝ) : ℂ) • spin 1 () 2)
      = ((4 * J : ℝ) : ℂ) • (spin 1 () 2 ⊗ₖ spin 1 () 2) := by
  rw [mirror_smul, conj_ofReal, mirror_one_spin 2 (by decide), smul_kronecker, kronecker_smul,
    smul_smul, ← ofReal_mul, mul_mul_mul_comm, Real.mul_self_sqrt hJ]
  norm_num

variable {L : ℕ} [NeZero L]

/-- The chain of units is the Ising ring, up to the constant `2 L h`. -/
private theorem isingBonds_hamiltonian_submatrix {J : ℝ} (hJ : 0 ≤ J) (h : ℝ) :
    ((isingBonds J h).hamiltonian L).submatrix (pairConfig 1 ringUnitSites)
        (pairConfig 1 ringUnitSites)
      = transverseIsingRing J h (N := 2 * L) + ((2 * L * h : ℝ) : ℂ) • 1 := by
  set f : ZMod L × Fin 2 × Unit ≃ ZMod (2 * L) := ringUnitSites with hf
  have hl : ∀ j : ZMod L, f (j, 0, ()) = ringSites (j, 0) := fun _ => rfl
  have hr : ∀ j : ZMod L, f (j, 1, ()) = ringSites (j, 1) := fun _ => rfl
  set T : ∀ g : ZMod L × Fin 2 × Unit ≃ ZMod (2 * L),
      Op (fun _ : ZMod L => (Config fun _ : Unit => Fin (1 + 1))
        × Config fun _ : Unit => Fin (1 + 1)) →ₗ[ℂ] SpinOp (ZMod (2 * L)) 1 := fun g =>
    { toFun := fun M => M.submatrix (pairConfig 1 g) (pairConfig 1 g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } with hT
  have hT1 : ∀ g, T g 1 = 1 := fun g => submatrix_one_equiv (pairConfig 1 g)
  have hleft : ∀ g j a, T g (onSite j (spin 1 () a ⊗ₖ 1)) = spin 1 (g (j, 0, ())) a :=
    fun g j a => onSite_left_submatrix_pairConfig 1 g j () a
  have hright : ∀ g j a, T g (onSite j (1 ⊗ₖ spin 1 () a)) = spin 1 (g (j, 1, ())) a :=
    fun g j a => onSite_right_submatrix_pairConfig 1 g j () a
  have hbond : ∀ g j, T g (onSite j (spin 1 () 2 ⊗ₖ spin 1 () 2))
      = spin 1 (g (j, 0, ())) 2 * spin 1 (g (j, 1, ())) 2 := by
    intro g j
    have e : spin 1 () 2 ⊗ₖ spin 1 () 2 = (spin 1 () 2 ⊗ₖ 1) * (1 ⊗ₖ spin 1 () 2) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e, map_mul, ← hleft, ← hright]
    exact (submatrix_mul_equiv _ _ _ (pairConfig 1 g) _).symm
  -- the field
  have hsite : (isingBonds J h).pairOnSite
      = (h : ℂ) • (1 - (2 : ℂ) • (spin 1 () 0 ⊗ₖ 1))
        + (h : ℂ) • (1 - (2 : ℂ) • (1 ⊗ₖ spin 1 () 0)) := by
    change fieldTerm h ⊗ₖ (1 : SpinOp Unit 1) + (1 : SpinOp Unit 1) ⊗ₖ mirror 1 (fieldTerm h) = _
    rw [mirror_fieldTerm]
    ext p q
    simp only [fieldTerm, Matrix.add_apply, kroneckerMap_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, ← one_kronecker_one]
    ring
  have hfield : T f (∑ j, onSite j (isingBonds J h).pairOnSite)
      = ((2 * L * h : ℝ) : ℂ) • 1 - ((2 * h : ℝ) : ℂ) • ∑ x : ZMod (2 * L), spin 1 x 0 := by
    have h1 : ∀ j : ZMod L, T f (onSite j (isingBonds J h).pairOnSite)
        = ((2 * h : ℝ) : ℂ) • 1
          - ((2 * h : ℝ) : ℂ) • (spin 1 (f (j, 0, ())) 0 + spin 1 (f (j, 1, ())) 0) := by
      intro j
      rw [hsite]
      simp only [map_add, map_smul, map_sub, map_one, hT1, hleft, hright]
      push_cast
      module
    rw [map_sum]
    simp only [h1, hl, hr]
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, ← smul_sum, sum_add_distrib,
      ← sum_ringSites (fun x => spin 1 x 0), ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    push_cast
    ring
  have heven : (isingBonds J h).evenBond = ((4 * J : ℝ) : ℂ) • (spin 1 () 2 ⊗ₖ spin 1 () 2) := by
    rw [ReflectionBonds.evenBond, Fintype.sum_unique]
    exact bond_eq hJ
  have hodd : (isingBonds J h).oddBond = ((4 * J : ℝ) : ℂ) • (spin 1 () 2 ⊗ₖ spin 1 () 2) := by
    rw [ReflectionBonds.oddBond, Fintype.sum_unique]
    exact bond_eq hJ
  set g : ZMod L × Fin 2 × Unit ≃ ZMod (2 * L) := shiftSites.trans f with hg
  have hshift : ∀ M : Op (fun _ : ZMod L => (Config fun _ : Unit => Fin (1 + 1))
        × Config fun _ : Unit => Fin (1 + 1)),
      T f (M.submatrix ReflectionBonds.oddPairs ReflectionBonds.oddPairs) = T g M := by
    intro M
    have e := pairConfig_trans_oddPairs 1 f
    change (M.submatrix _ _).submatrix _ _ = M.submatrix (pairConfig 1 g) (pairConfig 1 g)
    rw [submatrix_submatrix, hg, ← e]
    rfl
  have hbonds : T f (∑ j, onSite j (isingBonds J h).evenBond)
        + T g (∑ j, onSite j (isingBonds J h).oddBond)
      = ((4 * J : ℝ) : ℂ) • ∑ x : ZMod (2 * L), spin 1 x 2 * spin 1 (x + 1) 2 := by
    have hgl : ∀ j : ZMod L, g (j, 0, ()) = ringSites (j + 1, 0) := fun _ => rfl
    have hgr : ∀ j : ZMod L, g (j, 1, ()) = ringSites (j, 1) := fun _ => rfl
    have hsum := sum_ringSites (L := L) fun x => spin 1 x 2 * spin 1 (x + 1) 2
    have h1 : ∀ j : ZMod L, spin 1 (ringSites (j, 1)) 2 * spin 1 (ringSites (j, 1) + 1) 2
        = spin 1 (ringSites (j + 1, 0)) 2 * spin 1 (ringSites (j, 1)) 2 := fun j => by
      have hne : ringSites (j + 1, 0) ≠ ringSites (j, 1) := fun he =>
        zero_ne_one (congrArg Prod.snd (ringSites.injective he))
      rw [ringSites_add_one_right, (spin_commute 1 hne 2 2).eq]
    simp only [ringSites_add_one_left, h1] at hsum
    rw [heven, hodd]
    simp only [map_sum, map_smul, hbond, hl, hr, hgl, hgr]
    rw [hsum, smul_add, smul_sum, smul_sum]
  have key : T f ((isingBonds J h).hamiltonian L)
      = transverseIsingRing J h (N := 2 * L) + ((2 * L * h : ℝ) : ℂ) • 1 := by
    rw [ReflectionBonds.hamiltonian, map_sub, map_sub, hshift, hfield, sub_sub, hbonds,
      transverseIsingRing, neg_smul]
    abel
  exact key

/-- **The Ising ring in a strong field has a gap**: for `0 ≤ J ≤ h / (1600 log 1600)` every ring
of `2L ≥ 4` spins has a unique ground state and a gap of at least `2h log 19 / log 1600`. -/
theorem transverseIsingRing_gap {J h : ℝ} (hh : 0 < h) (hJ : 0 ≤ J)
    (hweak : J ≤ h / (1600 * Real.log 1600)) (hL : 2 ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap (transverseIsingRing J h (N := 2 * L)) E₀
      (2 * h * Real.log 19 / Real.log 1600) ψ := by
  have hcard : Fintype.card (Config fun _ : Unit => Fin (1 + 1)) = 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, pow_one]
  have hnorm : ‖((4 * J : ℝ) : ℂ) • (spin 1 () 2 ⊗ₖ spin 1 () 2)‖ ≤ J := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (norm_spin_kronecker_le () () 2 2)
      (show 0 ≤ 4 * J by positivity)
    linarith
  have hv : J ≤ 2 * h / (3200 * Real.log (1600 * ((2 - 1 : ℕ) : ℝ))) := by
    have e : 2 * h / (3200 * Real.log (1600 * ((2 - 1 : ℕ) : ℝ)))
        = h / (1600 * Real.log 1600) := by
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one,
        show (3200 : ℝ) * Real.log 1600 = 2 * (1600 * Real.log 1600) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    rwa [e]
  have hbond : ∀ _k : Unit, (((2 * √J : ℝ) : ℂ) • spin 1 () 2)
      ⊗ₖ mirror 1 (((2 * √J : ℝ) : ℂ) • spin 1 () 2)
      = ((4 * J : ℝ) : ℂ) • (spin 1 () 2 ⊗ₖ spin 1 () 2) := fun _ => bond_eq hJ
  obtain ⟨E₀, ψ, hg⟩ := (isingBonds J h).exists_isGroundStateWithGap_of_coupling_le
    (isGroundStateWithGap_fieldTerm h) (mul_pos two_pos hh) (by omega) (v := J)
    (by
      rw [ReflectionBonds.evenBond, Fintype.sum_unique]
      exact (congrArg norm (hbond ())).trans_le hnorm)
    (by
      rw [ReflectionBonds.oddBond, Fintype.sum_unique]
      exact (congrArg norm (hbond ())).trans_le hnorm)
    (by rwa [hcard]) L hL
  rw [hcard, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one] at hg
  have h' := hg.submatrix (pairConfig 1 (ringUnitSites (L := L)))
  rw [isingBonds_hamiltonian_submatrix hJ] at h'
  have h'' := h'.add_smul_one (-(2 * L * h))
  rw [ofReal_neg, neg_smul, add_neg_cancel_right] at h''
  exact ⟨_, _, h''⟩

end PhysicsMath.CondensedMatter.QuantumSpins
