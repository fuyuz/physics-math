module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.Chain

/-!
# Antiferromagnetic bonds between units of spins are reflection positive

Units of spins `n/2`, one spin at every `s ∈ σ`. Time reversal, combined with a permutation `π` of
the spins of a unit, is an antiunitary mirror with `Θ S_s Θ⁻¹ = -S_(π s)`. Hence
`J S_s · S_(π s)' = -J ∑_a S_s^a ⊗ (Θ S_s^a Θ⁻¹)` for `J ≥ 0`: an antiferromagnetic bond between
the spin `s` of a unit and the spin `π s` of its mirror image has the form that the finite size
criterion needs, for every spin.

## Physical assumptions
None beyond the postulates of quantum mechanics. The units and their bonds describe the system.

## Main definitions
- `timeReversalMatrix n`: the unitary `U` of time reversal `v ↦ U v̄` of one spin
- `unitReversal n π`: the mirror of a unit
- `spinBonds n D π Se So J`: chain of units with the on-site term `D` and antiferromagnetic bonds
- `pairConfig n f`: the states of the sites `Λ` as states of the pairs of units

## Main results
- `mirror_timeReversal_spinMatrix`, `mirror_unitReversal_spin`
- `hamiltonian_submatrix_pairConfig`, `onSite_kronecker_submatrix_pairConfig`: any chain of such
  units on the sites
- `spinBonds_hamiltonian_submatrix`: the Hamiltonian as a sum of spin operators on the sites

## References
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Complex PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.QuantumMechanics.AngularMomentum
open scoped Kronecker ComplexConjugate

variable (n : ℕ)

/-! ### Time reversal of one spin -/

/-- The unitary `U` of time reversal `v ↦ U v̄`: the state `k` goes to `n - k`, with the sign
`(-1)^k`. -/
def timeReversalMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k l => if l = k.rev then (-1) ^ (k : ℕ) else 0

private theorem timeReversal_conj_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (k l : Fin (n + 1)) :
    (timeReversalMatrix n * M * star (timeReversalMatrix n)) k l
      = (-1) ^ (k : ℕ) * (-1) ^ (l : ℕ) * M k.rev l.rev := by
  simp only [Matrix.mul_apply, timeReversalMatrix, of_apply, star_apply, apply_ite star,
    star_pow, star_neg, star_one, star_zero, mul_ite, ite_mul, zero_mul, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- `U` is unitary. -/
theorem timeReversalMatrix_mem_unitaryGroup :
    timeReversalMatrix n ∈ unitaryGroup (Fin (n + 1)) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h := timeReversal_conj_apply n 1
  rw [Matrix.mul_one] at h
  ext k l
  rw [h]
  rcases eq_or_ne k l with rfl | hkl
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, ← mul_pow, neg_one_mul, neg_neg,
      one_pow]
  · rw [Matrix.one_apply_ne hkl, Matrix.one_apply_ne (fun he => hkl (Fin.rev_injective he)),
      mul_zero]

/-- The unitary of time reversal of one spin. -/
def timeReversal : unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨timeReversalMatrix n, timeReversalMatrix_mem_unitaryGroup n⟩

private theorem mirror_raiseMatrix :
    mirror (timeReversal n) (raiseMatrix 1 n) = -star (raiseMatrix 1 n) := by
  ext k l
  rw [mirror_apply]
  refine (timeReversal_conj_apply n _ k l).trans ?_
  have hk := k.isLt
  have hl := l.isLt
  rw [map_apply, Matrix.neg_apply, star_apply]
  by_cases h : (l : ℕ) + 1 = k
  · have h' : (k.rev : ℕ) + 1 = l.rev := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    have hsign : (-1 : ℂ) ^ (k : ℕ) * (-1) ^ (l : ℕ) = -1 := by
      rw [← h, pow_succ, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hval : ((l.rev : ℕ) : ℝ) * (n + 1 - ((l.rev : ℕ) : ℝ))
        = ((k : ℕ) : ℝ) * (n + 1 - ((k : ℕ) : ℝ)) := by
      have e : (l.rev : ℕ) = n - l := by
        rw [Fin.val_rev]
        omega
      rw [e, Nat.cast_sub (by omega), ← h]
      push_cast
      ring
    simp only [raiseMatrix, h, h', ite_true, hsign, one_mul, hval]
    rw [Complex.conj_ofReal, neg_one_mul, Complex.star_def, Complex.conj_ofReal]
  · have h' : ¬(k.rev : ℕ) + 1 = l.rev := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    simp only [raiseMatrix, h, h', ite_false, map_zero, mul_zero, star_zero, neg_zero]

/-- **Time reversal reverses spins**: `Θ S^a Θ⁻¹ = -S^a`. -/
theorem mirror_timeReversal_spinMatrix (a : Fin 3) :
    mirror (timeReversal n) (spinMatrix n a) = -spinMatrix n a := by
  have hstar : ∀ X, mirror (timeReversal n) (star X) = star (mirror (timeReversal n) X) := by
    intro X
    have h : (star X).map (starRingEnd ℂ) = star (X.map (starRingEnd ℂ)) := by
      ext i j
      simp
    rw [mirror_apply, mirror_apply, h]
    simp only [star_mul, star_star, Matrix.mul_assoc]
  set R := raiseMatrix 1 n with hR
  have hR1 : mirror (timeReversal n) R = -star R := mirror_raiseMatrix n
  have hR2 : mirror (timeReversal n) (star R) = -R := by
    rw [hstar, hR1, star_neg, star_star]
  have h1 : spinMatrix n 0 + I • spinMatrix n 1 = R := spinMatrix_raise n
  have h2 : spinMatrix n 0 - I • spinMatrix n 1 = star R := spinMatrix_lower n
  fin_cases a
  · have e : spinMatrix n 0 = (2⁻¹ : ℂ) • (R + star R) := by
      rw [← h2, ← h1]
      module
    change mirror (timeReversal n) (spinMatrix n 0) = -spinMatrix n 0
    rw [e, mirror_smul, map_add, hR1, hR2, map_inv₀, map_ofNat]
    module
  · have e : spinMatrix n 1 = (-(I * 2⁻¹)) • (R - star R) := by
      rw [← h2, ← h1, show spinMatrix n 0 + I • spinMatrix n 1
        - (spinMatrix n 0 - I • spinMatrix n 1) = (2 * I) • spinMatrix n 1 by module,
        smul_smul, show -(I * 2⁻¹) * (2 * I) = 1 by
          linear_combination (-1 : ℂ) * I_mul_I, one_smul]
    change mirror (timeReversal n) (spinMatrix n 1) = -spinMatrix n 1
    rw [e, mirror_smul, map_sub, hR1, hR2, map_neg, map_mul, map_inv₀, map_ofNat, conj_I]
    module
  · change mirror (timeReversal n) (spinMatrix n 2) = -spinMatrix n 2
    ext k l
    rw [mirror_apply]
    refine (timeReversal_conj_apply n _ k l).trans ?_
    rw [map_apply, Matrix.neg_apply, spinMatrix_two, diagonal_apply, diagonal_apply]
    rcases eq_or_ne k l with rfl | hkl
    · rw [ite_eq_left rfl, ite_eq_left rfl, conj_ofReal, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul, ← ofReal_neg]
      congr 1
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [ite_eq_right (fun he => hkl (Fin.rev_injective he)), ite_eq_right hkl, map_zero,
        mul_zero, neg_zero]

/-! ### The mirror of a unit -/

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The permutation matrix of the states of a unit that moves the spin `s` to `π s`. -/
def permStates (π : Equiv.Perm σ) : SpinOp σ n :=
  (Equiv.arrowCongr π.symm (Equiv.refl (Fin (n + 1)))).toPEquiv.toMatrix

/-- Conjugation with `permStates` renames the spins. -/
theorem permStates_conj (π : Equiv.Perm σ) (M : SpinOp σ n) :
    permStates n π * M * star (permStates n π)
      = M.submatrix (fun c => c ∘ π) fun c => c ∘ π := by
  have h : star (permStates n π)
      = (Equiv.arrowCongr π.symm (Equiv.refl (Fin (n + 1)))).symm.toPEquiv.toMatrix := by
    rw [permStates, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm, star_eq_conjTranspose]
    ext i j
    simp only [conjTranspose_apply, transpose_apply, PEquiv.toMatrix_apply, apply_ite star,
      star_one, star_zero]
  rw [h, permStates, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_submatrix]
  rfl

/-- The **mirror of a unit**: time reversal of all spins, followed by the permutation `π` of the
spins. -/
noncomputable def unitReversal (π : Equiv.Perm σ) :
    unitaryGroup (Config fun _ : σ => Fin (n + 1)) ℂ := by
  refine ⟨permStates n π * siteProduct fun _ => timeReversalMatrix n, ?_⟩
  have hV : (siteProduct fun _ : σ => timeReversalMatrix n)
      * star (siteProduct fun _ : σ => timeReversalMatrix n) = 1 := by
    have h : star (siteProduct fun _ : σ => timeReversalMatrix n)
        = siteProduct fun _ : σ => star (timeReversalMatrix n) := by
      ext a b
      simp only [star_apply, siteProduct_apply, star_prod]
    rw [h, siteProduct_mul,
      mem_unitaryGroup_iff.1 (timeReversalMatrix_mem_unitaryGroup n), siteProduct_one]
  rw [mem_unitaryGroup_iff, star_mul, mul_assoc, ← mul_assoc (siteProduct _), hV, one_mul]
  have h := permStates_conj n π 1
  rw [mul_one] at h
  rw [h]
  exact submatrix_one _ (Function.Surjective.injective_comp_right π.surjective)

/-- The mirror of a unit moves the spin `s` to `π s` and reverses it. -/
theorem mirror_unitReversal_spin (π : Equiv.Perm σ) (s : σ) (a : Fin 3) :
    mirror (unitReversal n π) (spin n s a) = -spin n (π s) a := by
  -- the conjugation, site by site
  have hmap : (spin n s a).map (starRingEnd ℂ)
      = onSite (Q := fun _ => Fin (n + 1)) s ((spinMatrix n a).map (starRingEnd ℂ)) := by
    ext c d
    simp only [map_apply, spin, onSite_apply, apply_ite (starRingEnd ℂ), map_zero]
  have hV : (siteProduct fun _ : σ => timeReversalMatrix n)
        * (spin n s a).map (starRingEnd ℂ)
        * star (siteProduct fun _ : σ => timeReversalMatrix n) = -spin n s a := by
    have h : star (siteProduct fun _ : σ => timeReversalMatrix n)
        = siteProduct fun _ : σ => star (timeReversalMatrix n) := by
      ext c d
      simp only [star_apply, siteProduct_apply, star_prod]
    have hu : ∀ x : σ, timeReversalMatrix n
          * Function.update (fun _ : σ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) s
            ((spinMatrix n a).map (starRingEnd ℂ)) x * star (timeReversalMatrix n)
        = Function.update (fun _ : σ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) s
            (-spinMatrix n a) x := by
      intro x
      rcases eq_or_ne x s with rfl | hx
      · rw [Function.update_self, Function.update_self]
        exact mirror_timeReversal_spinMatrix n a
      · rw [Function.update_of_ne hx, Function.update_of_ne hx, Matrix.mul_one,
          mem_unitaryGroup_iff.1 (timeReversalMatrix_mem_unitaryGroup n)]
    rw [hmap, h, ← siteProduct_update_one, siteProduct_mul, siteProduct_mul]
    simp only [hu]
    rw [siteProduct_update_one, map_neg, spin]
  have hP : (spin n s a).submatrix (fun c => c ∘ π) (fun c => c ∘ π) = spin n (π s) a := by
    ext c d
    have h : (∀ y, y ≠ s → c (π y) = d (π y)) ↔ ∀ y, y ≠ π s → c y = d y := by
      refine ⟨fun h y hy => ?_, fun h y hy => h _ fun he => hy (π.injective he)⟩
      have := h (π.symm y) fun he => hy (by rw [← he, π.apply_symm_apply])
      rwa [π.apply_symm_apply] at this
    simp only [submatrix_apply, spin, onSite_apply, Function.comp_apply, h]
  rw [mirror_apply]
  change (permStates n π * siteProduct fun _ => timeReversalMatrix n)
    * (spin n s a).map (starRingEnd ℂ)
    * star (permStates n π * siteProduct fun _ => timeReversalMatrix n) = _
  rw [star_mul, ← hP]
  have h := permStates_conj n π (-spin n s a)
  rw [← hV] at h
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h, ← Matrix.mul_assoc, hV]
  rfl

/-! ### The chain -/

/-- The chain of units of spins with the on-site term `D`, the mirror `unitReversal n π`, and
antiferromagnetic bonds of strength `J` between the spin `s` of the unit `(j,0)` and the spin `π s`
of `(j,1)` for `s ∈ Se`, and between the spin `s` of `(j+1,0)` and the spin `π s` of `(j,1)` for
`s ∈ So`. -/
noncomputable def spinBonds (D : SpinOp σ n) (hD : D.IsHermitian) (π : Equiv.Perm σ)
    (Se So : Finset σ) (J : ℝ) :
    ReflectionBonds (Config fun _ : σ => Fin (n + 1)) (Se × Fin 3) (So × Fin 3) where
  D := D
  A p := (√J : ℂ) • spin n p.1.1 p.2
  C p := (√J : ℂ) • spin n p.1.1 p.2
  U := unitReversal n π
  isHermitian_D := hD
  isHermitian_A _ := (isHermitian_spin n _ _).smul (conj_ofReal _)
  isHermitian_C _ := (isHermitian_spin n _ _).smul (conj_ofReal _)

private theorem sum_bond (π : Equiv.Perm σ) (S : Finset σ) {J : ℝ} (hJ : 0 ≤ J) :
    ∑ p : S × Fin 3, ((√J : ℂ) • spin n p.1.1 p.2)
        ⊗ₖ mirror (unitReversal n π) ((√J : ℂ) • spin n p.1.1 p.2)
      = -((J : ℂ) • ∑ s ∈ S, ∑ a, spin n s a ⊗ₖ spin n (π s) a) := by
  have h : ∀ (s : σ) (a : Fin 3), ((√J : ℂ) • spin n s a)
        ⊗ₖ mirror (unitReversal n π) ((√J : ℂ) • spin n s a)
      = -((J : ℂ) • (spin n s a ⊗ₖ spin n (π s) a)) := fun s a => by
    have e : -spin n (π s) a = (-1 : ℂ) • spin n (π s) a := by rw [neg_one_smul]
    rw [mirror_smul, mirror_unitReversal_spin, conj_ofReal, e, smul_kronecker, kronecker_smul,
      kronecker_smul, smul_smul, smul_smul, mul_neg_one, ← ofReal_mul,
      Real.mul_self_sqrt hJ, neg_smul]
  rw [Fintype.sum_prod_type, smul_sum, ← sum_neg_distrib, ← sum_coe_sort S]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => h s a

variable (D : SpinOp σ n) (hD : D.IsHermitian) (π : Equiv.Perm σ) (Se So : Finset σ) {J : ℝ}

/-- The operator of the even bonds. -/
theorem spinBonds_evenBond (hJ : 0 ≤ J) :
    (spinBonds n D hD π Se So J).evenBond
      = -((J : ℂ) • ∑ s ∈ Se, ∑ a, spin n s a ⊗ₖ spin n (π s) a) :=
  sum_bond n π Se hJ

/-- The operator of the odd bonds. -/
theorem spinBonds_oddBond (hJ : 0 ≤ J) :
    (spinBonds n D hD π Se So J).oddBond
      = -((J : ℂ) • ∑ s ∈ So, ∑ a, spin n s a ⊗ₖ spin n (π s) a) :=
  sum_bond n π So hJ

/-! ### The sites -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {L : ℕ} [NeZero L]

/-- If `f (j, b, s)` is the site of the spin `s` of the unit `(j, b)`, a state of the spins on the
sites is a state of the pairs of units. -/
def pairConfig (f : ZMod L × Fin 2 × σ ≃ Λ) :
    Config (fun _ : Λ => Fin (n + 1))
      ≃ (ZMod L → (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) :=
  (Equiv.arrowCongr f.symm (Equiv.refl _)).trans <| (Equiv.curry _ _ _).trans <|
    Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (finTwoArrowEquiv _)

/-- The spin `s` of the unit `(j, 0)` sits at the site `f (j, 0, s)`. -/
theorem onSite_left_submatrix_pairConfig (f : ZMod L × Fin 2 × σ ≃ Λ) (j : ZMod L) (s : σ)
    (a : Fin 3) :
    (onSite (Q := fun _ => (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
        (spin n s a ⊗ₖ 1)).submatrix (pairConfig n f) (pairConfig n f)
      = spin n (f (j, 0, s)) a := by
  ext c d
  have h : (∀ y, y ≠ f (j, 0, s) → c y = d y) ↔
      (∀ j', j' ≠ j → pairConfig n f c j' = pairConfig n f d j')
        ∧ (∀ s', s' ≠ s → c (f (j, 0, s')) = d (f (j, 0, s')))
        ∧ ∀ s', c (f (j, 1, s')) = d (f (j, 1, s')) := by
    constructor
    · intro h
      refine ⟨fun j' hj => ?_, fun s' hs => h _ fun he => hs ?_, fun s' => h _ fun he => ?_⟩
      · refine Prod.ext (funext fun s' => h _ fun he => hj ?_)
          (funext fun s' => h _ fun he => hj ?_) <;>
          exact congrArg Prod.fst (f.injective he)
      · exact congrArg (fun p => p.2.2) (f.injective he)
      · exact one_ne_zero (congrArg (fun p => p.2.1) (f.injective he))
    · rintro ⟨h1, h2, h3⟩ y hy
      obtain ⟨⟨j', b, s'⟩, rfl⟩ := f.surjective y
      rcases eq_or_ne j' j with rfl | hj
      · fin_cases b
        · exact h2 s' fun he => hy (by rw [he]; rfl)
        · exact h3 s'
      · have := h1 j' hj
        fin_cases b
        · exact congrFun (congrArg Prod.fst this) s'
        · exact congrFun (congrArg Prod.snd this) s'
  have h2 : (pairConfig n f c j).2 = (pairConfig n f d j).2
      ↔ ∀ s', c (f (j, 1, s')) = d (f (j, 1, s')) := funext_iff
  have h3 : (∀ s', s' ≠ s → (pairConfig n f c j).1 s' = (pairConfig n f d j).1 s')
      ↔ ∀ s', s' ≠ s → c (f (j, 0, s')) = d (f (j, 0, s')) := Iff.rfl
  simp only [submatrix_apply, spin, onSite_apply, kroneckerMap_apply, Matrix.one_apply, h, h2, h3,
    ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- The spin `s` of the unit `(j, 1)` sits at the site `f (j, 1, s)`. -/
theorem onSite_right_submatrix_pairConfig (f : ZMod L × Fin 2 × σ ≃ Λ) (j : ZMod L) (s : σ)
    (a : Fin 3) :
    (onSite (Q := fun _ => (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
        (1 ⊗ₖ spin n s a)).submatrix (pairConfig n f) (pairConfig n f)
      = spin n (f (j, 1, s)) a := by
  ext c d
  have h : (∀ y, y ≠ f (j, 1, s) → c y = d y) ↔
      (∀ j', j' ≠ j → pairConfig n f c j' = pairConfig n f d j')
        ∧ (∀ s', c (f (j, 0, s')) = d (f (j, 0, s')))
        ∧ ∀ s', s' ≠ s → c (f (j, 1, s')) = d (f (j, 1, s')) := by
    constructor
    · intro h
      refine ⟨fun j' hj => ?_, fun s' => h _ fun he => ?_, fun s' hs => h _ fun he => hs ?_⟩
      · refine Prod.ext (funext fun s' => h _ fun he => hj ?_)
          (funext fun s' => h _ fun he => hj ?_) <;>
          exact congrArg Prod.fst (f.injective he)
      · exact zero_ne_one (congrArg (fun p => p.2.1) (f.injective he))
      · exact congrArg (fun p => p.2.2) (f.injective he)
    · rintro ⟨h1, h2, h3⟩ y hy
      obtain ⟨⟨j', b, s'⟩, rfl⟩ := f.surjective y
      rcases eq_or_ne j' j with rfl | hj
      · fin_cases b
        · exact h2 s'
        · exact h3 s' fun he => hy (by rw [he]; rfl)
      · have := h1 j' hj
        fin_cases b
        · exact congrFun (congrArg Prod.fst this) s'
        · exact congrFun (congrArg Prod.snd this) s'
  have h2 : (pairConfig n f c j).1 = (pairConfig n f d j).1
      ↔ ∀ s', c (f (j, 0, s')) = d (f (j, 0, s')) := funext_iff
  have h3 : (∀ s', s' ≠ s → (pairConfig n f c j).2 s' = (pairConfig n f d j).2 s')
      ↔ ∀ s', s' ≠ s → c (f (j, 1, s')) = d (f (j, 1, s')) := Iff.rfl
  simp only [submatrix_apply, spin, onSite_apply, kroneckerMap_apply, Matrix.one_apply, h, h2, h3,
    ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

/-- A product of an operator of `(j, 0)` and one of `(j, 1)` sits on the two sites. -/
theorem onSite_kronecker_submatrix_pairConfig (f : ZMod L × Fin 2 × σ ≃ Λ) (j : ZMod L)
    (s t : σ) (a b : Fin 3) :
    (onSite (Q := fun _ => (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
        (spin n s a ⊗ₖ spin n t b)).submatrix (pairConfig n f) (pairConfig n f)
      = spin n (f (j, 0, s)) a * spin n (f (j, 1, t)) b := by
  have h : spin n s a ⊗ₖ spin n t b = (spin n s a ⊗ₖ 1) * (1 ⊗ₖ spin n t b) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h, map_mul, ← submatrix_mul_equiv _ _ _ (pairConfig n f),
    onSite_left_submatrix_pairConfig, onSite_right_submatrix_pairConfig]

/-- A bond between a spin of `(j, 0)` and a spin of `(j, 1)`. -/
private theorem onSite_bond_submatrix (f : ZMod L × Fin 2 × σ ≃ Λ) (j : ZMod L) (s t : σ) :
    (onSite (Q := fun _ => (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
        (∑ a, spin n s a ⊗ₖ spin n t a)).submatrix (pairConfig n f) (pairConfig n f)
      = spinDot n (f (j, 0, s)) (f (j, 1, t)) := by
  have hsum : ∀ F : Fin 3 → Op fun _ : ZMod L =>
        (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1),
      (∑ a, F a).submatrix (pairConfig n f) (pairConfig n f)
        = ∑ a, (F a).submatrix (pairConfig n f) (pairConfig n f) := fun F => by
    ext c d
    simp only [submatrix_apply, Matrix.sum_apply]
  rw [map_sum, hsum, spinDot]
  exact sum_congr rfl fun a _ => onSite_kronecker_submatrix_pairConfig n f j s t a a

/-- The regrouping of the units for the odd bonds, on the sites. -/
def shiftSites : ZMod L × Fin 2 × σ ≃ ZMod L × Fin 2 × σ where
  toFun p := (if p.2.1 = 0 then p.1 + 1 else p.1, p.2)
  invFun p := (if p.2.1 = 0 then p.1 - 1 else p.1, p.2)
  left_inv p := by
    dsimp only
    split_ifs <;> simp
  right_inv p := by
    dsimp only
    split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ] [NeZero L] in
/-- Regrouping the units for the odd bonds shifts the sites. -/
theorem pairConfig_trans_oddPairs (f : ZMod L × Fin 2 × σ ≃ Λ) :
    (pairConfig n f).trans ReflectionBonds.oddPairs = pairConfig n (shiftSites.trans f) :=
  Equiv.ext fun _ => funext fun _ => rfl

omit [Fintype Λ] [DecidableEq Λ] in
/-- The Hamiltonian of any chain of such units on the sites: the odd bonds are the even ones of
the shifted sites. -/
theorem hamiltonian_submatrix_pairConfig {K K' : Type*} [Fintype K] [Fintype K']
    (B : ReflectionBonds (Config fun _ : σ => Fin (n + 1)) K K') (f : ZMod L × Fin 2 × σ ≃ Λ) :
    (B.hamiltonian L).submatrix (pairConfig n f) (pairConfig n f)
      = (∑ j : ZMod L, onSite (Q := fun _ =>
            (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
            B.pairOnSite).submatrix (pairConfig n f) (pairConfig n f)
        - (∑ j : ZMod L, onSite (Q := fun _ =>
            (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
            B.evenBond).submatrix (pairConfig n f) (pairConfig n f)
        - (∑ j : ZMod L, onSite (Q := fun _ =>
            (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
            B.oddBond).submatrix (pairConfig n (shiftSites.trans f))
              (pairConfig n (shiftSites.trans f)) := by
  rw [← pairConfig_trans_oddPairs]
  rfl

/-- **The Hamiltonian on the sites**: the on-site terms of all units and the antiferromagnetic
bonds `J S · S` of the two kinds. -/
theorem spinBonds_hamiltonian_submatrix (hJ : 0 ≤ J) (f : ZMod L × Fin 2 × σ ≃ Λ) :
    ((spinBonds n D hD π Se So J).hamiltonian L).submatrix (pairConfig n f) (pairConfig n f)
      = (∑ j : ZMod L, onSite (Q := fun _ =>
            (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
            (spinBonds n D hD π Se So J).pairOnSite).submatrix (pairConfig n f) (pairConfig n f)
        + (J : ℂ) • ∑ j : ZMod L, ∑ s ∈ Se, spinDot n (f (j, 0, s)) (f (j, 1, π s))
        + (J : ℂ) • ∑ j : ZMod L, ∑ s ∈ So, spinDot n (f (j + 1, 0, s)) (f (j, 1, π s)) := by
  have hsub : ∀ (e : Config (fun _ : Λ => Fin (n + 1))
        ≃ (ZMod L → (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)))
      (S : Finset σ) (g : ZMod L × Fin 2 × σ ≃ Λ), e = pairConfig n g →
      (∑ j : ZMod L, onSite (Q := fun _ =>
          (Config fun _ : σ => Fin (n + 1)) × Config fun _ : σ => Fin (n + 1)) j
          (-((J : ℂ) • ∑ s ∈ S, ∑ a, spin n s a ⊗ₖ spin n (π s) a))).submatrix e e
        = -((J : ℂ) • ∑ j : ZMod L, ∑ s ∈ S, spinDot n (g (j, 0, s)) (g (j, 1, π s))) := by
    rintro _ S g rfl
    have hb := fun j s => onSite_bond_submatrix n g j s (π s)
    ext c d
    simp only [map_neg, map_smul, map_sum _ _ S, submatrix_apply, Matrix.sum_apply,
      Matrix.neg_apply, Matrix.smul_apply, sum_neg_distrib, ← smul_sum]
    congr 2
    refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    exact congrFun (congrFun (hb j s) c) d
  have h1 := hsub (pairConfig n f) Se f rfl
  have h2 := hsub _ So (shiftSites.trans f) rfl
  rw [← spinBonds_evenBond n D hD π Se So hJ] at h1
  rw [← spinBonds_oddBond n D hD π Se So hJ] at h2
  have h3 : ∀ j : ZMod L, ∀ s : σ, (shiftSites.trans f) (j, 0, s) = f (j + 1, 0, s)
      ∧ (shiftSites.trans f) (j, 1, π s) = f (j, 1, π s) := fun j s => ⟨rfl, rfl⟩
  simp only [(h3 _ _).1, (h3 _ _).2] at h2
  rw [hamiltonian_submatrix_pairConfig, h1, h2, sub_neg_eq_add, sub_neg_eq_add]

end PhysicsMath.CondensedMatter.QuantumSpins
