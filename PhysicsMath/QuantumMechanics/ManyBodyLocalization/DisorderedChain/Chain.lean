module

public import Mathlib.Data.Nat.Dist
public import PhysicsMath.CondensedMatter.AndersonLocalization.Dynamics
public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.Basic

/-!
# A disordered spin chain that is a system of free fermions

The chain of `N` spins one half with free ends and the Hamiltonian

`H = -½ ∑_j (σˣ_j σˣ_{j+1} + σʸ_j σʸ_{j+1}) + λ ∑_j ω_j n_j`, `n_j = (1 + σᶻ_j)/2`,

with random fields `ω_j` (the XY chain in a random field). By the transformation of Jordan and
Wigner, `c_j = ∏_{l < j} (-σᶻ_l) σ⁻_j`, it is a system of fermions without interaction,
`H = ∑ T_{jk} c†_j c_k`, whose one-particle Hamiltonian `T` is that of Anderson's model on the
chain (`AndersonLocalization`). So `τ_t c_j = ∑_k a_{jk}(t) c_k` with the amplitude `a` of the
one-particle problem. It is a system of many interacting spins, but an **integrable** one.

## Physical assumptions
No new postulate: the postulates of quantum mechanics with `ħ = 1`. The Hamiltonian describes the
system (an input); the sites occupied by a fermion are those with the spin up.

## Not covered
Couplings `σᶻ σᶻ` of neighbours, which make the fermions interact; periodic ends; an infinite
chain.

## Main definitions
- `fermion j`: the operator `c_j` of Jordan and Wigner on the spin chain
- `spinLower i`, `sigmaY i`: `σ⁻` and `σʸ`
- `chainHopping N`: the hopping of one particle on the chain
- `chainHamiltonian N lam ω`: `H`

## Main results
- `isAnticommuting_fermion`: the canonical anticommutation relations
- `fermion_eq_jwString_mul`: `c_j` is the string times `σ⁻_j`
- `coe_chainHamiltonian_eq_spins`: the Hamiltonian in the form of the spins
- `heisenberg_fermion`: `τ_t c_j = ∑_k a_{jk}(t) c_k`

## References
- E. Hamza, R. Sims, G. Stolz, *Dynamical localization in disordered quantum spin systems*,
  Commun. Math. Phys. **315**, 215 (2012)
-/

@[expose] public section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open ManyBody ManyBody.Examples Mathematics CondensedMatter.AndersonLocalization
  CondensedMatter.TopologicalChains

variable {N : ℕ}

/-- The sites of the chain are numbered by `Fin N`. -/
def siteEquiv (N : ℕ) : Site N ≃ Fin N where
  toFun i := ⟨i.1, mem_range.1 i.2⟩
  invFun j := ⟨j.1, mem_range.2 j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A configuration of the spins is the same as the set of the sites with the spin up: the sites
that are occupied by a fermion. -/
def occupation (N : ℕ) : Config (Spins N) ≃ Finset (Fin N) where
  toFun σ := univ.filter fun j => σ ((siteEquiv N).symm j) = 0
  invFun S i := if siteEquiv N i ∈ S then 0 else 1
  left_inv σ := funext fun i => by
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · exact (Fin.eq_one_of_ne_zero _ h).symm
  right_inv S := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    split_ifs with h <;> simp [h]

theorem mem_occupation (σ : Config (Spins N)) (i : Site N) :
    siteEquiv N i ∈ occupation N σ ↔ σ i = 0 := by
  change siteEquiv N i ∈ univ.filter (fun j => σ ((siteEquiv N).symm j) = 0) ↔ _
  rw [mem_filter, Equiv.symm_apply_apply]
  exact and_iff_right (mem_univ _)

/-- The **fermion operator** `c_j` on the spin chain: the annihilation operator of the site `j`
with the sign of Jordan and Wigner. -/
noncomputable def fermion (j : Site N) : Op (Spins N) :=
  (annihilate (siteEquiv N j)).submatrix (occupation N) (occupation N)

/-- **The canonical anticommutation relations.** -/
theorem isAnticommuting_fermion : IsAnticommuting (fermion (N := N)) where
  anticomm i j := by
    have h := congrArg (fun M => M.submatrix (occupation N) (occupation N))
      (annihilate_anticomm (siteEquiv N i) (siteEquiv N j))
    simpa only [fermion, submatrix_add, Pi.add_apply, submatrix_mul_equiv,
      submatrix_zero, Pi.zero_apply] using h
  anticomm_create i j := by
    have h := congrArg (fun M => M.submatrix (occupation N) (occupation N))
      (annihilate_anticomm_create (siteEquiv N i) (siteEquiv N j))
    have h1 : (if siteEquiv N i = siteEquiv N j then 1 else 0 :
          Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ).submatrix (occupation N) (occupation N)
        = if i = j then 1 else 0 := by
      simp only [(siteEquiv N).injective.eq_iff]
      split_ifs
      · exact submatrix_one_equiv _
      · rfl
    simpa only [fermion, conjTranspose_submatrix, submatrix_add, Pi.add_apply,
      submatrix_mul_equiv, h1] using h

/-- `σ⁻` of the site `i`: it lowers a spin that points up. -/
noncomputable def spinLower (i : Site N) : Op (Spins N) := onSite i !![0, 0; 1, 0]

/-- `σʸ` of the site `i`. -/
noncomputable def sigmaY (i : Site N) : Op (Spins N) := onSite i !![0, -I; I, 0]

theorem star_spinLower (i : Site N) : star (spinLower i) = sigmaPlus i := by
  rw [spinLower, sigmaPlus, ← map_star, star_eq_conjTranspose]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The sites before `j`. -/
def sitesBefore (j : Site N) : Finset (Site N) := univ.filter fun l => l.1 < j.1

/-- The **string** of Jordan and Wigner, `∏_{l < j} (-σᶻ_l) = ∏_{l < j} (1 - 2 n_l)`. -/
noncomputable def jwString (j : Site N) : Op (Spins N) :=
  (-1 : ℂ) ^ (sitesBefore j).card • zString (sitesBefore j)

theorem jwString_eq_diagonal (j : Site N) :
    jwString j = diagonal fun σ : Config (Spins N) =>
      ((∏ l ∈ sitesBefore j, -spinSign (σ l) : ℝ) : ℂ) := by
  rw [jwString, zString, ← diagonal_smul]
  refine congrArg diagonal (funext fun σ => ?_)
  rw [prod_neg, Pi.smul_apply, smul_eq_mul, zValue]
  push_cast
  ring

theorem jwString_mul_self (j : Site N) : jwString j * jwString j = 1 := by
  rw [jwString, smul_mul_assoc, mul_smul_comm, zString_mul_self, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

theorem star_jwString (j : Site N) : star (jwString j) = jwString j := by
  rw [jwString, star_smul, (isSelfAdjoint_zString _).star_eq, star_pow, star_neg, star_one]

/-- The sign of Jordan and Wigner is the value of the string. -/
private theorem jwSign_occupation (j : Site N) (σ : Config (Spins N)) :
    jwSign (siteEquiv N j) (occupation N σ)
      = ((∏ l ∈ sitesBefore j, -spinSign (σ l) : ℝ) : ℂ) := by
  have h : ∀ l, -spinSign (σ l) = if σ l = 0 then -1 else 1 := fun l => by
    unfold spinSign
    split_ifs <;> norm_num
  have hc : ((occupation N σ).filter (· < siteEquiv N j)).card
      = ((sitesBefore j).filter fun l => σ l = 0).card := by
    refine card_equiv (siteEquiv N).symm fun k => ?_
    have h1 : k ∈ occupation N σ ↔ σ ((siteEquiv N).symm k) = 0 := by
      rw [← mem_occupation, Equiv.apply_symm_apply]
    have h2 : (siteEquiv N).symm k ∈ sitesBefore j ↔ k < siteEquiv N j := by
      rw [sitesBefore, mem_filter]
      exact and_iff_right (mem_univ _)
    rw [mem_filter, mem_filter, h1, h2, and_comm]
  simp only [h, prod_ite, prod_const, one_pow, mul_one, jwSign, hc]
  push_cast
  rfl

/-- **The transformation of Jordan and Wigner**: `c_j = ∏_{l < j} (-σᶻ_l) σ⁻_j`. -/
theorem fermion_eq_jwString_mul (j : Site N) : fermion j = jwString j * spinLower j := by
  ext σ τ
  rw [jwString_eq_diagonal, diagonal_mul, spinLower, onSite_apply, fermion, submatrix_apply,
    annihilate, of_apply, jwSign_occupation]
  have h : (siteEquiv N j ∉ occupation N σ
        ∧ occupation N τ = insert (siteEquiv N j) (occupation N σ))
      ↔ (∀ y, y ≠ j → σ y = τ y) ∧ σ j = 1 ∧ τ j = 0 := by
    rw [mem_occupation]
    constructor
    · rintro ⟨h0, h1⟩
      have h2 : ∀ y, τ y = 0 ↔ y = j ∨ σ y = 0 := fun y => by
        rw [← mem_occupation, h1, mem_insert, mem_occupation, (siteEquiv N).injective.eq_iff]
      refine ⟨fun y hy => ?_, Fin.eq_one_of_ne_zero _ h0, (h2 j).2 (Or.inl rfl)⟩
      have h3 := h2 y
      simp only [hy, false_or] at h3
      revert h3
      generalize σ y = a
      generalize τ y = b
      fin_cases a <;> fin_cases b <;> simp
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [h2]; exact one_ne_zero, ?_⟩
      ext k
      obtain ⟨y, rfl⟩ := (siteEquiv N).surjective k
      rw [mem_insert, mem_occupation, mem_occupation, (siteEquiv N).injective.eq_iff]
      by_cases hy : y = j
      · subst hy
        simp [h3]
      · simp [hy, h1 y hy]
  have hm : ∀ a b : Fin 2, (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b
      = if a = 1 ∧ b = 0 then 1 else 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp
  simp only [h, hm, ite_and, mul_ite, mul_one, mul_zero]

/-- `σ⁻_j = ∏_{l < j} (1 - 2 n_l) c_j`. -/
theorem spinLower_eq_jwString_mul (j : Site N) : spinLower j = jwString j * fermion j := by
  rw [fermion_eq_jwString_mul, ← mul_assoc, jwString_mul_self, one_mul]

/-- `c†_j c_j = n_j`, the projection on the spin up. -/
theorem conjTranspose_fermion_mul_fermion (j : Site N) :
    (fermion j)ᴴ * fermion j = onSite (Q := Spins N) j !![1, 0; 0, 0] := by
  have h : (sigmaPlus j : Op (Spins N)) * spinLower j = onSite j !![1, 0; 0, 0] := by
    rw [sigmaPlus, spinLower, ← map_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [← h, ← star_eq_conjTranspose, fermion_eq_jwString_mul, star_mul, star_jwString,
    star_spinLower, mul_assoc, ← mul_assoc (jwString j), jwString_mul_self, one_mul]

/-- `n_j = (1 + σᶻ_j)/2`. -/
theorem onSite_up_eq (j : Site N) :
    onSite (Q := Spins N) j !![1, 0; 0, 0] = (2⁻¹ : ℂ) • (1 + sigmaZ j) := by
  rw [sigmaZ, ← map_one (onSite (Q := Spins N) j), ← map_add, ← map_smul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [one_apply]

/-- The hopping of one particle on a chain with free ends: amplitude `-1` between neighbours. -/
def chainHopping (N : ℕ) : Hopping (Site N) 2 where
  T := Matrix.of fun x y => if Nat.dist x.1 y.1 = 1 then -1 else 0
  isHermitian := by
    refine IsHermitian.ext fun x y => ?_
    simp only [of_apply, Nat.dist_comm y.1]
    split_ifs <;> simp
  dist x y := Nat.dist x.1 y.1
  dist_self x := Nat.dist_self _
  dist_le x u y _ h := by
    have h1 : Nat.dist x.1 u.1 = 1 := by
      by_contra h1
      exact h (by simp [h1])
    exact (Nat.dist.triangle_inequality x.1 u.1 y.1).trans_eq (by rw [h1, add_comm])
  norm_le x u _ := by
    simp only [of_apply]
    split_ifs <;> simp
  card_le x := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine (card_le_card (t := {x.1 - 1, x.1 + 1}) fun a ha => ?_).trans card_le_two
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    have h : Nat.dist x.1 u.1 = 1 := by
      by_contra h
      exact (mem_filter.1 hu).2.2 (by simp [h])
    rw [mem_insert, mem_singleton]
    simp only [Nat.dist] at h
    omega

/-- The Hamiltonian `H = ∑ T_{jk} c†_j c_k` of the chain in the fields `λ ω`. -/
noncomputable def chainHamiltonian (N : ℕ) (lam : ℝ) (ω : Site N → ℝ) :
    selfAdjoint (Op (Spins N)) :=
  ⟨dGamma fermion (hamiltonian (chainHopping N) lam ω), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_dGamma,
      (isHermitian_hamiltonian _ _ _).eq]⟩

/-- A hopping term of neighbours in the form of the spins: `c†_j c_{j+1} = σ⁺_j σ⁻_{j+1}`. -/
private theorem conjTranspose_fermion_mul_next {j k : Site N} (h : k.1 = j.1 + 1) :
    (fermion j)ᴴ * fermion k = sigmaPlus j * spinLower k := by
  have hj : j ∉ sitesBefore j := fun h => (mem_filter.1 h).2.false
  have hk : sitesBefore k = insert j (sitesBefore j) := by
    ext l
    simp only [sitesBefore, mem_insert, mem_filter, mem_univ, true_and, Subtype.ext_iff]
    omega
  have hS : jwString k = jwString j * -sigmaZ j := by
    rw [jwString_eq_diagonal, jwString_eq_diagonal, sigmaZ_eq_diagonal_spinSign, diagonal_neg,
      diagonal_mul_diagonal, hk]
    refine congrArg diagonal (funext fun σ => ?_)
    rw [prod_insert hj]
    push_cast
    ring
  have hz : (sigmaPlus j : Op (Spins N)) * -sigmaZ j = sigmaPlus j := by
    rw [sigmaPlus, sigmaZ, ← map_neg, ← map_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [← star_eq_conjTranspose, fermion_eq_jwString_mul, fermion_eq_jwString_mul, star_mul,
    star_jwString, star_spinLower, hS]
  simp only [mul_assoc]
  rw [← mul_assoc (jwString j) (jwString j), jwString_mul_self, one_mul, ← mul_assoc, hz]

/-- `σˣσˣ + σʸσʸ = 2 (σ⁺σ⁻ + σ⁻σ⁺)` for two different sites. -/
private theorem sigmaX_add_sigmaY {j k : Site N} (h : j ≠ k) :
    sigmaX j * sigmaX k + sigmaY j * sigmaY k
      = (2 : ℂ) • (sigmaPlus j * spinLower k + sigmaPlus k * spinLower j) := by
  have hx : ∀ i : Site N, sigmaX i = sigmaPlus i + spinLower i := fun i => by
    rw [sigmaX, sigmaPlus, spinLower, ← map_add]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hy : ∀ i : Site N, sigmaY i = (-I) • sigmaPlus i + I • spinLower i := fun i => by
    have e : (!![0, -I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        = (-I) • !![0, 1; 0, 0] + I • !![0, 0; 1, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [sigmaY, e, map_add, map_smul, map_smul]
    rfl
  have hc : spinLower j * sigmaPlus k = sigmaPlus k * spinLower j :=
    ((isSupportedOn_onSite (Q := Spins N) j _).commute (isSupportedOn_onSite k _)
      (by simpa using h)).eq
  rw [← hc, hx, hx, hy, hy]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> norm_num

/-- **The chain in the form of the spins**:
`H = -½ ∑_j (σˣ_j σˣ_{j+1} + σʸ_j σʸ_{j+1}) + λ ∑_j ω_j n_j`. -/
theorem coe_chainHamiltonian_eq_spins (lam : ℝ) (ω : Site N → ℝ) :
    (chainHamiltonian N lam ω : Op (Spins N))
      = (-2⁻¹ : ℂ) • (∑ j : Site N, ∑ k : Site N,
          if k.1 = j.1 + 1 then sigmaX j * sigmaX k + sigmaY j * sigmaY k else 0)
        + ∑ j : Site N, ((lam * ω j : ℝ) : ℂ) • onSite (Q := Spins N) j !![1, 0; 0, 0] := by
  set F : Site N → Site N → Op (Spins N) := fun j k =>
    if k.1 = j.1 + 1 then sigmaPlus j * spinLower k + sigmaPlus k * spinLower j else 0 with hF
  have hbond : ∀ j k : Site N, (hamiltonian (chainHopping N) lam ω) j k • ((fermion j)ᴴ * fermion k)
      = (if j = k then ((lam * ω j : ℝ) : ℂ) • ((fermion j)ᴴ * fermion j) else 0)
        - ((if k.1 = j.1 + 1 then (fermion j)ᴴ * fermion k else 0)
          + if j.1 = k.1 + 1 then (fermion j)ᴴ * fermion k else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rw [hamiltonian_apply_self]
      simp [chainHopping, Nat.dist_self]
    rw [hamiltonian_apply_of_ne _ _ _ hjk, ite_eq_right hjk, zero_sub]
    have hd : Nat.dist j.1 k.1 = 1 ↔ k.1 = j.1 + 1 ∨ j.1 = k.1 + 1 := by
      simp only [Nat.dist]
      omega
    change (if Nat.dist j.1 k.1 = 1 then (-1 : ℂ) else 0) • _ = _
    by_cases h1 : k.1 = j.1 + 1
    · have h2 : ¬j.1 = k.1 + 1 := by omega
      rw [ite_eq_left (hd.2 (Or.inl h1)), ite_eq_left h1, ite_eq_right h2, add_zero, neg_one_smul]
    by_cases h2 : j.1 = k.1 + 1
    · rw [ite_eq_left (hd.2 (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add, neg_one_smul]
    rw [ite_eq_right fun h => (hd.1 h).elim h1 h2, ite_eq_right h1, ite_eq_right h2, zero_smul,
      add_zero, neg_zero]
  have hhop : ∑ j : Site N, ∑ k : Site N, ((if k.1 = j.1 + 1 then (fermion j)ᴴ * fermion k else 0)
        + if j.1 = k.1 + 1 then (fermion j)ᴴ * fermion k else 0) = ∑ j, ∑ k, F j k := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun j k : Site N => if j.1 = k.1 + 1 then (fermion j)ᴴ * fermion k else 0)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hF]
    split_ifs with h
    · have h' : (fermion k)ᴴ * fermion j = sigmaPlus k * spinLower j := by
        have e := congrArg conjTranspose (conjTranspose_fermion_mul_next h)
        rw [conjTranspose_mul, conjTranspose_conjTranspose] at e
        rw [e, ← star_eq_conjTranspose, star_mul, star_spinLower, ← star_spinLower j, star_star]
      rw [conjTranspose_fermion_mul_next h, h']
    · rw [add_zero]
  have hspin : (∑ j : Site N, ∑ k : Site N,
        if k.1 = j.1 + 1 then sigmaX j * sigmaX k + sigmaY j * sigmaY k else 0)
      = (2 : ℂ) • ∑ j, ∑ k, F j k := by
    simp only [smul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hF]
    split_ifs with h
    · refine sigmaX_add_sigmaY fun e => ?_
      subst e
      omega
    · rw [smul_zero]
  change dGamma fermion (hamiltonian (chainHopping N) lam ω) = _
  rw [hspin, dGamma]
  simp only [hbond, sum_sub_distrib, hhop, sum_ite_eq, mem_univ, ite_true,
    conjTranspose_fermion_mul_fermion]
  rw [smul_smul, neg_mul, inv_mul_cancel₀ (two_ne_zero' ℂ), neg_one_smul]
  abel

/-- An operator that lowers the energy by `E` oscillates with the frequency `E`. -/
theorem heisenberg_of_commutator_eq_smul (H : selfAdjoint (Op (Spins N))) (d : Op (Spins N))
    (E : ℝ) (h : (H : Op (Spins N)) * d - d * H = (-E : ℂ) • d) (t : ℝ) :
    heisenberg H t d = oscillation E (-t) • d := by
  have hsc : SemiconjBy d ((t : ℂ) • (I • (H : Op (Spins N))) + (-(I * E * t)) • 1)
      ((t : ℂ) • (I • (H : Op (Spins N)))) := by
    have h' : (H : Op (Spins N)) * d = d * H - (E : ℂ) • d := by
      rw [sub_eq_iff_eq_add.1 h, neg_smul, neg_add_eq_sub]
    change d * _ = _ * d
    simp only [mul_add, mul_smul_comm, smul_mul_assoc, mul_one, h', smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  let : NormedAlgebra ℚ (Op (Spins N)) := .restrictScalars ℚ ℂ (Op (Spins N))
  have hexp := hsc.exp_right
  have hc : Commute ((t : ℂ) • (I • (H : Op (Spins N)))) ((-(I * E * t)) • 1) :=
    (Commute.one_right _).smul_right _
  have h1 : NormedSpace.exp ((-(I * E * t)) • (1 : Op (Spins N)))
      = oscillation E (-t) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, oscillation]
    congr 2
    push_cast
    ring
  have hU : (propagator H t : Op (Spins N))
      = NormedSpace.exp ((t : ℂ) • (I • (H : Op (Spins N)))) := by
    rw [coe_propagator, Complex.coe_smul]
  rw [Matrix.exp_add_of_commute _ _ hc, h1, ← hU, mul_smul_comm, mul_one] at hexp
  rw [heisenberg_apply, ← hexp.eq, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Unitary.mul_star_self_of_mem (propagator H t).2, mul_one]

/-- The fermion operator of an eigenvector `u` of the one-particle Hamiltonian oscillates with its
energy. -/
theorem heisenberg_mode (lam : ℝ) (ω : Site N → ℝ) (u : Site N → ℂ) (E : ℝ)
    (hu : hamiltonian (chainHopping N) lam ω *ᵥ u = (E : ℂ) • u) (t : ℝ) :
    heisenberg (chainHamiltonian N lam ω) t (∑ k, conj (u k) • fermion k)
      = oscillation E (-t) • ∑ k, conj (u k) • fermion k := by
  refine heisenberg_of_commutator_eq_smul _ _ E ?_ t
  set h := hamiltonian (chainHopping N) lam ω with hh
  have hcol : ∀ j, ∑ k, conj (u k) * h k j = (E : ℂ) * conj (u j) := by
    intro j
    have e := congrArg conj (congrFun hu j)
    simp only [mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul,
      Complex.conj_ofReal] at e
    rw [← e]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, starRingEnd_apply (h j k), (isHermitian_hamiltonian _ _ _).apply]
  change dGamma fermion h * _ - _ * dGamma fermion h = _
  have hc : ∀ k, dGamma fermion h * fermion k - fermion k * dGamma fermion h
      = -∑ j, h k j • fermion j := isAnticommuting_fermion.dGamma_commutator_annihilate h
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, hc, smul_neg, sum_neg_distrib, smul_sum,
    smul_smul]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_smul, hcol, neg_mul, neg_smul]

/-- **The evolution of the fermion operators is that of one particle**:
`τ_t c_j = ∑_k a_{jk}(t) c_k` with the amplitude `a_{jk}(t) = ⟨j| e^{-itT} |k⟩`. -/
theorem heisenberg_fermion (lam : ℝ) (ω : Site N → ℝ) (t : ℝ) (j : Site N) :
    heisenberg (chainHamiltonian N lam ω) t (fermion j)
      = ∑ k, amplitude (chainHopping N) lam 1 ω t j k • fermion k := by
  set hH := isHermitian_hamiltonian (chainHopping N) lam ω with hHd
  set u : Site N → Site N → ℂ := fun n k => hH.eigenvectorBasis n k with hu
  set d : Site N → Op (Spins N) := fun n => ∑ k, conj (u n k) • fermion k with hd
  have hsum : ∀ (a : Site N → ℂ), ∑ n, a n • d n = ∑ k, (∑ n, a n * conj (u n k)) • fermion k := by
    intro a
    simp only [hd, smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have hamp : ∀ (s : ℝ) k, ∑ n, u n j * oscillation (hH.eigenvalues n) (-s) * conj (u n k)
      = amplitude (chainHopping N) lam 1 ω s j k := by
    intro s k
    rw [amplitude_eq_sum]
    refine sum_congr rfl fun n _ => ?_
    congr 2
    rw [oscillation]
    congr 1
    push_cast
    ring
  have h0 : fermion j = ∑ n, u n j • d n := by
    rw [hsum]
    have h : ∀ k, ∑ n, u n j * conj (u n k) = (1 : Matrix (Site N) (Site N) ℂ) j k := fun k => by
      have e := hamp 0 k
      simp only [neg_zero, oscillation_zero_right, mul_one] at e
      rw [e, amplitude]
      simp
    simp only [univ_eq_attach] at h
    simp [h, Matrix.one_apply, ite_smul]
  have hmode : ∀ n, heisenberg (chainHamiltonian N lam ω) t (d n)
      = oscillation (hH.eigenvalues n) (-t) • d n := fun n => by
    refine heisenberg_mode lam ω (u n) (hH.eigenvalues n) ?_ t
    refine (hH.mulVec_eigenvectorBasis n).trans ?_
    funext k
    exact Complex.real_smul
  conv_lhs => rw [h0]
  simp only [map_sum, map_smul, hmode, smul_smul]
  rw [hsum]
  exact sum_congr rfl fun k _ => by rw [hamp]

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
