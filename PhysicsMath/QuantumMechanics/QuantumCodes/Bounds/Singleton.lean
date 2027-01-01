module

public import PhysicsMath.QuantumMechanics.QuantumCodes.Basic
public import PhysicsMath.QuantumMechanics.QuantumCodes.Bounds.Decoupling

/-!
# The bound of Singleton for quantum codes

A code of the dimension `K ≥ 2` in `n` qubits with the distance `d`, that is, with `P O P = c P`
for every operator `O` on fewer than `d` qubits, has `K 4^(d-1) ≤ 2^n`, or
`log₂ K ≤ n - 2 (d - 1)`. In particular no code of fewer than five qubits corrects an arbitrary
error on one qubit, so that the code of five qubits is the smallest.

The proof (Cerf, Cleve) takes a basis of the code maximally entangled with a reference and two
disjoint sets of `d - 1` qubits, about neither of which the reference can learn anything.

## Physical assumptions
None beyond the postulates of quantum mechanics and of composite systems.

## Main results
- `quantumSingletonBound`
- `five_le_card_of_hasCodeDistance_three`, `not_isCorrectable_of_card_le_four`

## Not covered
Approximate correction, and codes of systems with more than two levels.

## References
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A **55**, 900
  (1997), doi 10.1103/PhysRevA.55.900
- N. J. Cerf, R. Cleve, *Information-theoretic interpretation of quantum error-correcting codes*,
  Phys. Rev. A **56**, 1721 (1997), doi 10.1103/PhysRevA.56.1721
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open ManyBody Channels CondensedMatter.ToricCode

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The matrix element of the operator `|x⟩⟨y|` on the qubits of `S`, where `e` splits a
configuration into the part on `S` and the rest. -/
private theorem dotProduct_onSites_single {R : Type*} [Fintype R] (S : Finset E)
    (e : (E → ZMod 2) ≃ ({q // q ∈ S} → ZMod 2) × R) 
    (he : ∀ σ, (e σ).1 = fun q : {q // q ∈ S} => σ q)
    (he' : ∀ σ τ, (∀ q ∉ S, σ q = τ q) ↔ (e σ).2 = (e τ).2)
    (x y : {q // q ∈ S} → ZMod 2) (v w : (E → ZMod 2) → ℂ) :
    w ⬝ᵥ (onSites (Q := fun _ => ZMod 2) S (Matrix.single x y 1) *ᵥ v)
      = ∑ r, w (e.symm (x, r)) * v (e.symm (y, r)) := by
  classical
  have hentry : ∀ a b : ({q // q ∈ S} → ZMod 2) × R,
      onSites (Q := fun _ => ZMod 2) S (Matrix.single x y 1) (e.symm a) (e.symm b)
        = if a.2 = b.2 ∧ x = a.1 ∧ y = b.1 then 1 else 0 := by
    intro a b
    have h1 : ∀ c, (fun q : {q // q ∈ S} => e.symm c q) = c.1 := fun c => by
      rw [← he, e.apply_symm_apply]
    have h2 : (∀ q ∉ S, e.symm a q = e.symm b q) ↔ a.2 = b.2 := by
      rw [he', e.apply_symm_apply, e.apply_symm_apply]
    rw [onSites_apply, h1, h1]
    simp only [h2, Matrix.single_apply, ite_and]
  have hrow : ∀ a : ({q // q ∈ S} → ZMod 2) × R,
      (onSites (Q := fun _ => ZMod 2) S (Matrix.single x y 1) *ᵥ v) (e.symm a)
        = if x = a.1 then v (e.symm (y, a.2)) else 0 := by
    intro a
    rw [mulVec, dotProduct, ← e.symm.sum_comp]
    simp only [hentry, ite_mul, one_mul, zero_mul]
    split_ifs with h
    · rw [Fintype.sum_eq_single (y, a.2)]
      · rw [ite_eq_left ⟨rfl, h, rfl⟩]
      · exact fun b hb => ite_eq_right fun h' => hb (Prod.ext h'.2.2.symm h'.1.symm)
    · exact sum_eq_zero fun b _ => ite_eq_right fun h' => h h'.2.1
  rw [dotProduct, ← e.symm.sum_comp]
  simp only [hrow, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x]
  · simp only [ite_true]
  · exact fun a ha => sum_eq_zero fun r _ => ite_eq_right fun h => ha h.symm

/-- A configuration is the same as its parts on `A`, on `B` and on the remaining qubits. -/
private def threeParts {A B : Finset E} (h : Disjoint A B) :
    (E → ZMod 2) ≃ ({q // q ∈ A} → ZMod 2) × ({q // q ∈ B} → ZMod 2)
      × ({q // q ∈ (A ∪ B)ᶜ} → ZMod 2) where
  toFun σ := (fun q => σ q, fun q => σ q, fun q => σ q)
  invFun x q :=
    if hA : q ∈ A then x.1 ⟨q, hA⟩
    else if hB : q ∈ B then x.2.1 ⟨q, hB⟩
    else x.2.2 ⟨q, mem_compl.2 fun hq => (mem_union.1 hq).elim hA hB⟩
  left_inv σ := by
    funext q
    dsimp only
    split_ifs <;> rfl
  right_inv x := by
    refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun q => ?_) (funext fun q => ?_))
    · exact dite_eq_left q.2
    · have hA : (q : E) ∉ A := fun hq => disjoint_left.1 h hq q.2
      exact (dite_eq_right hA).trans (dite_eq_left q.2)
    · have hq := mem_compl.1 q.2
      rw [mem_union, not_or] at hq
      exact (dite_eq_right hq.1).trans (dite_eq_right hq.2)

/-- An orthonormal basis of the code, as functions of the configuration: the matrix elements of
an operator that the code detects are a multiple of the unit matrix. -/
private theorem exists_detecting_basis {P : QubitOp E} (hP : IsStarProjection P) {K : ℕ}
    (hK : Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap) = K) :
    ∃ v : Fin K → (E → ZMod 2) → ℂ, (∀ r, ∑ σ, ‖v r σ‖ ^ 2 = 1) ∧
      ∀ O : QubitOp E, (∃ c : ℂ, P * O * P = c • P) → ∃ c : ℂ, ∀ r r',
        star (v r') ⬝ᵥ (O *ᵥ v r) = if r = r' then c else 0 := by
  classical
  subst hK
  set W := LinearMap.range (Complex2.toHilbert P).toLinearMap with hW
  -- an orthonormal basis of the code, as functions of the configuration
  let b := stdOrthonormalBasis ℂ W
  set v : Fin (Module.finrank ℂ W) → (E → ZMod 2) → ℂ :=
    fun r => (b r : EuclideanSpace ℂ (E → ZMod 2)).ofLp with hv
  have hPv : ∀ r, P *ᵥ v r = v r := by
    intro r
    obtain ⟨x, hx⟩ := (b r).2
    have h' : (Complex2.toHilbert P) (b r : EuclideanSpace ℂ (E → ZMod 2))
        = (b r : EuclideanSpace ℂ (E → ZMod 2)) := by
      rw [← hx]
      change (Complex2.toHilbert P * Complex2.toHilbert P) x = Complex2.toHilbert P x
      rw [← map_mul, hP.isIdempotentElem.eq]
    exact congrArg WithLp.ofLp h'
  have horth : ∀ r r', star (v r') ⬝ᵥ v r = if r = r' then 1 else 0 := by
    intro r r'
    have h' := b.inner_eq_ite r' r
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h'
    rw [hv]
    simpa only [eq_comm (a := r')] using h'
  refine ⟨v, fun r => ?_, ?_⟩
  · have h' : ‖(b r : EuclideanSpace ℂ (E → ZMod 2))‖ = 1 := b.norm_eq_one r
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h'
    exact h'
  · rintro O ⟨c, hc⟩
    refine ⟨c, fun r r' => ?_⟩
    have hstar : star (v r') ᵥ* P = star (v r') := by
      have h1 := star_mulVec P (v r')
      rw [hPv, show Pᴴ = P from hP.isSelfAdjoint.star_eq] at h1
      exact h1.symm
    have h1 : star (v r') ⬝ᵥ (O *ᵥ v r) = star (v r') ⬝ᵥ ((P * O * P) *ᵥ v r) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, dotProduct_mulVec (star (v r')) P, hstar]
    rw [h1, hc, smul_mulVec, hPv, dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one,
      mul_zero]

/-- The reduced state of the reference and of a set `S` of qubits that the code cannot be read
from is a product. -/
private theorem exists_reducedState {K : ℕ} (v : Fin K → (E → ZMod 2) → ℂ) {s : ℂ}
    (hss : s * conj s = (K : ℂ)⁻¹) {T : Type*} [Fintype T] (S : Finset E)
    (e' : (E → ZMod 2) ≃ ({q // q ∈ S} → ZMod 2) × T)
    (h1 : ∀ σ, (e' σ).1 = fun q : {q // q ∈ S} => σ q)
    (h2 : ∀ σ τ, (∀ q ∉ S, σ q = τ q) ↔ (e' σ).2 = (e' τ).2)
    (hS : ∀ O : QubitOp E, IsSupportedOn S O → ∃ c : ℂ, ∀ r r',
      star (v r') ⬝ᵥ (O *ᵥ v r) = if r = r' then c else 0) :
    ∃ σ : ({q // q ∈ S} → ZMod 2) → ({q // q ∈ S} → ZMod 2) → ℂ, ∀ r r' x x',
      ∑ t : T, s * v r (e'.symm (x, t)) * conj (s * v r' (e'.symm (x', t)))
        = if r = r' then σ x x' else 0 := by
  choose c hc using fun x x' : {q // q ∈ S} → ZMod 2 =>
    hS _ (isSupportedOn_onSites (Matrix.single x' x 1))
  refine ⟨fun x x' => (K : ℂ)⁻¹ * c x x', fun r r' x x' => ?_⟩
  have h3 := hc x x' r r'
  rw [dotProduct_onSites_single S e' h1 h2] at h3
  have h4 : ∑ t : T, s * v r (e'.symm (x, t)) * conj (s * v r' (e'.symm (x', t)))
      = (K : ℂ)⁻¹ * ∑ t : T, star (v r') (e'.symm (x', t)) * v r (e'.symm (x, t)) := by
    rw [← hss, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, Pi.star_apply, RCLike.star_def]
    ring
  rw [h4, h3, mul_ite, mul_zero]

/-- **The argument for two disjoint sets of qubits** that the code cannot be read from: the
dimension of the code is at most that of the remaining qubits. -/
private theorem finrank_le_of_disjoint {P : QubitOp E} (hP : IsStarProjection P)
    {A B : Finset E} (h : Disjoint A B)
    (hA : ∀ O : QubitOp E, IsSupportedOn A O → ∃ c : ℂ, P * O * P = c • P)
    (hB : ∀ O : QubitOp E, IsSupportedOn B O → ∃ c : ℂ, P * O * P = c • P) :
    Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)
      ≤ 2 ^ #((A ∪ B)ᶜ) := by
  classical
  set W := LinearMap.range (Complex2.toHilbert P).toLinearMap with hW
  set K := Module.finrank ℂ W with hK
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]
    exact Nat.zero_le _
  have hKR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
  obtain ⟨v, h1, hdet⟩ := exists_detecting_basis hP hK.symm
  set s : ℂ := (√K : ℂ)⁻¹ with hs
  have hss : s * conj s = (K : ℂ)⁻¹ := by
    rw [hs, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hKR.le, Complex.ofReal_natCast]
  set e := threeParts h with he
  set f : Fin K → ({q // q ∈ A} → ZMod 2) → ({q // q ∈ B} → ZMod 2)
      → ({q // q ∈ (A ∪ B)ᶜ} → ZMod 2) → ℂ := fun r x y z => s * v r (e.symm (x, y, z)) with hf
  have hoff : ∀ (σ τ : E → ZMod 2) (S : Finset E),
      (∀ q ∉ S, σ q = τ q) ↔ (fun q : {q // q ∉ S} => σ q) = fun q : {q // q ∉ S} => τ q :=
    fun σ τ S => ⟨fun h => funext fun q => h q q.2, fun h q hq => congrFun h ⟨q, hq⟩⟩
  obtain ⟨σA, hσA⟩ := exists_reducedState v hss A e (fun _ => rfl) (fun σ τ => by
    constructor
    · intro h'
      refine Prod.ext (funext fun q => h' q fun hq => disjoint_left.1 h hq q.2)
        (funext fun q => h' q fun hq => mem_compl.1 q.2 (mem_union_left _ hq))
    · intro h' q hq
      by_cases hqB : q ∈ B
      · exact congrFun (congrArg Prod.fst h') ⟨q, hqB⟩
      · exact congrFun (congrArg Prod.snd h')
          ⟨q, mem_compl.2 fun hm => (mem_union.1 hm).elim hq hqB⟩)
    fun O hO => hdet O (hA O hO)
  let e₂ : (E → ZMod 2) ≃ ({q // q ∈ B} → ZMod 2) × ({q // q ∈ A} → ZMod 2)
      × ({q // q ∈ (A ∪ B)ᶜ} → ZMod 2) :=
    e.trans ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  obtain ⟨σB, hσB⟩ := exists_reducedState v hss B e₂ (fun _ => rfl) (fun σ τ => by
    constructor
    · intro h'
      refine Prod.ext (funext fun q => h' q fun hq => disjoint_left.1 h q.2 hq)
        (funext fun q => h' q fun hq => mem_compl.1 q.2 (mem_union_right _ hq))
    · intro h' q hq
      by_cases hqA : q ∈ A
      · exact congrFun (congrArg Prod.fst h') ⟨q, hqA⟩
      · exact congrFun (congrArg Prod.snd h')
          ⟨q, mem_compl.2 fun hm => (mem_union.1 hm).elim hqA hq⟩)
    fun O hO => hdet O (hB O hO)
  have hnorm : ∑ x : (Fin K × ({q // q ∈ A} → ZMod 2))
      × (({q // q ∈ B} → ZMod 2) × ({q // q ∈ (A ∪ B)ᶜ} → ZMod 2)),
      ‖f x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2 = 1 := by
    have h2 : ‖s‖ ^ 2 = (K : ℝ)⁻¹ := by
      rw [hs, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hKR.le]
    have h3 : ∀ r, ∑ x : ({q // q ∈ A} → ZMod 2)
        × (({q // q ∈ B} → ZMod 2) × ({q // q ∈ (A ∪ B)ᶜ} → ZMod 2)),
        ‖f r x.1 x.2.1 x.2.2‖ ^ 2 = (K : ℝ)⁻¹ := fun r => by
      simp only [hf, norm_mul, mul_pow, ← mul_sum, h2]
      rw [e.symm.sum_comp fun σ => ‖v r σ‖ ^ 2, h1, mul_one]
    simp only [Fintype.sum_prod_type] at h3 ⊢
    simp only [h3]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hKR.ne']
  have hcard := card_le_of_decoupled f hnorm (σ := σA) (τ := σB) (fun r r' x x' => hσA r r' x x')
    fun r r' y y' => hσB r r' y y'
  rwa [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard

/-- **The bound of Singleton for quantum codes**: a code of the dimension `K ≥ 2` and the distance
`d` in `n` qubits has `K 4^(d-1) ≤ 2^n`. -/
theorem quantumSingletonBound {P : QubitOp E} (hP : IsStarProjection P) {d : ℕ}
    (hd : HasCodeDistance P d)
    (hK : 2 ≤ Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)) :
    Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap) * 4 ^ (d - 1)
      ≤ 2 ^ Fintype.card E := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [Nat.zero_sub, pow_zero, mul_one]
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card]
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq
    (s := (univ : Finset E)) (n := min (d - 1) (Fintype.card E)) (min_le_right _ _)
  have hAc : #Aᶜ = Fintype.card E - #A := card_compl A
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := Aᶜ)
    (n := min (d - 1) (Fintype.card E - #A)) (by rw [hAc]; exact min_le_right _ _)
  have hdisj : Disjoint A B := disjoint_compl_right.mono_right hBA
  have h := finrank_le_of_disjoint hP hdisj (hd A (by omega)) (hd B (by omega))
  have hC : #((A ∪ B)ᶜ) = Fintype.card E - (#A + #B) := by
    rw [card_compl, card_union_of_disjoint hdisj]
  rw [hC] at h
  by_cases h2 : 2 * (d - 1) ≤ Fintype.card E
  · have hAB : Fintype.card E - (#A + #B) = Fintype.card E - 2 * (d - 1) := by omega
    rw [hAB] at h
    refine (Nat.mul_le_mul_right _ h).trans (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, Nat.sub_add_cancel h2]
  · have hAB : Fintype.card E - (#A + #B) = 0 := by omega
    rw [hAB, pow_zero] at h
    omega

/-- **Five qubits are needed**: a code of dimension at least two with the distance three has at
least five qubits. -/
theorem five_le_card_of_hasCodeDistance_three {P : QubitOp E} (hP : IsStarProjection P)
    (hd : HasCodeDistance P 3)
    (hK : 2 ≤ Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)) :
    5 ≤ Fintype.card E := by
  have h := quantumSingletonBound hP hd hK
  by_contra hn
  have h1 : 2 ^ Fintype.card E ≤ 2 ^ 4 := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 * 4 ^ (3 - 1) ≤ 2 ^ 4 := (Nat.mul_le_mul_right _ hK).trans (h.trans h1)
  exact absurd h2 (by decide)

/-- **No code of four qubits corrects an arbitrary error on one qubit**: not even the random Pauli
errors on one qubit can be undone. -/
theorem not_isCorrectable_of_card_le_four (hn : Fintype.card E ≤ 4)
    {P : QubitOp E} (hP : IsStarProjection P)
    (hK : 2 ≤ Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)) :
    ¬ IsCorrectable (Complex2.toHilbert P) fun k : E × ZMod 2 × ZMod 2 =>
      Complex2.toHilbert (randomPauli k) := fun h => by
  have := five_le_card_of_hasCodeDistance_three hP
    (hasCodeDistance_three_of_isCorrectable hP h) hK
  omega

end PhysicsMath.QuantumMechanics.QuantumCodes
