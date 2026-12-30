module

public import Mathlib.GroupTheory.Perm.ClosureSwap
public import PhysicsMath.CondensedMatter.HubbardModel.Spin
public import PhysicsMath.CondensedMatter.QuantumSpins.LiebMattis
public import PhysicsMath.Mathematics.LiebPositivity

/-!
# Lieb's theorem for attracting electrons

For `U < 0`, any real symmetric hopping that connects the lattice, and `n` electrons of each spin,
the ground state of the Hubbard model is unique and a spin singlet (Lieb). The lattice need not be
bipartite, and the hopping may frustrate it.

The proof writes the states as matrices `W` of up against down electrons, in which the
Hamiltonian reads `K W + W K + U ∑_x n_x W n_x`, and uses the positivity argument of
`Mathematics/LiebPositivity.lean`: the ground state is a positive definite matrix, so it overlaps
with the singlet `W = 1` in which the sites are doubly occupied.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `lieb_attraction`: the ground state is unique, a singlet, and as a matrix it has positive
  diagonal entries, those of the doubly occupied sites

## References
- E. H. Lieb, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins

variable {N n : ℕ}

/-- The sets of `n` sites. -/
private abbrev Sets (N n : ℕ) := {α : Finset (Fin N) // α.card = n}

/-- A matrix over the sets of `n` sites as a matrix over all sets. -/
private def extend (W : Matrix (Sets N n) (Sets N n) ℂ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun α β => if h : α.card = n ∧ β.card = n then W ⟨α, h.1⟩ ⟨β, h.2⟩ else 0

private theorem extend_apply (W : Matrix (Sets N n) (Sets N n) ℂ) (a b : Sets N n) :
    extend W a.1 b.1 = W a b := by
  rw [extend, of_apply, dite_eq_left ⟨a.2, b.2⟩]

private theorem extend_of_not (W : Matrix (Sets N n) (Sets N n) ℂ) {α β : Finset (Fin N)}
    (h : ¬(α.card = n ∧ β.card = n)) : extend W α β = 0 := by
  rw [extend, of_apply, dite_eq_right h]

private theorem sum_sets (f : Finset (Fin N) → ℂ) (h : ∀ α : Finset (Fin N), α.card ≠ n → f α = 0) :
    ∑ α, f α = ∑ a : Sets N n, f a.1 :=
  (Fintype.sum_of_injective Subtype.val Subtype.val_injective (fun a => f a.1) f
    (fun α hα => h α fun hc => hα ⟨⟨α, hc⟩, rfl⟩) fun _ => rfl).symm

private theorem trace_extend (W W' : Matrix (Sets N n) (Sets N n) ℂ) :
    ((extend W)ᴴ * extend W').trace = (Wᴴ * W').trace := by
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [sum_sets]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_sets]
    · exact sum_congr rfl fun b _ => by rw [extend_apply, extend_apply]
    · intro β hβ
      rw [extend_of_not W' fun h => hβ h.1, mul_zero]
  · intro α hα
    refine sum_eq_zero fun β _ => ?_
    rw [extend_of_not W' fun h => hα h.2, mul_zero]

private theorem sqNorm_ofPairs_extend (W : Matrix (Sets N n) (Sets N n) ℂ) :
    sqNorm (ofPairs (extend W)) = (Wᴴ * W).trace.re := by
  rw [sqNorm, star_ofPairs_dotProduct, trace_extend]

private theorem isSupported_ofPairs_extend (W : Matrix (Sets N n) (Sets N n) ℂ) :
    IsSupported (fun S : ModeSet N => (spinSet S 0).card = n ∧ (spinSet S 1).card = n)
      (ofPairs (extend W)) := fun S hS => by
  rw [ofPairs_apply, extend_of_not W hS, mul_zero]

private theorem exists_extend {ψ : ModeSet N → ℂ}
    (h : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) ψ) :
    ∃ W : Matrix (Sets N n) (Sets N n) ℂ, ψ = ofPairs (extend W) := by
  obtain ⟨W, rfl⟩ := ofPairs_surjective ψ
  refine ⟨W.submatrix Subtype.val Subtype.val, congrArg ofPairs ?_⟩
  ext α β
  by_cases hc : α.card = n ∧ β.card = n
  · exact (extend_apply (W.submatrix Subtype.val Subtype.val) ⟨α, hc.1⟩ ⟨β, hc.2⟩).symm
  rw [extend_of_not _ hc]
  have h0 := h (pairSet α β) (by simp only [spinSet_pairSet_zero, spinSet_pairSet_one]; exact hc)
  rw [ofPairs_pairSet] at h0
  refine (mul_eq_zero.1 h0).resolve_left fun he => ?_
  have := exchangeSign_mul_self α β
  rw [he, zero_mul] at this
  exact zero_ne_one this

/-! ### The hopping of the spinless electrons -/

private theorem hop_apply (u v : Fin N) (α β : Finset (Fin N)) :
    ((annihilate u)ᴴ * annihilate v) β α
      = if u ∈ β then jwSign u β * (if v ∈ flipSite u β then 0
          else jwSign v (flipSite u β)
            * (if flipSite v (flipSite u β) = α then 1 else 0)) else 0 := by
  have h : ((annihilate u)ᴴ * annihilate v) β α
      = ((annihilate u)ᴴ *ᵥ (annihilate v *ᵥ Pi.single α 1)) β := by
    rw [mulVec_mulVec, mulVec_single_one, col_apply]
  rw [h, conjTranspose_annihilate_mulVec, annihilate_mulVec, Pi.single_apply]

/-- A matrix element of a hop between different sets of sites determines the hop. -/
private theorem of_hop_apply_ne_zero {u v : Fin N} {α β : Finset (Fin N)} (hne : β ≠ α)
    (h : ((annihilate u)ᴴ * annihilate v) β α ≠ 0) :
    u ∈ β ∧ u ∉ α ∧ v ∈ α ∧ v ∉ β ∧ α = insert v (β.erase u) := by
  rw [hop_apply] at h
  obtain ⟨hu, h⟩ := ite_ne_right_iff.1 h
  obtain ⟨hv, h⟩ := ite_ne_left_iff.1 (right_ne_zero_of_mul h)
  have he : flipSite v (flipSite u β) = α := (ite_ne_right_iff.1 (right_ne_zero_of_mul h.symm)).1
  have h1 : flipSite u β = β.erase u := ite_eq_left hu
  rw [h1] at hv he
  have h2 : flipSite v (β.erase u) = insert v (β.erase u) := ite_eq_right hv
  rw [h2] at he
  have huv : u ≠ v := fun e => hne (by rw [← he, ← e, insert_erase hu])
  have hvβ : v ∉ β := fun h => hv (mem_erase.2 ⟨huv.symm, h⟩)
  refine ⟨hu, ?_, ?_, hvβ, he.symm⟩
  · rw [← he, mem_insert, mem_erase]
    rintro (h | h)
    exacts [huv h, h.1 rfl]
  · rw [← he]
    exact mem_insert_self _ _

private theorem card_eq_of_spinlessKinetic_ne_zero (t : Matrix (Fin N) (Fin N) ℝ)
    {α β : Finset (Fin N)} (h : spinlessKinetic t β α ≠ 0) : β.card = α.card := by
  rcases eq_or_ne β α with rfl | hne
  · rfl
  simp only [spinlessKinetic, dGamma, Matrix.sum_apply, Matrix.smul_apply] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨h1, -, -, h4, h5⟩ := of_hop_apply_ne_zero hne (right_ne_zero_of_smul hv)
  rw [h5, card_insert_of_notMem fun h => h4 (mem_of_mem_erase h), card_erase_add_one h1]

/-- The matrix element of the hopping term that moves an electron from `y` to `x`. -/
private theorem spinlessKinetic_hop_ne_zero {t : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N}
    {α : Finset (Fin N)} (hy : y ∈ α) (hx : x ∉ α) (ht : t x y ≠ 0) :
    spinlessKinetic t (insert x (α.erase y)) α ≠ 0 := by
  set β := insert x (α.erase y) with hβ
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  have hxβ : x ∈ β := mem_insert_self _ _
  have hyβ : y ∉ β := by
    rw [hβ, mem_insert, mem_erase]
    rintro (h | h)
    exacts [hxy h.symm, h.1 rfl]
  have hne : β ≠ α := fun h => hx (h ▸ hxβ)
  have hflip : flipSite x β = α.erase y := by
    rw [flipSite, ite_eq_left hxβ, hβ, erase_insert fun h => hx (mem_of_mem_erase h)]
  have hentry : ((annihilate x)ᴴ * annihilate y) β α ≠ 0 := by
    rw [hop_apply, ite_eq_left hxβ, hflip, ite_eq_right (notMem_erase _ _), flipSite,
      ite_eq_right (notMem_erase _ _), insert_erase hy, ite_eq_left rfl, mul_one]
    have h : ∀ (i : Fin N) (S : Finset (Fin N)), jwSign i S ≠ 0 := fun i S =>
      pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    exact mul_ne_zero (h _ _) (h _ _)
  have h : spinlessKinetic t β α = -(t x y : ℂ) * ((annihilate x)ᴴ * annihilate y) β α := by
    simp only [spinlessKinetic, dGamma, Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply,
      map_apply, smul_eq_mul]
    rw [sum_eq_single x, sum_eq_single y]
    · intro v _ hv
      refine mul_eq_zero.2 (Or.inr (by_contra fun h => hv ?_))
      obtain ⟨-, -, h3, h4, -⟩ := of_hop_apply_ne_zero hne h
      by_contra hvy
      exact h4 (mem_insert_of_mem (mem_erase.2 ⟨hvy, h3⟩))
    · simp
    · intro u _ hu
      refine sum_eq_zero fun v _ => mul_eq_zero.2 (Or.inr (by_contra fun h => hu ?_))
      obtain ⟨h1, h2, -⟩ := of_hop_apply_ne_zero hne h
      rcases mem_insert.1 h1 with h | h
      · exact h
      · exact absurd (mem_of_mem_erase h) h2
    · simp
  rw [h]
  exact mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ht)) hentry

/-! ### Irreducibility -/

/-- A subspace that is invariant under all occupation numbers contains the basis vector of every
set on which one of its vectors does not vanish. -/
private theorem single_mem {S : Submodule ℂ (Sets N n → ℂ)}
    (hD : ∀ x, ∀ v ∈ S, (fun a : Sets N n => if x ∈ a.1 then v a else 0) ∈ S) {v : Sets N n → ℂ}
    (hv : v ∈ S) {a : Sets N n} (ha : v a ≠ 0) : Pi.single a 1 ∈ S := by
  have h : ∀ T : Finset (Fin N),
      (fun b : Sets N n => if ∀ x ∈ T, (x ∈ b.1 ↔ x ∈ a.1) then v b else 0) ∈ S := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hv
    | @insert x T _ ih =>
      by_cases hx : x ∈ a.1
      · have e : (fun b : Sets N n => if ∀ y ∈ insert x T, (y ∈ b.1 ↔ y ∈ a.1) then v b else 0)
            = fun b : Sets N n => if x ∈ b.1 then
              (if ∀ y ∈ T, (y ∈ b.1 ↔ y ∈ a.1) then v b else 0) else 0 := by
          funext b
          simp only [forall_mem_insert, hx, iff_true, ite_and]
        rw [e]
        exact hD x _ ih
      · have e : (fun b : Sets N n => if ∀ y ∈ insert x T, (y ∈ b.1 ↔ y ∈ a.1) then v b else 0)
            = (fun b : Sets N n => if ∀ y ∈ T, (y ∈ b.1 ↔ y ∈ a.1) then v b else 0)
              - fun b : Sets N n => if x ∈ b.1 then
                (if ∀ y ∈ T, (y ∈ b.1 ↔ y ∈ a.1) then v b else 0) else 0 := by
          funext b
          by_cases hb : x ∈ b.1
          · simp [hx, hb]
          · simp [hx, hb]
        rw [e]
        exact S.sub_mem ih (hD x _ ih)
  have e : (fun b : Sets N n => if ∀ x ∈ univ, (x ∈ b.1 ↔ x ∈ a.1) then v b else 0)
      = v a • Pi.single a 1 := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp
    · rw [ite_eq_right fun h => hb (Subtype.ext (Finset.ext fun x => h x (mem_univ x))),
        Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero]
  have := S.smul_mem (v a)⁻¹ (e ▸ h univ)
  rwa [inv_smul_smul₀ ha] at this

private theorem irreducible {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hG : (couplingGraph fun x y => t x y).Preconnected) {S : Submodule ℂ (Sets N n → ℂ)}
    (hK : ∀ v ∈ S, (spinlessKinetic t).submatrix Subtype.val Subtype.val *ᵥ v ∈ S)
    (hD : ∀ x, ∀ v ∈ S, (fun a : Sets N n => if x ∈ a.1 then v a else 0) ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  refine or_iff_not_imp_left.2 fun hS => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).1 hS
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hv0
  have h₀ := single_mem hD hv ha₀
  -- the permutations of the sites
  let act : Equiv.Perm (Fin N) → Sets N n → Sets N n := fun σ a =>
    ⟨a.1.map σ.toEmbedding, by rw [card_map, a.2]⟩
  have mem_act : ∀ σ a x, x ∈ (act σ a).1 ↔ σ.symm x ∈ a.1 := fun σ a x => mem_map_equiv
  -- exchanging the two sites of a bond
  have hbond : ∀ (x y : Fin N), t x y ≠ 0 → ∀ a : Sets N n, Pi.single a (1 : ℂ) ∈ S →
      Pi.single (act (Equiv.swap x y) a) (1 : ℂ) ∈ S := by
    have hop : ∀ (x y : Fin N), t x y ≠ 0 → ∀ a : Sets N n, y ∈ a.1 → x ∉ a.1 →
        Pi.single a (1 : ℂ) ∈ S → Pi.single (act (Equiv.swap x y) a) (1 : ℂ) ∈ S := by
      intro x y hxy a hy hx ha
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      have e : (act (Equiv.swap x y) a).1 = insert x (a.1.erase y) := by
        ext u
        rw [mem_act, Equiv.symm_swap, mem_insert, mem_erase]
        rcases eq_or_ne u x with rfl | hux
        · simp [hy]
        rcases eq_or_ne u y with rfl | huy
        · simp [hx, hux]
        · simp [Equiv.swap_apply_of_ne_of_ne hux huy, hux, huy]
      refine single_mem hD (hK _ ha) ?_
      rw [mulVec_single_one, col_apply, submatrix_apply, e]
      exact spinlessKinetic_hop_ne_zero hy hx hxy
    intro x y hxy a ha
    by_cases hy : y ∈ a.1 <;> by_cases hx : x ∈ a.1
    · have e : act (Equiv.swap x y) a = a := by
        refine Subtype.ext (Finset.ext fun u => ?_)
        rw [mem_act, Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs with h1 h2 <;> simp_all
      rwa [e]
    · exact hop x y hxy a hy hx ha
    · rw [Equiv.swap_comm]
      exact hop y x (by rwa [ht.apply x y]) a hx hy ha
    · have e : act (Equiv.swap x y) a = a := by
        refine Subtype.ext (Finset.ext fun u => ?_)
        rw [mem_act, Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs with h1 h2 <;> simp_all
      rwa [e]
  -- the exchanges along bonds generate all permutations
  set B : Set (Equiv.Perm (Fin N)) := {σ | ∃ x y, x ≠ y ∧ t x y ≠ 0 ∧ σ = Equiv.swap x y}
    with hB
  have htop : Subgroup.closure B = ⊤ := by
    have : MulAction.IsPretransitive (Subgroup.closure B) (Fin N) := by
      refine ⟨fun x y => ?_⟩
      have h := (couplingGraph fun x y => t x y).reachable_iff_reflTransGen x y |>.1 (hG x y)
      induction h with
      | refl => exact ⟨1, one_smul _ _⟩
      | @tail b c _ hbc ih =>
        obtain ⟨g, hg⟩ := ih
        obtain ⟨hne, h⟩ := hbc
        have h' : t b c ≠ 0 := h.elim id fun h => by dsimp only at h; rwa [ht.apply b c] at h
        refine ⟨⟨Equiv.swap b c, Subgroup.subset_closure ⟨b, c, hne, h', rfl⟩⟩ * g, ?_⟩
        rw [mul_smul, hg]
        exact Equiv.swap_apply_left b c
    refine closure_of_isSwap_of_isPretransitive ?_
    rintro σ ⟨x, y, hxy, -, rfl⟩
    exact ⟨x, y, hxy, rfl⟩
  have hall : ∀ σ : Equiv.Perm (Fin N), ∀ a : Sets N n,
      Pi.single a (1 : ℂ) ∈ S ↔ Pi.single (act σ a) (1 : ℂ) ∈ S := by
    intro σ
    have hσ : σ ∈ Subgroup.closure B := htop ▸ Subgroup.mem_top σ
    induction hσ using Subgroup.closure_induction with
    | mem σ h =>
      obtain ⟨x, y, -, hxy, rfl⟩ := h
      refine fun a => ⟨hbond x y hxy a, fun h => ?_⟩
      have e : act (Equiv.swap x y) (act (Equiv.swap x y) a) = a := by
        refine Subtype.ext (Finset.ext fun u => ?_)
        rw [mem_act, mem_act, Equiv.symm_swap, Equiv.swap_apply_self]
      exact e ▸ hbond x y hxy _ h
    | one =>
      intro a
      have e : act 1 a = a := Subtype.ext (Finset.ext fun u => by rw [mem_act]; rfl)
      rw [e]
    | mul σ τ _ _ hσ hτ =>
      intro a
      have e : act (σ * τ) a = act σ (act τ a) :=
        Subtype.ext (Finset.ext fun u => by simp only [mem_act]; rfl)
      rw [e]
      exact (hτ a).trans (hσ _)
    | inv σ _ hσ =>
      intro a
      have e : act σ (act σ⁻¹ a) = a := Subtype.ext (Finset.ext fun u => by
        rw [mem_act, mem_act]
        simp)
      rw [hσ (act σ⁻¹ a), e]
  have hsingle : ∀ a : Sets N n, Pi.single a (1 : ℂ) ∈ S := by
    intro a
    have hc : a₀.1.card = a.1.card := by rw [a₀.2, a.2]
    set σ := (Finset.equivOfCardEq hc).extendSubtype with hσ
    have e : act σ a₀ = a := by
      refine Subtype.ext (eq_of_subset_of_card_le (fun u hu => ?_) (by rw [(act σ a₀).2, a.2]))
      rw [mem_act] at hu
      have h := Equiv.extendSubtype_mem (Finset.equivOfCardEq hc) _ hu
      rwa [← hσ, Equiv.apply_symm_apply] at h
    exact e ▸ (hall σ a₀).1 h₀
  refine Submodule.eq_top_iff'.2 fun w => ?_
  rw [pi_eq_sum_univ' w]
  exact S.sum_mem fun a _ => S.smul_mem _ (hsingle a)

/-! ### The theorem -/

private theorem pairHamiltonian_extend (t : Matrix (Fin N) (Fin N) ℝ) {U : ℝ}
    (hU : U < 0) (W : Matrix (Sets N n) (Sets N n) ℂ) :
    pairHamiltonian t U (extend W)
      = extend (liebMap ((spinlessKinetic t).submatrix Subtype.val Subtype.val)
          (fun x => (√(-U) : ℂ)
            • (spinlessDensity x).submatrix Subtype.val Subtype.val) W) := by
  have hzero : ∀ α β : Finset (Fin N), α.card ≠ β.card → spinlessKinetic t α β = 0 :=
    fun α β h => by_contra fun h' => h (card_eq_of_spinlessKinetic_ne_zero t h')
  have hsq : (√(-U) : ℂ) * (√(-U) : ℂ) = -(U : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (neg_nonneg.2 hU.le), Complex.ofReal_neg]
  have hdiag : ∀ (x : Fin N), (spinlessDensity x).submatrix (Subtype.val : Sets N n → _)
      Subtype.val = diagonal fun a : Sets N n => if x ∈ a.1 then 1 else 0 := fun x =>
    submatrix_diagonal _ _ Subtype.val_injective
  have happly : ∀ (α β : Finset (Fin N)), pairHamiltonian t U (extend W) α β
      = ∑ γ, spinlessKinetic t α γ * extend W γ β + ∑ γ, extend W α γ * spinlessKinetic t γ β
        + (U : ℂ) * ∑ x : Fin N, (if x ∈ α then 1 else 0) * extend W α β
          * (if x ∈ β then 1 else 0) := by
    intro α β
    simp only [pairHamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply (M := spinlessKinetic t), Matrix.mul_apply (N := spinlessKinetic t),
      spinlessDensity, mul_diagonal, diagonal_mul, smul_eq_mul]
  ext α β
  rw [happly]
  by_cases h : α.card = n ∧ β.card = n
  swap
  · rw [extend_of_not W h, extend_of_not _ h]
    simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
    rw [sum_eq_zero, sum_eq_zero, add_zero]
    · intro γ _
      by_cases h' : α.card = n ∧ γ.card = n
      · rw [hzero γ β fun e => h ⟨h'.1, e.symm.trans h'.2⟩, mul_zero]
      · rw [extend_of_not W h', zero_mul]
    · intro γ _
      by_cases h' : γ.card = n ∧ β.card = n
      · rw [hzero α γ fun e => h ⟨e.trans h'.1, h'.2⟩, zero_mul]
      · rw [extend_of_not W h', mul_zero]
  obtain ⟨a, rfl⟩ : ∃ a : Sets N n, a.1 = α := ⟨⟨α, h.1⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Sets N n, b.1 = β := ⟨⟨β, h.2⟩, rfl⟩
  rw [extend_apply, sum_sets, sum_sets]
  · simp only [extend_apply, liebMap, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.mul_apply (M := (spinlessKinetic t).submatrix _ _),
      Matrix.mul_apply (N := (spinlessKinetic t).submatrix _ _), submatrix_apply, hdiag,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, mul_diagonal, diagonal_mul,
      smul_eq_mul]
    rw [sub_eq_add_neg, Finset.mul_sum, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun c _ => by rw [extend_apply])
      (sum_congr rfl fun c _ => by rw [extend_apply])) (sum_congr rfl fun x _ => ?_)
    linear_combination
      ((if x ∈ a.1 then (1 : ℂ) else 0) * W a b * (if x ∈ b.1 then 1 else 0)) * hsq
  · intro γ hγ
    rw [extend_of_not W fun h => hγ h.2, zero_mul]
  · intro γ hγ
    rw [extend_of_not W fun h => hγ h.1, mul_zero]

/-- **Lieb's theorem for attracting electrons**: for `U < 0` and a connected lattice, with `n`
electrons of each spin, the ground state is unique and a spin singlet. -/
theorem lieb_attraction {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hG : (couplingGraph fun x y => t x y).Preconnected) {U : ℝ} (hU : U < 0) (hn : n ≤ N) :
    ∃ (E : ℝ) (ψ : ModeSet N → ℂ),
      IsLeastEnergy (hubbard t U)
          (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) E
        ∧ ψ ≠ 0 ∧ IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) ψ
        ∧ hubbard t U *ᵥ ψ = (E : ℂ) • ψ
        ∧ (∀ φ, IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) φ →
            hubbard t U *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ)
        ∧ electronSpinSq N *ᵥ ψ = 0
        ∧ ∃ W : PairState N, ψ = ofPairs W ∧ ∀ α : Finset (Fin N), α.card = n → 0 < W α α := by
  have : Nonempty (Sets N n) := by
    obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := n)
      (by rwa [card_univ, Fintype.card_fin])
    exact ⟨⟨s, hs⟩⟩
  set K := (spinlessKinetic t).submatrix (Subtype.val : Sets N n → _) Subtype.val with hKd
  set V : Fin N → Matrix (Sets N n) (Sets N n) ℂ := fun x =>
    (√(-U) : ℂ) • (spinlessDensity x).submatrix Subtype.val Subtype.val with hVd
  have hKh : K.IsHermitian := by
    refine IsHermitian.submatrix ?_ _
    rw [IsHermitian, spinlessKinetic, conjTranspose_dGamma]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    simp [ht.apply i j]
  have hdiag : ∀ x : Fin N, V x = diagonal fun a : Sets N n =>
      (√(-U) : ℂ) * if x ∈ a.1 then 1 else 0 := fun x => by
    have h : (spinlessDensity x).submatrix (Subtype.val : Sets N n → _) Subtype.val
        = diagonal fun a : Sets N n => if x ∈ a.1 then 1 else 0 :=
      submatrix_diagonal _ _ Subtype.val_injective
    simp only [hVd, h]
    exact (diagonal_smul _ _).symm
  have hVh : ∀ x, (V x).IsHermitian := fun x => by
    rw [hdiag]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun a => ?_)
    rw [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    split_ifs <;> simp
  have hs : (√(-U) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (neg_pos.2 hU))
  obtain ⟨E, W₀, hpos, hE, hlow, huniq⟩ := exists_posDef_ground hKh hVh fun S hK hV => by
    refine irreducible ht hG hK fun x v hv => ?_
    have h := S.smul_mem (√(-U) : ℂ)⁻¹ (hV x v hv)
    have e : (√(-U) : ℂ)⁻¹ • (V x *ᵥ v) = fun a : Sets N n => if x ∈ a.1 then v a else 0 := by
      funext a
      rw [Pi.smul_apply, hdiag, mulVec_diagonal, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hs,
        ite_mul, one_mul, zero_mul]
    rwa [e] at h
  have hH : ∀ W : Matrix (Sets N n) (Sets N n) ℂ,
      hubbard t U *ᵥ ofPairs (extend W) = ofPairs (extend (liebMap K V W)) := fun W => by
    rw [hubbard_mulVec_ofPairs ht, pairHamiltonian_extend t hU]
  have hext : ∀ (c : ℂ) (W : Matrix (Sets N n) (Sets N n) ℂ), extend (c • W) = c • extend W := by
    intro c W
    ext α β
    simp only [extend, of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]
  set ψ := ofPairs (extend W₀) with hψ
  have hψE : hubbard t U *ᵥ ψ = (E : ℂ) • ψ := by
    rw [hψ, hH, hE, hext, map_smul]
  have hψ0 : ψ ≠ 0 := fun h => by
    have h1 := sqNorm_ofPairs_extend W₀
    rw [← hψ, h] at h1
    have h2 : sqNorm (0 : ModeSet N → ℂ) = 0 := by
      rw [sqNorm, dotProduct_zero, Complex.zero_re]
    have h3 : W₀ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
      rw [← trace_extend, ← star_ofPairs_dotProduct, ← hψ, h, dotProduct_zero])
    exact hpos.trace_pos.ne' (by rw [h3, trace_zero])
  have hψs := isSupported_ofPairs_extend W₀
  rw [← hψ] at hψs
  have hun : ∀ φ, IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) φ →
      hubbard t U *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
    intro φ hφ hφE
    obtain ⟨W, rfl⟩ := exists_extend hφ
    rw [hH, ← map_smul, ← hext] at hφE
    have h := ofPairs_injective hφE
    have h' : liebMap K V W = (E : ℂ) • W := by
      ext a b
      have := congrFun (congrFun h a.1) b.1
      rwa [extend_apply, extend_apply] at this
    obtain ⟨c, rfl⟩ := huniq W h'
    exact ⟨c, by rw [hext, map_smul]⟩
  have hdiagpos : ∀ α : Finset (Fin N), α.card = n → 0 < extend W₀ α α := fun α hα => by
    rw [extend_apply W₀ ⟨α, hα⟩ ⟨α, hα⟩]
    exact hpos.diag_pos
  refine ⟨E, ψ, ⟨⟨ψ, hψ0, hψs, hψE⟩, fun φ hφ => ?_⟩, hψ0, hψs, hψE, hun, ?_,
    extend W₀, hψ, hdiagpos⟩
  · obtain ⟨W, rfl⟩ := exists_extend hφ
    rw [quadForm, hH, star_ofPairs_dotProduct, trace_extend, sqNorm_ofPairs_extend]
    exact hlow W
  -- the overlap with the singlet of doubly occupied sites
  set φ := ofPairs (extend (1 : Matrix (Sets N n) (Sets N n) ℂ)) with hφ
  have hφS : electronSpinSq N *ᵥ φ = 0 := by
    have e : extend (1 : Matrix (Sets N n) (Sets N n) ℂ)
        = diagonal fun α : Finset (Fin N) => if α.card = n then 1 else 0 := by
      ext α β
      rw [extend, of_apply, diagonal_apply]
      by_cases h : α.card = n ∧ β.card = n
      · rw [dite_eq_left h, Matrix.one_apply]
        simp only [Subtype.mk.injEq, h.1, ite_true]
      · rw [dite_eq_right h]
        split_ifs with h1 h2
        exacts [absurd ⟨h2, h1 ▸ h2⟩ h, rfl, rfl]
    rw [hφ, e]
    exact electronSpinSq_mulVec_ofPairs_diagonal _
  refine mulVec_eq_zero_of_unique_of_overlap isHermitian_electronSpinSq
    (preservesSupport_electronSpinSq fun a b => a = n ∧ b = n)
    (commute_hubbard_electronSpinSq t U) hψs hψE hun hφS ?_
  rw [hφ, hψ, star_ofPairs_dotProduct, trace_extend, conjTranspose_one, Matrix.one_mul]
  exact hpos.trace_pos.ne'

end PhysicsMath.CondensedMatter.HubbardModel
