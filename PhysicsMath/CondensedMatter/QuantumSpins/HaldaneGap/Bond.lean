module

public import PhysicsMath.CondensedMatter.QuantumSpins.AKLT

/-!
# The bond term of the AKLT model in the basis of `S^z`

The projection of two spins `1` onto total spin `2` has, in the basis in which `S^z` is diagonal,
the rational entries `akltPair a b k l / 6`. It vanishes on a function `g` of the two states
exactly if `g` satisfies five linear equations, one for each state of spin `2`. A bond term acts
only on its two sites, so bonds without a common site commute, and an injection of a finite set of
sites into another one carries bond terms to bond terms.

## Physical assumptions
None beyond the postulates of quantum mechanics; the bond term is part of the Hamiltonian that
describes the system.

## Main definitions
- `akltPair`: the matrix elements of `6 P₂`
- `IsSpinTwoFree g`: the function `g` of two spins has no component of total spin `2`
- `embedSites f`: an operator of the sites `Λ'` as an operator of the sites `Λ`, for an injection
  `f : Λ' → Λ`

## Main results
- `akltBond_apply`: the matrix elements of the bond term
- `akltBond_mulVec_eq_zero_iff`: the kernel of the bond term
- `commute_akltBond`: bonds without a common site commute
- `embedSites_akltBond`: embeddings carry bond terms to bond terms

## References
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, *Valence bond ground states in isotropic quantum
  antiferromagnets*, Commun. Math. Phys. 115, 477 (1988)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody

/-- Six times the matrix element of the projection onto total spin `2` between the states
`(a, b)` and `(k, l)` of two spins `1`. -/
def akltPair (a b k l : Fin 3) : ℤ :=
  if (a : ℕ) + b = k + l then
    ![6, 3, 1, 3, 6] ⟨a + b, by omega⟩ * (if a = 1 ∧ b = 1 then 2 else 1)
      * (if k = 1 ∧ l = 1 then 2 else 1)
  else 0

/-- The function `g` of the states of two spins `1` is orthogonal to the five states of total spin
`2`. -/
structure IsSpinTwoFree (g : Fin 3 → Fin 3 → ℂ) : Prop where
  /-- orthogonal to the state with `S^z = 2` -/
  two : g 0 0 = 0
  /-- orthogonal to the state with `S^z = 1` -/
  one : g 0 1 + g 1 0 = 0
  /-- orthogonal to the state with `S^z = 0` -/
  zero : g 0 2 + 2 * g 1 1 + g 2 0 = 0
  /-- orthogonal to the state with `S^z = -1` -/
  negOne : g 1 2 + g 2 1 = 0
  /-- orthogonal to the state with `S^z = -2` -/
  negTwo : g 2 2 = 0

/-- `(S·S + 1)(S·S + 2)` of two spins `1` has the matrix `akltPair`. -/
private theorem pairAction_akltPair (g : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) :
    pairAction (pairAction g) a b + (3 : ℂ) • pairAction g a b + (2 : ℂ) • g a b
      = ∑ k, ∑ l, (akltPair a b k l : ℂ) * g k l := by
  fin_cases a <;> fin_cases b <;>
    simp [pairAction, pairEntry, akltPair, Fin.sum_univ_three] <;> ring

/-- The five equations are those of the kernel of `akltPair`. -/
private theorem forall_sum_akltPair_eq_zero_iff (g : Fin 3 → Fin 3 → ℂ) :
    (∀ a b, ∑ k, ∑ l, (akltPair a b k l : ℂ) * g k l = 0) ↔ IsSpinTwoFree g := by
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h02 := h 0 2
    have h12 := h 1 2
    have h22 := h 2 2
    simp [akltPair, Fin.sum_univ_three] at h00 h01 h02 h12 h22
    exact ⟨h00, by linear_combination (1 / 3 : ℂ) * h01, by linear_combination h02,
      by linear_combination (1 / 3 : ℂ) * h12, h22⟩
  · intro h a b
    fin_cases a <;> fin_cases b <;> simp [akltPair, Fin.sum_univ_three]
    · exact h.two
    · linear_combination (3 : ℂ) * h.one
    · linear_combination h.zero
    · linear_combination (3 : ℂ) * h.one
    · linear_combination (2 : ℂ) * h.zero
    · linear_combination (3 : ℂ) * h.negOne
    · linear_combination h.zero
    · linear_combination (3 : ℂ) * h.negOne
    · exact h.negTwo

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {x y z w : Λ}

/-- The action of the bond term on the states of its two sites. -/
theorem akltBond_mulVec_apply (hxy : x ≠ y) (v : Config (fun _ : Λ => Fin (2 + 1)) → ℂ)
    (σ : Λ → Fin 3) (a b : Fin 3) :
    (akltBond x y *ᵥ v) (Function.update (Function.update σ x a) y b)
      = 6⁻¹ * ∑ k, ∑ l, (akltPair a b k l : ℂ)
          * v (Function.update (Function.update σ x k) y l) := by
  have h1 : ∀ w : Config (fun _ : Λ => Fin (2 + 1)) → ℂ,
      (fun k l => (spinDot 2 x y *ᵥ w) (Function.update (Function.update σ x k) y l))
        = pairAction fun k l => w (Function.update (Function.update σ x k) y l) := fun w => by
    funext k l
    exact spinDot_two_mulVec hxy w σ k l
  rw [← pairAction_akltPair, ← h1, ← h1, akltBond_eq, smul_mulVec, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- **The matrix elements of the bond term.** -/
theorem akltBond_apply (hxy : x ≠ y) (σ τ : Config fun _ : Λ => Fin (2 + 1)) :
    akltBond x y σ τ
      = if (∀ z, z ≠ x → z ≠ y → σ z = τ z) then
          6⁻¹ * (akltPair (σ x) (σ y) (τ x) (τ y) : ℂ) else 0 := by
  have h := akltBond_mulVec_apply hxy (Pi.single τ 1) σ (σ x) (σ y)
  rw [Function.update_eq_self, Function.update_eq_self, mulVec_single_one] at h
  refine h.trans ?_
  have key : ∀ k l, Function.update (Function.update σ x k) y l = τ
      ↔ k = τ x ∧ l = τ y ∧ ∀ z, z ≠ x → z ≠ y → σ z = τ z := by
    intro k l
    constructor
    · rintro rfl
      refine ⟨?_, ?_, fun z hx hy => ?_⟩
      · rw [Function.update_of_ne hxy, Function.update_self]
      · rw [Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hx]
    · rintro ⟨rfl, rfl, h⟩
      funext z
      rcases eq_or_ne z y with rfl | hy
      · rw [Function.update_self]
      rcases eq_or_ne z x with rfl | hx
      · rw [Function.update_of_ne hy, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hx, h z hx hy]
  simp only [Pi.single_apply, key, ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true]

/-- **The kernel of the bond term**: `v` is annihilated exactly if, for all states of the other
sites, the function of the states of the two sites has no component of total spin `2`. -/
theorem akltBond_mulVec_eq_zero_iff (hxy : x ≠ y)
    (v : Config (fun _ : Λ => Fin (2 + 1)) → ℂ) :
    akltBond x y *ᵥ v = 0 ↔ ∀ σ : Λ → Fin 3,
      IsSpinTwoFree fun k l => v (Function.update (Function.update σ x k) y l) := by
  simp only [← forall_sum_akltPair_eq_zero_iff]
  constructor
  · intro h σ a b
    have := akltBond_mulVec_apply hxy v σ a b
    rw [h, Pi.zero_apply, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (inv_ne_zero (by norm_num))
  · intro h
    funext σ
    have := akltBond_mulVec_apply hxy v σ (σ x) (σ y)
    rw [Function.update_eq_self, Function.update_eq_self] at this
    rw [this, h, mul_zero, Pi.zero_apply]

/-! ### Supports -/

/-- The bond term acts on its two sites only. -/
theorem isSupportedOn_akltBond (x y : Λ) : IsSupportedOn {x, y} (akltBond x y) := by
  have hdot : IsSupportedOn {x, y} (spinDot 2 x y) :=
    IsSupportedOn.sum fun a _ =>
      ((isSupportedOn_onSite x _).mono (by simp)).mul ((isSupportedOn_onSite y _).mono (by simp))
  rw [akltBond_eq]
  exact (((hdot.mul hdot).add (hdot.smul _)).add (IsSupportedOn.one.smul _)).smul _

/-- **Bonds without a common site commute.** -/
theorem commute_akltBond (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    Commute (akltBond x y) (akltBond z w) :=
  (isSupportedOn_akltBond x y).commute (isSupportedOn_akltBond z w) (by
    simp [hxz.symm, hxw.symm, hyz.symm, hyw.symm])

/-! ### Embeddings of a set of sites -/

variable {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] {f : Λ' → Λ} {n : ℕ}

/-- The configurations of the image of `f` are those of `Λ'`, used by `embedSites`. -/
noncomputable def insideImage (hf : Function.Injective f) :
    Inside (fun _ : Λ => Fin (n + 1)) (univ.image f) ≃ (Λ' → Fin (n + 1)) :=
  Equiv.arrowCongr (Equiv.ofBijective (fun i : Λ' => (⟨f i, mem_image_of_mem f (mem_univ i)⟩ :
    {z // z ∈ univ.image f})) ⟨fun _ _ h => hf (Subtype.ext_iff.1 h), fun z => by
      obtain ⟨i, -, hi⟩ := mem_image.1 z.2
      exact ⟨i, Subtype.ext hi⟩⟩).symm (Equiv.refl _)

/-- An operator of the sites `Λ'` as an operator of the sites `Λ`, along an injection
`f : Λ' → Λ`: it acts on the sites `f i`, and nothing happens on the other sites. -/
noncomputable def embedSites (hf : Function.Injective f) : SpinOp Λ' n →⋆ₐ[ℂ] SpinOp Λ n :=
  (onSites (univ.image f)).comp
    { toFun := fun A => A.submatrix (insideImage hf) (insideImage hf)
      map_one' := submatrix_one_equiv _
      map_mul' := fun A B => (submatrix_mul_equiv A B _ _ _).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one]
        rw [← submatrix_one_equiv (α := ℂ) (insideImage (n := n) hf)]
        rfl
      map_star' := fun A => by simp only [star_eq_conjTranspose, conjTranspose_submatrix] }

/-- The matrix elements of an embedded operator. -/
theorem embedSites_apply (hf : Function.Injective f) (A : SpinOp Λ' n)
    (σ τ : Config fun _ : Λ => Fin (n + 1)) :
    embedSites hf A σ τ
      = if (∀ z, (∀ i, f i ≠ z) → σ z = τ z) then A (σ ∘ f) (τ ∘ f) else 0 := by
  have h : (∀ z, z ∉ univ.image f → σ z = τ z) ↔ ∀ z, (∀ i, f i ≠ z) → σ z = τ z := by
    simp only [mem_image, mem_univ, true_and, not_exists]
  change onSites (univ.image f) (A.submatrix (insideImage hf) (insideImage hf)) σ τ = _
  rw [onSites_apply]
  simp only [h]
  rfl

/-- An embedding carries the bond term of two sites to the bond term of their images. -/
theorem embedSites_akltBond (hf : Function.Injective f) {i j : Λ'} (hij : i ≠ j) :
    embedSites hf (akltBond i j) = akltBond (f i) (f j) := by
  ext σ τ
  have h : ((∀ z, (∀ i, f i ≠ z) → σ z = τ z) ∧ ∀ k, k ≠ i → k ≠ j → σ (f k) = τ (f k))
      ↔ ∀ z, z ≠ f i → z ≠ f j → σ z = τ z := by
    constructor
    · rintro ⟨h1, h2⟩ z hi hj
      by_cases hz : ∃ k, f k = z
      · obtain ⟨k, rfl⟩ := hz
        exact h2 k (fun e => hi (e ▸ rfl)) fun e => hj (e ▸ rfl)
      · exact h1 z (not_exists.1 hz)
    · exact fun h => ⟨fun z hz => h z (hz i).symm (hz j).symm,
        fun k hi hj => h _ (hf.ne hi) (hf.ne hj)⟩
  rw [embedSites_apply, akltBond_apply hij, akltBond_apply (hf.ne hij)]
  simp only [Function.comp_apply, ← h, ite_and]

end PhysicsMath.CondensedMatter.QuantumSpins
