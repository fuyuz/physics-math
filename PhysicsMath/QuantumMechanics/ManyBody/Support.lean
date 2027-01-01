module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import PhysicsMath.Mathematics.SignedPermutationTwirl

/-!
# Operators of a quantum lattice system and their supports

A finite set `Λ` of sites; at the site `x` sits a quantum system with the finite orthonormal basis
`Q x`. The basis of the whole system is the set of configurations `∀ x, Q x` (the composition
postulate of `QuantumMechanics/Composite`, for distinguishable parts), and operators are matrices
over configurations with the operator norm. This file contains no physical assumption.

An operator is *supported on* `X` if it has the form `a ⊗ 1`, where `a` acts on the sites of `X`
and `1` on all other sites.

## Main definitions
- `onSites X a`: the operator `a ⊗ 1`
- `IsSupportedOn X A`: `A = a ⊗ 1` for some `a`
- `onSite x a`: an operator of a single site
- `ket σ`: the basis state of the configuration `σ`
- `partialTrace X A`: the normalized partial trace over the sites outside `X`, times `1`

## Main results
- `IsSupportedOn.add`, `.mul`, `.star`, `.smul`, `.sum`, `.mono`: closure properties
- `onSite_apply`, `onSite_mulVec_ket`: an operator of one site in the basis of configurations
- `IsSupportedOn.commute`: operators with disjoint supports commute
- `isSupportedOn_iff_commute`: `A` is supported on `X` exactly if it commutes with every operator
  supported outside `X`
- `norm_sub_partialTrace_le`: if `‖[A, V]‖ ≤ c` for all unitaries `V` supported outside `X`, then
  `‖A - partialTrace X A‖ ≤ c`

## References
- B. Nachtergaele, R. Sims, *Lieb–Robinson bounds in quantum many-body physics*,
  Contemp. Math. 529 (2010)
- S. Bravyi, M. B. Hastings, F. Verstraete, *Lieb-Robinson bounds and the generation of
  correlations and topological quantum order*, Phys. Rev. Lett. 97, 050401 (2006) (partial trace)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} {Q : Λ → Type*}

/-- A configuration of the lattice: a basis state at every site. -/
abbrev Config (Q : Λ → Type*) := ∀ x, Q x

/-- The configurations of the sites in `X`. -/
abbrev Inside (Q : Λ → Type*) (X : Finset Λ) := ∀ x : {x // x ∈ X}, Q x

/-- The configurations of the sites outside `X`. -/
abbrev Outside (Q : Λ → Type*) (X : Finset Λ) := ∀ x : {x // x ∉ X}, Q x

/-- The operators of the lattice system: matrices over the configurations. -/
abbrev Op (Q : Λ → Type*) := Matrix (Config Q) (Config Q) ℂ

variable [DecidableEq Λ]

/-- A configuration is the same as a configuration inside `X` together with one outside `X`. -/
def splitConfig (X : Finset Λ) : Config Q ≃ Inside Q X × Outside Q X :=
  Equiv.piEquivPiSubtypeProd (· ∈ X) Q

variable [Fintype Λ] [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The operator `a ⊗ 1`: `a` acts on the sites of `X`, nothing happens on the other sites. -/
noncomputable def onSites (X : Finset Λ) :
    Matrix (Inside Q X) (Inside Q X) ℂ →⋆ₐ[ℂ] Op Q where
  toFun a := (a ⊗ₖ (1 : Matrix (Outside Q X) (Outside Q X) ℂ)).submatrix (splitConfig X)
    (splitConfig X)
  map_one' := by rw [one_kronecker_one, submatrix_one_equiv]
  map_mul' a b := by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := by rw [zero_kronecker]; rfl
  map_add' a b := by rw [add_kronecker]; rfl
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
    rw [← submatrix_one_equiv (α := ℂ) (splitConfig (Q := Q) X)]
    rfl
  map_star' a := by
    simp only [star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_kronecker,
      conjTranspose_one]

/-- The operator `1 ⊗ w`: `w` acts on the sites outside `X`. -/
noncomputable def onOutside (X : Finset Λ) (w : Matrix (Outside Q X) (Outside Q X) ℂ) : Op Q :=
  ((1 : Matrix (Inside Q X) (Inside Q X) ℂ) ⊗ₖ w).submatrix (splitConfig X) (splitConfig X)

/-- The matrix elements of `a ⊗ 1`. -/
theorem onSites_apply (X : Finset Λ) (a : Matrix (Inside Q X) (Inside Q X) ℂ) (σ τ : Config Q) :
    onSites X a σ τ
      = if (∀ x ∉ X, σ x = τ x) then a (fun x => σ x) (fun x => τ x) else 0 := by
  change a _ _ * (1 : Matrix (Outside Q X) (Outside Q X) ℂ) _ _ = _
  rw [Matrix.one_apply]
  have h : (splitConfig X σ).2 = (splitConfig X τ).2 ↔ ∀ x ∉ X, σ x = τ x :=
    ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.2⟩
  simp only [h, mul_ite, mul_one, mul_zero]
  rfl

/-- **Support**: `A` is supported on `X` if `A = a ⊗ 1` for an operator `a` of the sites in `X`. -/
def IsSupportedOn (X : Finset Λ) (A : Op Q) : Prop := ∃ a, A = onSites X a

variable {X Y : Finset Λ} {A B : Op Q}

/-- `a ⊗ 1` is supported on `X`. -/
theorem isSupportedOn_onSites (a : Matrix (Inside Q X) (Inside Q X) ℂ) :
    IsSupportedOn X (onSites X a) := ⟨a, rfl⟩

/-- Every operator is supported on the set of all sites. -/
theorem isSupportedOn_univ (A : Op Q) : IsSupportedOn univ A := by
  refine ⟨A.submatrix (fun i x => i ⟨x, mem_univ x⟩) (fun i x => i ⟨x, mem_univ x⟩), ?_⟩
  ext σ τ
  simp [onSites_apply]

/-- Zero is supported on every set. -/
theorem IsSupportedOn.zero : IsSupportedOn X (0 : Op Q) := ⟨0, (map_zero _).symm⟩

/-- The identity is supported on every set. -/
theorem IsSupportedOn.one : IsSupportedOn X (1 : Op Q) := ⟨1, (map_one _).symm⟩

/-- Sums of operators supported on `X` are supported on `X`. -/
theorem IsSupportedOn.add (hA : IsSupportedOn X A) (hB : IsSupportedOn X B) :
    IsSupportedOn X (A + B) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨a + b, (map_add _ _ _).symm⟩

/-- Products of operators supported on `X` are supported on `X`. -/
theorem IsSupportedOn.mul (hA : IsSupportedOn X A) (hB : IsSupportedOn X B) :
    IsSupportedOn X (A * B) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨a * b, (map_mul _ _ _).symm⟩

/-- The adjoint of an operator supported on `X` is supported on `X`. -/
theorem IsSupportedOn.star (hA : IsSupportedOn X A) : IsSupportedOn X (star A) := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨Star.star a, (map_star _ _).symm⟩

/-- Multiples of operators supported on `X` are supported on `X`. -/
theorem IsSupportedOn.smul (c : ℂ) (hA : IsSupportedOn X A) : IsSupportedOn X (c • A) := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨c • a, (map_smul _ _ _).symm⟩

/-- Finite sums of operators supported on `X` are supported on `X`. -/
theorem IsSupportedOn.sum {ι : Type*} {s : Finset ι} {f : ι → Op Q}
    (hf : ∀ i ∈ s, IsSupportedOn X (f i)) : IsSupportedOn X (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsSupportedOn X) (fun _ _ => .add) .zero hf

/-- An operator supported on `X` is supported on every larger set. -/
theorem IsSupportedOn.mono (hA : IsSupportedOn X A) (hXY : X ⊆ Y) : IsSupportedOn Y A := by
  obtain ⟨a, rfl⟩ := hA
  refine ⟨Matrix.of fun i j =>
    if (∀ y : {y // y ∈ Y}, y.1 ∉ X → i y = j y)
      then a (fun x => i ⟨x, hXY x.2⟩) (fun x => j ⟨x, hXY x.2⟩) else 0, ?_⟩
  ext σ τ
  have h : (∀ x ∉ X, σ x = τ x)
      ↔ (∀ x ∉ Y, σ x = τ x) ∧ ∀ y : {y // y ∈ Y}, y.1 ∉ X → σ y = τ y := by
    refine ⟨fun h => ⟨fun x hx => h x fun hX => hx (hXY hX), fun y hy => h y hy⟩, fun h x hx => ?_⟩
    by_cases hxY : x ∈ Y
    · exact h.2 ⟨x, hxY⟩ hx
    · exact h.1 x hxY
  simp only [onSites_apply, of_apply, h, ite_and]

/-- The matrix elements of a product of operators with disjoint supports: the operators act on
their own sites independently. -/
theorem onSites_mul_onSites_apply (hXY : Disjoint X Y) (a : Matrix (Inside Q X) (Inside Q X) ℂ)
    (b : Matrix (Inside Q Y) (Inside Q Y) ℂ) (σ τ : Config Q) :
    (onSites X a * onSites Y b) σ τ
      = if (∀ x ∉ X, x ∉ Y → σ x = τ x)
          then a (fun x => σ x) (fun x => τ x) * b (fun y => σ y) (fun y => τ y) else 0 := by
  have hX : ∀ x ∈ X, X.piecewise τ σ x = τ x := fun x hx => by simp [hx]
  have hnX : ∀ x ∉ X, X.piecewise τ σ x = σ x := fun x hx => by simp [hx]
  have hY : ∀ y ∈ Y, y ∉ X := fun y hy hx => Finset.disjoint_left.1 hXY hx hy
  have h1 : ∀ x ∉ X, σ x = X.piecewise τ σ x := fun x hx => (hnX x hx).symm
  have h2 : (fun x : {x // x ∈ X} => X.piecewise τ σ x) = fun x : {x // x ∈ X} => τ x :=
    funext fun x => hX x x.2
  have h3 : (fun y : {y // y ∈ Y} => X.piecewise τ σ y) = fun y : {y // y ∈ Y} => σ y :=
    funext fun y => hnX y (hY y y.2)
  have h4 : (∀ x ∉ Y, X.piecewise τ σ x = τ x) ↔ ∀ x ∉ X, x ∉ Y → σ x = τ x := by
    refine ⟨fun h x hxX hxY => (h1 x hxX).trans (h x hxY), fun h x hxY => ?_⟩
    by_cases hxX : x ∈ X
    · exact hX x hxX
    · exact (hnX x hxX).trans (h x hxX hxY)
  rw [Matrix.mul_apply, Finset.sum_eq_single (X.piecewise τ σ)]
  · rw [onSites_apply, onSites_apply, ite_eq_left h1, h2, h3]
    simp only [h4, mul_ite, mul_zero]
  · intro ρ _ hρ
    rw [onSites_apply, onSites_apply]
    split_ifs with hσρ hρτ
    · refine absurd (funext fun x => ?_) hρ
      by_cases hx : x ∈ X
      · rw [hX x hx]
        exact hρτ x fun hxY => hY x hxY hx
      · rw [hnX x hx]
        exact (hσρ x hx).symm
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · simp

/-- **Operators with disjoint supports commute.** -/
theorem IsSupportedOn.commute (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    (hXY : Disjoint X Y) : Commute A B := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  ext σ τ
  rw [onSites_mul_onSites_apply hXY, onSites_mul_onSites_apply hXY.symm]
  have h : (∀ x ∉ X, x ∉ Y → σ x = τ x) ↔ ∀ x ∉ Y, x ∉ X → σ x = τ x :=
    ⟨fun h x h1 h2 => h x h2 h1, fun h x h1 h2 => h x h2 h1⟩
  simp only [h, mul_comm]

/-- `1 ⊗ w` is supported on the complement of `X`. -/
theorem isSupportedOn_onOutside (w : Matrix (Outside Q X) (Outside Q X) ℂ) :
    IsSupportedOn Xᶜ (onOutside X w) := by
  refine ⟨Matrix.of fun i j => w (fun x => i ⟨x, mem_compl.2 x.2⟩)
    (fun x => j ⟨x, mem_compl.2 x.2⟩), ?_⟩
  ext σ τ
  change (1 : Matrix (Inside Q X) (Inside Q X) ℂ) _ _ * w _ _ = _
  rw [Matrix.one_apply, onSites_apply]
  have h : (splitConfig X σ).1 = (splitConfig X τ).1 ↔ ∀ x ∉ Xᶜ, σ x = τ x := by
    simp only [mem_compl, not_not]
    exact ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.2⟩
  simp only [h, ite_mul, one_mul, zero_mul, of_apply]
  rfl

/-- An operator of the single site `x`. -/
noncomputable def onSite (x : Λ) : Matrix (Q x) (Q x) ℂ →⋆ₐ[ℂ] Op Q :=
  letI : Unique {y // y ∈ ({x} : Finset Λ)} :=
    ⟨⟨⟨x, mem_singleton_self x⟩⟩, fun y => Subtype.ext (mem_singleton.1 y.2)⟩
  let e : Inside Q {x} ≃ Q x := Equiv.piUnique fun y : {y // y ∈ ({x} : Finset Λ)} => Q y
  (onSites {x}).comp
    { toFun := fun a => a.submatrix e e
      map_one' := submatrix_one_equiv e
      map_mul' := fun a b => (submatrix_mul_equiv a b e e e).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one]
        rw [← submatrix_one_equiv (α := ℂ) e]
        rfl
      map_star' := fun a => by simp only [star_eq_conjTranspose, conjTranspose_submatrix] }

/-- An operator of the site `x` is supported on `{x}`. -/
theorem isSupportedOn_onSite (x : Λ) (a : Matrix (Q x) (Q x) ℂ) :
    IsSupportedOn {x} (onSite x a) := ⟨_, rfl⟩

/-- The matrix elements of an operator of one site. -/
theorem onSite_apply (x : Λ) (a : Matrix (Q x) (Q x) ℂ) (σ τ : Config Q) :
    onSite x a σ τ = if (∀ y, y ≠ x → σ y = τ y) then a (σ x) (τ x) else 0 := by
  have h : (∀ y, y ∉ ({x} : Finset Λ) → σ y = τ y) ↔ ∀ y, y ≠ x → σ y = τ y := by
    simp only [mem_singleton]
  refine (onSites_apply {x} _ σ τ).trans ?_
  simp only [h]
  rfl

/-- An operator supported on the single site `x` is `onSite x m` for some matrix `m`. -/
theorem exists_onSite_of_isSupportedOn {x : Λ} {A : Op Q} (hA : IsSupportedOn {x} A) :
    ∃ m : Matrix (Q x) (Q x) ℂ, A = onSite x m := by
  obtain ⟨a, rfl⟩ := hA
  let : Unique {y // y ∈ ({x} : Finset Λ)} :=
    ⟨⟨⟨x, mem_singleton_self x⟩⟩, fun y => Subtype.ext (mem_singleton.1 y.2)⟩
  let e : Inside Q {x} ≃ Q x := Equiv.piUnique fun y : {y // y ∈ ({x} : Finset Λ)} => Q y
  refine ⟨a.submatrix e.symm e.symm, ?_⟩
  change onSites {x} a = onSites {x} ((a.submatrix e.symm e.symm).submatrix e e)
  rw [submatrix_submatrix, e.symm_comp_self, submatrix_id_id]

open scoped Matrix.Norms.L2Operator in
/-- A matrix element of an operator of one site is at most the norm of the operator of the
system. -/
theorem norm_entry_le_norm_onSite [∀ y, Nonempty (Q y)] (x : Λ) (m : Matrix (Q x) (Q x) ℂ)
    (a b : Q x) : ‖m a b‖ ≤ ‖onSite x m‖ := by
  set M := onSite x m with hM
  have ρ : Config Q := fun y => Classical.arbitrary (Q y)
  set σ : Config Q := Function.update ρ x a with hσ
  set τ : Config Q := Function.update ρ x b with hτ
  have h : M σ τ = m a b := by
    rw [hM, onSite_apply, ite_eq_left fun y hy => by
      rw [hσ, hτ, Function.update_of_ne hy, Function.update_of_ne hy]]
    rw [hσ, hτ, Function.update_self, Function.update_self]
  have h1 := (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (EuclideanSpace.single τ 1)
  rw [PiLp.norm_single, norm_one, mul_one, l2_opNorm_toEuclideanCLM] at h1
  refine le_trans ?_ h1
  have h2 : (toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single τ 1)) σ = m a b := by
    change (M *ᵥ Pi.single τ 1) σ = _
    rw [mulVec_single_one, col_apply, h]
  rw [← h2]
  exact PiLp.norm_apply_le _ _

/-- The action of an operator of one part on an arbitrary amplitude. -/
theorem onSite_mulVec_apply (x : Λ) (a : Matrix (Q x) (Q x) ℂ) (v : Config Q → ℂ)
    (s : Config Q) :
    (onSite x a *ᵥ v) s = ∑ q, a (s x) q * v (Function.update s x q) := by
  simp only [mulVec, dotProduct]
  symm
  refine sum_bij_ne_zero (fun q _ _ => Function.update s x q) (fun _ _ _ => mem_univ _)
    (fun q _ _ q' _ _ h1 => Function.update_injective s x h1) (fun t _ ht => ?_) fun q _ _ => ?_
  · have h1 : ∀ y, y ≠ x → s y = t y := by
      by_contra hc
      exact ht (by rw [onSite_apply, ite_eq_right hc, zero_mul])
    have h2 : Function.update s x (t x) = t := by
      funext y
      rcases eq_or_ne y x with rfl | hy
      · rw [Function.update_self]
      · rw [Function.update_of_ne hy, h1 y hy]
    refine ⟨t x, mem_univ _, ?_, h2⟩
    rw [onSite_apply, ite_eq_left h1] at ht
    rwa [h2]
  · rw [onSite_apply, ite_eq_left fun y hy => (Function.update_of_ne hy _ _).symm,
      Function.update_self]

/-! ### Basis states -/

/-- The basis state of the configuration `σ`. -/
def ket {ι : Type*} [DecidableEq ι] (σ : ι) : ι → ℂ := Pi.single σ 1

/-- A basis state is not zero. -/
theorem ket_ne_zero {ι : Type*} [DecidableEq ι] (σ : ι) : ket σ ≠ 0 :=
  fun h => by simpa [ket] using congrFun h σ

/-- The action of an operator of one site on a basis state. -/
theorem onSite_mulVec_ket {m : ℕ} (x : Λ) (a : Matrix (Fin m) (Fin m) ℂ) (σ : Λ → Fin m) :
    onSite (Q := fun _ : Λ => Fin m) x a *ᵥ ket σ
      = ∑ q, a q (σ x) • ket (Function.update σ x q) := by
  funext τ
  rw [ket, mulVec_single_one, Finset.sum_apply]
  simp only [col_apply, onSite_apply, ket, Pi.smul_apply, smul_eq_mul]
  have h : ∀ q, τ = Function.update σ x q ↔ q = τ x ∧ ∀ y, y ≠ x → τ y = σ y := by
    intro q
    rw [Function.eq_update_iff, eq_comm]
  simp only [Pi.single_apply, h, ite_and, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ (τ x), ite_eq_left (mem_univ _)]

/-! ### The partial trace -/

/-- The normalized partial trace of `A` over the sites outside `X`, extended by the identity:
`(tr_out A / dim_out) ⊗ 1`. -/
noncomputable def partialTrace (X : Finset Λ) (A : Op Q) : Op Q :=
  onSites X (Matrix.of fun i j =>
    (∑ p : Outside Q X, A ((splitConfig X).symm (i, p)) ((splitConfig X).symm (j, p)))
      / Fintype.card (Outside Q X))

/-- The partial trace over the outside of `X` is supported on `X`. -/
theorem isSupportedOn_partialTrace (A : Op Q) : IsSupportedOn X (partialTrace X A) := ⟨_, rfl⟩

/-- The partial trace is the average of `V A V†` over a finite family of unitaries `V` supported
outside `X`. -/
theorem sum_conj_onOutside_eq [∀ x, Nonempty (Q x)] (X : Finset Λ) (A : Op Q) :
    ∑ g : (Outside Q X → Bool) × Equiv.Perm (Outside Q X),
        onOutside X (Mathematics.signedPerm g) * A * star (onOutside X (Mathematics.signedPerm g))
      = (Fintype.card ((Outside Q X → Bool) × Equiv.Perm (Outside Q X)) : ℂ)
          • partialTrace X A := by
  set e := splitConfig (Q := Q) X with he
  -- in the coordinates (inside, outside), `V A V†` is the twirl of the blocks of `A`
  have hconj : ∀ (g : (Outside Q X → Bool) × Equiv.Perm (Outside Q X)) i p j q,
      (onOutside X (Mathematics.signedPerm g) * A
        * star (onOutside X (Mathematics.signedPerm g))) (e.symm (i, p)) (e.symm (j, q))
      = (Mathematics.signedPerm g * (Matrix.of fun r s => A (e.symm (i, r)) (e.symm (j, s)))
          * (Mathematics.signedPerm g)ᴴ) p q := by
    intro g i p j q
    set U := Mathematics.signedPerm g
    have hA : A = (A.submatrix e.symm e.symm).submatrix e e := by
      ext a b
      simp
    have h : onOutside X U * A * star (onOutside X U)
        = (((1 : Matrix (Inside Q X) (Inside Q X) ℂ) ⊗ₖ U) * A.submatrix e.symm e.symm
            * ((1 : Matrix (Inside Q X) (Inside Q X) ℂ) ⊗ₖ Uᴴ)).submatrix e e := by
      conv_lhs => rw [hA]
      rw [onOutside, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_kronecker,
        conjTranspose_one, ← he, submatrix_mul_equiv, submatrix_mul_equiv]
    rw [h, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, submatrix_apply, of_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      mem_univ, ite_true]
  ext σ τ
  obtain ⟨⟨i, p⟩, rfl⟩ := e.symm.surjective σ
  obtain ⟨⟨j, q⟩, rfl⟩ := e.symm.surjective τ
  rw [Matrix.sum_apply]
  simp only [hconj]
  rw [Mathematics.sum_signedPerm_conj, Matrix.smul_apply, smul_eq_mul, partialTrace]
  congr 1
  change _ = (Matrix.of fun i j => (∑ p : Outside Q X, A (e.symm (i, p)) (e.symm (j, p)))
      / Fintype.card (Outside Q X)) (e (e.symm (i, p))).1 (e (e.symm (j, q))).1
    * (1 : Matrix (Outside Q X) (Outside Q X) ℂ) (e (e.symm (i, p))).2 (e (e.symm (j, q))).2
  simp only [e.apply_symm_apply, Matrix.one_apply, of_apply, mul_ite, mul_one, mul_zero,
    Matrix.trace, diag_apply]

/-- **Approximation by the partial trace**: if `‖[A, V]‖ ≤ c` for every unitary `V` supported
outside `X`, then `A` is within `c` of an operator supported on `X`, namely its partial trace. -/
theorem norm_sub_partialTrace_le {c : ℝ}
    (h : ∀ V ∈ unitary (Op Q), IsSupportedOn Xᶜ V → ‖A * V - V * A‖ ≤ c) :
    ‖A - partialTrace X A‖ ≤ c := by
  rcases isEmpty_or_nonempty (Config Q) with _ | ⟨⟨σ⟩⟩
  · rw [Subsingleton.elim (A - partialTrace X A) 0, norm_zero]
    simpa using h 1 (one_mem _) .one
  have : ∀ x, Nonempty (Q x) := fun x => ⟨σ x⟩
  set V : (Outside Q X → Bool) × Equiv.Perm (Outside Q X) → Op Q :=
    fun g => onOutside X (Mathematics.signedPerm g) with hV
  have hunit : ∀ g, V g ∈ unitary (Op Q) := by
    intro g
    have hg := Mathematics.signedPerm_mem_unitary g
    rw [Unitary.mem_iff, star_eq_conjTranspose] at hg ⊢
    have key : ∀ a b : Matrix (Outside Q X) (Outside Q X) ℂ, a * b = 1 →
        (((1 : Matrix (Inside Q X) (Inside Q X) ℂ) ⊗ₖ a).submatrix (splitConfig (Q := Q) X)
            (splitConfig (Q := Q) X))
          * (((1 : Matrix (Inside Q X) (Inside Q X) ℂ) ⊗ₖ b).submatrix (splitConfig (Q := Q) X)
            (splitConfig (Q := Q) X)) = 1 := by
      intro a b hab
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, hab, one_kronecker_one,
        submatrix_one_equiv]
    simp only [hV, onOutside, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
    exact ⟨key _ _ hg.1, key _ _ hg.2⟩
  have hterm : ∀ g, ‖A - V g * A * star (V g)‖ ≤ c := by
    intro g
    have h1 : A - V g * A * star (V g) = (A * V g - V g * A) * star (V g) := by
      rw [sub_mul, mul_assoc A, Unitary.mul_star_self_of_mem (hunit g), mul_one]
    rw [h1, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hunit g))]
    exact h _ (hunit g) (isSupportedOn_onOutside _)
  set n := Fintype.card ((Outside Q X → Bool) × Equiv.Perm (Outside Q X)) with hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : (n : ℂ) • (A - partialTrace X A) = ∑ g, (A - V g * A * star (V g)) := by
    rw [smul_sub, ← sum_conj_onOutside_eq, sum_sub_distrib, sum_const, card_univ, ← hn,
      Nat.cast_smul_eq_nsmul]
  have hle : (n : ℝ) * ‖A - partialTrace X A‖ ≤ n * c := by
    calc (n : ℝ) * ‖A - partialTrace X A‖ = ‖(n : ℂ) • (A - partialTrace X A)‖ := by
          rw [norm_smul, Complex.norm_natCast]
      _ ≤ ∑ g, ‖A - V g * A * star (V g)‖ := hsum ▸ norm_sum_le _ _
      _ ≤ n * c := (sum_le_sum fun g _ => hterm g).trans_eq (by
          rw [sum_const, card_univ, ← hn, nsmul_eq_mul])
  exact le_of_mul_le_mul_left hle (by positivity)

/-- **Support as commutation**: `A` is supported on `X` exactly if it commutes with every operator
supported on the other sites. -/
theorem isSupportedOn_iff_commute :
    IsSupportedOn X A ↔ ∀ B : Op Q, IsSupportedOn Xᶜ B → Commute A B := by
  refine ⟨fun hA B hB => hA.commute hB disjoint_compl_right, fun h => ?_⟩
  have h0 : ‖A - partialTrace X A‖ ≤ 0 :=
    norm_sub_partialTrace_le fun V _ hV => by rw [(h V hV).eq, sub_self, norm_zero]
  rw [norm_le_zero_iff, sub_eq_zero] at h0
  rw [h0]
  exact isSupportedOn_partialTrace A

end PhysicsMath.QuantumMechanics.ManyBody
