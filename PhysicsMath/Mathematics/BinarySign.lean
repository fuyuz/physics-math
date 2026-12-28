module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Linear algebra over the field with two elements

The sign `(-1)^x` of a bit, character sums, and the duality between the range of a matrix and the
kernel of its transpose. Pure mathematics; no physical assumption is used.

## Main definitions
- `binSign`: the character `x ↦ (-1)^x` of `ZMod 2`

## Main results
- `sum_binSign_dotProduct`: `∑_a (-1)^(a·b) = 2^n δ_(b0)`
- `sum_submodule_binSign`: the sum over a subspace
- `mem_range_mulVecLin_iff`: `v = M x` for some `x` iff `w·v = 0` whenever `w M = 0`
- `natCard_range_vecMulLinear`: a matrix and its transpose have ranges of the same size
- `natCard_ker_mul_natCard_range`: rank and nullity, counted in elements
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

/-- The sign `(-1)^x` of a bit. -/
noncomputable def binSign : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (ζ := -1) neg_one_sq

@[simp]
theorem binSign_one : binSign 1 = -1 := by
  have h := AddChar.zmodChar_apply' (C := ℂ) (n := 2) (ζ := -1) neg_one_sq 1
  rwa [Nat.cast_one, pow_one] at h

theorem binSign_eq_ite (x : ZMod 2) : binSign x = if x = 0 then 1 else -1 := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
  · simp
  · simp

@[simp]
theorem binSign_mul_self (x : ZMod 2) : binSign x * binSign x = 1 := by
  rw [binSign_eq_ite]
  split_ifs <;> ring

@[simp]
theorem star_binSign (x : ZMod 2) : star (binSign x) = binSign x := by
  rw [binSign_eq_ite]
  split_ifs <;> simp

theorem binSign_ne_zero (x : ZMod 2) : binSign x ≠ 0 := by
  rw [binSign_eq_ite]
  split_ifs <;> norm_num

theorem binSign_eq_one_iff (x : ZMod 2) : binSign x = 1 ↔ x = 0 := by
  rw [binSign_eq_ite]
  split_ifs with h
  · simp [h]
  · exact iff_of_false (by norm_num) h

variable {m n : Type*}

theorem add_self_binary (a : n → ZMod 2) : a + a = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (a i)

theorem neg_binary (a : n → ZMod 2) : -a = a :=
  neg_eq_of_add_eq_zero_left (add_self_binary a)

theorem sub_binary (a b : n → ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_binary]

theorem eq_add_binary_iff (a b c : n → ZMod 2) : a = b + c ↔ c = a + b := by
  rw [← sub_binary a b, eq_sub_iff_add_eq, add_comm c b, eq_comm]

variable [Fintype m] [Fintype n]

/-- The character `g ↦ (-1)^(s·g)` of a subspace. -/
noncomputable def binCharacter (W : Submodule (ZMod 2) (n → ZMod 2)) (s : n → ZMod 2) :
    AddChar W ℂ where
  toFun g := binSign (s ⬝ᵥ (g : n → ZMod 2))
  map_zero_eq_one' := by simp
  map_add_eq_mul' g h := by
    rw [Submodule.coe_add, dotProduct_add, AddChar.map_add_eq_mul]

/-- **Orthogonality**: the sum of `(-1)^(s·g)` over a subspace is its size if `s` is orthogonal
to it, and zero otherwise. -/
theorem sum_submodule_binSign (W : Submodule (ZMod 2) (n → ZMod 2)) [Fintype W]
    (s : n → ZMod 2) [Decidable (∀ g ∈ W, s ⬝ᵥ g = 0)] :
    ∑ g : W, binSign (s ⬝ᵥ (g : n → ZMod 2))
      = if (∀ g ∈ W, s ⬝ᵥ g = 0) then (Fintype.card W : ℂ) else 0 := by
  classical
  have h : (binCharacter W s = 0) ↔ ∀ g ∈ W, s ⬝ᵥ g = 0 := by
    rw [AddChar.eq_zero_iff]
    refine ⟨fun h g hg => (binSign_eq_one_iff _).1 (h ⟨g, hg⟩), fun h g => ?_⟩
    exact (binSign_eq_one_iff _).2 (h g g.2)
  change ∑ g, binCharacter W s g = _
  rw [AddChar.sum_eq_ite]
  simp only [h]

/-- `sum_submodule_binSign` for a subspace given by a predicate. -/
theorem sum_filter_binSign (W : Submodule (ZMod 2) (n → ZMod 2)) (s : n → ZMod 2)
    (P : (n → ZMod 2) → Prop) [DecidablePred P] [Fintype (n → ZMod 2)]
    [Decidable (∀ g ∈ W, s ⬝ᵥ g = 0)] (hP : ∀ g, P g ↔ g ∈ W) :
    ∑ g ∈ univ.filter P, binSign (s ⬝ᵥ g)
      = if (∀ g ∈ W, s ⬝ᵥ g = 0) then (Nat.card W : ℂ) else 0 := by
  classical
  rw [sum_subtype (p := (· ∈ W)) (univ.filter P) (fun g => by simp [hP]),
    sum_submodule_binSign, Nat.card_eq_fintype_card]

/-- `∑_a (-1)^(a·b) = 2^n δ_(b0)`. -/
theorem sum_binSign_dotProduct [DecidableEq n] (b : n → ZMod 2) :
    ∑ a : n → ZMod 2, binSign (a ⬝ᵥ b) = if b = 0 then (2 : ℂ) ^ Fintype.card n else 0 := by
  classical
  split_ifs with hb
  · simp [hb]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    have hi1 : b i = 1 := by
      have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h _ hi
    have h : ∑ a : n → ZMod 2, binSign (a ⬝ᵥ b)
        = ∑ a : n → ZMod 2, binSign ((a + Pi.single i 1) ⬝ᵥ b) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun a => binSign (a ⬝ᵥ b)).symm
    simp only [add_dotProduct, single_dotProduct, one_mul, hi1, AddChar.map_add_eq_mul,
      binSign_one, mul_neg_one, sum_neg_distrib] at h
    exact CharZero.eq_neg_self_iff.1 h

/-- **Duality**: `v` is in the range of `M` iff it is orthogonal to every `w` with `w M = 0`. -/
theorem mem_range_mulVecLin_iff {K : Type*} [Field K] [DecidableEq m] (M : Matrix m n K)
    (v : m → K) :
    v ∈ LinearMap.range M.mulVecLin ↔ ∀ w, w ᵥ* M = 0 → w ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ w hw
    rw [mulVecLin_apply, dotProduct_mulVec, hw, zero_dotProduct]
  · intro h
    by_contra hv
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    set w : m → K := fun i => f (Pi.single i 1) with hw
    have hfw : ∀ u : m → K, f u = w ⬝ᵥ u := by
      intro u
      conv_lhs => rw [pi_eq_sum_univ' u]
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    refine hfv ((hfw v).trans (h w ?_))
    funext j
    classical
    have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
    have h0 : f (M *ᵥ Pi.single j 1) = 0 := by
      have := Submodule.mem_map_of_mem (f := f) hmem
      rwa [hf, Submodule.mem_bot] at this
    rw [hfw, dotProduct_mulVec, dotProduct_single_one] at h0
    exact h0

/-- **Duality** for the transpose: `v = u M` for some `u` iff `v` is orthogonal to every `w` with
`M w = 0`. -/
theorem mem_range_vecMulLinear_iff {K : Type*} [Field K] [DecidableEq n] (M : Matrix m n K)
    (v : n → K) :
    v ∈ LinearMap.range M.vecMulLinear ↔ ∀ w, M *ᵥ w = 0 → v ⬝ᵥ w = 0 := by
  have h : M.vecMulLinear = Mᵀ.mulVecLin :=
    LinearMap.ext fun u => (mulVec_transpose M u).symm
  rw [h, mem_range_mulVecLin_iff]
  simp only [vecMul_transpose, dotProduct_comm v]

/-- **Rank and nullity**, counted in elements. -/
theorem natCard_ker_mul_natCard_range {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) = Nat.card M := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f),
    Nat.card_congr f.quotKerEquivRange.toEquiv]

/-- A matrix and its transpose over `ZMod 2` have ranges with the same number of elements. -/
theorem natCard_range_vecMulLinear (M : Matrix m n (ZMod 2)) :
    Nat.card (LinearMap.range M.vecMulLinear) = Nat.card (LinearMap.range M.mulVecLin) := by
  have h : M.vecMulLinear = Mᵀ.mulVecLin :=
    LinearMap.ext fun u => (mulVec_transpose M u).symm
  have hr : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin)
      = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := by
    classical
    have h1 : M.rank = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := by
      rw [M.rank_eq_finrank_range_toLin (Pi.basisFun (ZMod 2) m) (Pi.basisFun (ZMod 2) n),
        Matrix.toLin_eq_toLin', toLin'_apply']
    have h2 : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := by
      rw [Mᵀ.rank_eq_finrank_range_toLin (Pi.basisFun (ZMod 2) n) (Pi.basisFun (ZMod 2) m),
        Matrix.toLin_eq_toLin', toLin'_apply']
    rw [← h1, ← h2, rank_transpose]
  rw [h, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range M.mulVecLin), hr]

end PhysicsMath.Mathematics
