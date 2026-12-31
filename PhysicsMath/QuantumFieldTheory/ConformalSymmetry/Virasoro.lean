module

public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# Conformal transformations of the plane: the algebras of Witt and Virasoro

The infinitesimal conformal transformations of one complex variable are the vector fields
`ℓ_m = -z^(m+1) d/dz`. They satisfy `[ℓ_m, ℓ_n] = (m - n) ℓ_(m+n)` (Witt's algebra). In a quantum
theory the symmetry is realized only up to a phase, so that the algebra may get a central term. Here
all central terms are classified: up to a change of basis there is a one-parameter family,
`(c/12)(m³ - m) δ_(m+n,0)`, and `c` is the central charge (Virasoro's algebra).

## Physical assumptions
None: these are statements about Lie algebras. That a quantum theory realizes the conformal
transformations by a central extension is a matter of interpretation.

## Main definitions
- `Witt K`: Witt's algebra, with the basis `wittBasis K m`
- `wittRep K`: its realization by vector fields on formal Laurent series
- `IsWittCocycle γ`: the condition on a central term
- `virasoroCocycle c m n`: `(c/12)(m³ - m) δ_(m+n,0)`
- `Virasoro K`: Virasoro's algebra, the central extension with the central charge as a basis element
- `VirasoroRep V c`: operators `L n` on `V` with the relations of Virasoro's algebra

## Main results
- `wittRep_wittBasis`, `wittRep_injective`
- `isWittCocycle_virasoroCocycle`
- `IsWittCocycle.existsUnique`: every central term is `virasoroCocycle c` for exactly one `c`,
  plus a change of the basis of the form `ℓ_m ↦ ℓ_m + f(m)`
- `Virasoro.lie_gen`, `Virasoro.lie_charge`
- `VirasoroRep.toLieHom`: a `VirasoroRep` is a representation of Virasoro's algebra

## Not covered
The global conformal group, the two copies of the algebra of a theory in two dimensions, Verma
modules.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970)
- A. A. Belavin, A. M. Polyakov, A. B. Zamolodchikov, *Infinite conformal symmetry in
  two-dimensional quantum field theory*, Nucl. Phys. B **241**, 333 (1984)
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open Finsupp LieModule.Cohomology LieAlgebra

variable (K : Type*) [Field K]

/-! ### Witt's algebra -/

/-- **Witt's algebra**: finite linear combinations of the `ℓ_m`, `m ∈ ℤ`. -/
def Witt := ℤ →₀ K

instance : AddCommGroup (Witt K) := inferInstanceAs (AddCommGroup (ℤ →₀ K))

instance : Module K (Witt K) := inferInstanceAs (Module K (ℤ →₀ K))

/-- The basis element `ℓ_m`. -/
def wittBasis (m : ℤ) : Witt K := Finsupp.single m 1

/-- A linear map on Witt's algebra is determined by its values on the `ℓ_m`. -/
theorem wittHom_ext {M : Type*} [AddCommGroup M] [Module K M] {f g : Witt K →ₗ[K] M}
    (h : ∀ m, f (wittBasis K m) = g (wittBasis K m)) : f = g :=
  Finsupp.lhom_ext' fun m => LinearMap.ext_ring (h m)

/-- The linear map on Witt's algebra with the value `v m` on `ℓ_m`. -/
def wittLift {M : Type*} [AddCommGroup M] [Module K M] (v : ℤ → M) :
    Witt K →ₗ[K] M :=
  Finsupp.linearCombination K v

@[simp]
theorem wittLift_basis {M : Type*} [AddCommGroup M] [Module K M] (v : ℤ → M) (m : ℤ) :
    wittLift K v (wittBasis K m) = v m :=
  (Finsupp.linearCombination_single K 1 m).trans (one_smul _ _)

/-- Induction over the linear combinations of the `ℓ_m`. -/
@[elab_as_elim]
theorem wittInduction {P : Witt K → Prop} (x : Witt K) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (basis : ∀ (m : ℤ) (t : K), P (t • wittBasis K m)) :
    P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single m t =>
    have h : t • wittBasis K m = (Finsupp.single m t : ℤ →₀ K) :=
      Finsupp.smul_single_one m t
    exact h ▸ basis m t

/-- The bracket of Witt's algebra: `[ℓ_m, ℓ_n] = (m - n) ℓ_(m+n)`. -/
def wittBracket : Witt K →ₗ[K] Witt K →ₗ[K] Witt K :=
  wittLift K fun m => wittLift K fun n => ((m : K) - n) • wittBasis K (m + n)

/-- The vector field `ℓ_m = -z^(m+1) d/dz` as an operator on formal Laurent series, which are
given by their coefficients `f j` of `z^j`: it takes `z^k` to `-k z^(m+k)`. -/
def vectorField (m : ℤ) : Module.End K (ℤ → K) where
  toFun f j := -((j - m : ℤ) : K) * f (j - m)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply, mul_add]
  map_smul' a f := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem vectorField_apply (m : ℤ) (f : ℤ → K) (j : ℤ) :
    vectorField K m f j = -((j - m : ℤ) : K) * f (j - m) :=
  rfl

/-- The realization of Witt's algebra by vector fields. -/
def wittRep : Witt K →ₗ[K] Module.End K (ℤ → K) := wittLift K (vectorField K)

/-- `ℓ_m` acts on `z^k` as `-z^(m+1) d/dz`. -/
theorem wittRep_wittBasis (m k : ℤ) :
    wittRep K (wittBasis K m) (Pi.single k 1) = -(k : K) • Pi.single (m + k) 1 := by
  rw [wittRep, wittLift_basis]
  funext j
  rw [vectorField_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = m + k
  · subst h
    rw [add_sub_cancel_left, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), mul_zero, mul_zero]

/-- The commutator of two vector fields. -/
private theorem vectorField_comm (m n : ℤ) :
    vectorField K m * vectorField K n - vectorField K n * vectorField K m
      = ((m : K) - n) • vectorField K (m + n) := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, vectorField_apply]
  rw [show j - m - n = j - (m + n) by ring, show j - n - m = j - (m + n) by ring]
  push_cast
  ring

private theorem wittRep_bracket (x y : Witt K) :
    wittRep K (wittBracket K x y) = wittRep K x * wittRep K y - wittRep K y * wittRep K x := by
  have h : (wittBracket K).compr₂ (wittRep K)
      + ((LinearMap.mul K (Module.End K (ℤ → K))).compl₁₂ (wittRep K) (wittRep K)).flip
      = (LinearMap.mul K (Module.End K (ℤ → K))).compl₁₂ (wittRep K) (wittRep K) := by
    refine wittHom_ext K fun m => wittHom_ext K fun n => ?_
    simp only [LinearMap.add_apply, LinearMap.compr₂_apply, wittBracket, wittLift_basis, map_smul,
      LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', wittRep]
    rw [← vectorField_comm K m n]
    exact sub_add_cancel _ _
  exact eq_sub_of_add_eq (LinearMap.congr_fun₂ h x y)

/-- The realization by vector fields is faithful. -/
theorem wittRep_injective [CharZero K] : Function.Injective (wittRep K) := by
  refine (injective_iff_map_eq_zero (wittRep K)).2 fun x hx => ?_
  have key : ∀ m : ℤ, (LinearMap.proj (R := K) (φ := fun _ : ℤ => K) (m + 1)).comp
      ((LinearMap.applyₗ (Pi.single 1 1)).comp (wittRep K)) 
      = -(FunLike.evalLinearMap K (ℤ →₀ K) m : Witt K →ₗ[K] K) := fun m => by
    refine wittHom_ext K fun k => ?_
    change wittRep K (wittBasis K k) (Pi.single 1 1) (m + 1) = -(Finsupp.single k (1 : K) m)
    rw [wittRep_wittBasis, Int.cast_one, neg_smul, one_smul, Pi.neg_apply]
    refine congrArg _ ?_
    by_cases h : k = m
    · subst h
      rw [Pi.single_eq_same, Finsupp.single_eq_same]
    · rw [Pi.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (Ne.symm h)]
  refine Finsupp.ext (M := K) (f := (show ℤ →₀ K from x)) (g := 0) fun m => ?_
  have h := LinearMap.congr_fun (key m) x
  change wittRep K x (Pi.single 1 1) (m + 1) = -(show ℤ →₀ K from x) m at h
  rw [hx, LinearMap.zero_apply, Pi.zero_apply, zero_eq_neg] at h
  exact h

instance [CharZero K] : LieRing (Witt K) where
  bracket x y := wittBracket K x y
  add_lie x y z := by
    change wittBracket K (x + y) z = wittBracket K x z + wittBracket K y z
    rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (wittBracket K x) y z
  lie_self x := wittRep_injective K <| by
    change wittRep K (wittBracket K x x) = wittRep K 0
    rw [wittRep_bracket, map_zero]
    exact sub_self _
  leibniz_lie x y z := wittRep_injective K <| by
    change wittRep K (wittBracket K x (wittBracket K y z))
      = wittRep K (wittBracket K (wittBracket K x y) z + wittBracket K y (wittBracket K x z))
    simp only [map_add, wittRep_bracket, mul_sub, sub_mul, mul_assoc]
    abel

instance [CharZero K] : LieAlgebra K (Witt K) where
  lie_smul c x y := map_smul (wittBracket K x) c y

variable {K}

/-- `[ℓ_m, ℓ_n] = (m - n) ℓ_(m+n)`. -/
theorem lie_wittBasis [CharZero K] (m n : ℤ) :
    ⁅wittBasis K m, wittBasis K n⁆ = ((m : K) - n) • wittBasis K (m + n) := by
  change wittBracket K (wittBasis K m) (wittBasis K n) = _
  rw [wittBracket, wittLift_basis, wittLift_basis]

/-! ### Central terms -/

/-- A **central term** for Witt's algebra: `γ m n` is added to `[ℓ_m, ℓ_n]` as a multiple of a
central element. It has to be antisymmetric and to satisfy the Jacobi identity. -/
structure IsWittCocycle (γ : ℤ → ℤ → K) : Prop where
  antisymm : ∀ m n : ℤ, γ n m = -γ m n
  jacobi : ∀ m n k : ℤ, ((m : K) - n) * γ (m + n) k + ((n : K) - k) * γ (n + k) m
    + ((k : K) - m) * γ (k + m) n = 0

/-- The central term of Virasoro, `(c/12)(m³ - m) δ_(m+n,0)`. -/
def virasoroCocycle (c : K) (m n : ℤ) : K :=
  if m + n = 0 then c / 12 * ((m : K) ^ 3 - m) else 0

theorem isWittCocycle_virasoroCocycle [CharZero K] (c : K) :
    IsWittCocycle (virasoroCocycle c) := by
  refine ⟨fun m n => ?_, fun m n k => ?_⟩
  · unfold virasoroCocycle
    by_cases h : m + n = 0
    · obtain rfl : n = -m := by omega
      rw [ite_eq_left (by omega), ite_eq_left h]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right h, neg_zero]
  · unfold virasoroCocycle
    by_cases h : m + n + k = 0
    · obtain rfl : k = -m - n := by omega
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- A central term that vanishes on `(0, m)` and on `(1, -1)` vanishes unless `m + n = 0`, where it
is proportional to `m³ - m`. -/
private theorem eq_virasoroCocycle_of_normalized [CharZero K] {γ : ℤ → ℤ → K}
    (h : IsWittCocycle γ) (h0 : ∀ m, γ 0 m = 0) (h1 : γ 1 (-1) = 0) (m n : ℤ) :
    γ m n = virasoroCocycle (2 * γ 2 (-2)) m n := by
  have h0' : ∀ m, γ m 0 = 0 := fun m => by rw [h.antisymm, h0, neg_zero]
  unfold virasoroCocycle
  split_ifs with hmn
  swap
  · have := h.jacobi m n 0
    rw [h0', add_zero, zero_add, h.antisymm m n] at this
    have h2 : ((m + n : ℤ) : K) * γ m n = 0 := by
      push_cast
      linear_combination -this
    exact (mul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 hmn)
  obtain rfl : n = -m := by omega
  -- the recursion `(m - 1) g(m+1) = (m + 2) g(m)` for `g m = γ m (-m)`
  have rec_ : ∀ m : ℤ, ((m : K) - 1) * γ (m + 1) (-(m + 1)) = ((m : K) + 2) * γ m (-m) := by
    intro m
    have := h.jacobi m 1 (-m - 1)
    rw [show (1 : ℤ) + (-m - 1) = -m by ring, show -m - 1 + m = -1 by ring,
      h.antisymm m (-m), h.antisymm 1 (-1), h1] at this
    rw [show -(m + 1) = -m - 1 by ring]
    push_cast at this
    linear_combination this
  have nat : ∀ k : ℕ, γ (k + 2) (-(k + 2))
      = 2 * γ 2 (-2) / 12 * ((((k : ℤ) + 2 : ℤ) : K) ^ 3 - (((k : ℤ) + 2 : ℤ) : K)) := by
    intro k
    induction k with
    | zero =>
      push_cast
      ring
    | succ k ih =>
      have r := rec_ (k + 2)
      have e : (((k : ℤ) + 2 : ℤ) : K) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (show ((k : ℤ) + 2) ≠ 1 by omega)
      refine mul_left_cancel₀ e ?_
      rw [show (((k + 1 : ℕ) : ℤ) + 2) = (k : ℤ) + 2 + 1 by push_cast; ring, r, ih]
      push_cast
      ring
  have pos : ∀ m : ℤ, 0 ≤ m → γ m (-m) = 2 * γ 2 (-2) / 12 * ((m : K) ^ 3 - m) := by
    intro m hm
    obtain rfl | rfl | h2 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    · rw [neg_zero, h0]
      simp
    · rw [h1]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨(m - 2).toNat, by omega⟩
      exact nat k
  rcases le_total 0 m with hm | hm
  · exact pos m hm
  · have := pos (-m) (by omega)
    rw [neg_neg, h.antisymm] at this
    push_cast at this
    linear_combination -this

/-- **The central terms of Witt's algebra**: every central term is Virasoro's for exactly one
central charge `c`, up to the coboundary `(m - n) f(m + n)` of a shift `ℓ_m ↦ ℓ_m + f(m)`. -/
theorem IsWittCocycle.existsUnique [CharZero K] {γ : ℤ → ℤ → K} (h : IsWittCocycle γ) :
    ∃! c : K, ∃ f : ℤ → K, ∀ m n,
      γ m n = virasoroCocycle c m n + ((m : K) - n) * f (m + n) := by
  set f : ℤ → K := fun n => if n = 0 then γ 1 (-1) / 2 else -γ 0 n / n with hf
  set γ' : ℤ → ℤ → K := fun m n => γ m n - ((m : K) - n) * f (m + n) with hγ'
  have h00 : γ 0 0 = 0 := by
    have := h.antisymm 0 0
    have h2 : (2 : K) * γ 0 0 = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h' : IsWittCocycle γ' := by
    refine ⟨fun m n => ?_, fun m n k => ?_⟩
    · simp only [hγ', add_comm n m, h.antisymm m n]
      ring
    · simp only [hγ']
      rw [show n + k + m = m + n + k by ring, show k + m + n = m + n + k by ring]
      push_cast
      linear_combination h.jacobi m n k
  have z : ∀ m, γ' 0 m = 0 := fun m => by
    by_cases hm : m = 0
    · simp [hγ', hm, h00]
    · have : (m : K) ≠ 0 := Int.cast_ne_zero.2 hm
      simp only [hγ', zero_add, hf, ite_eq_right hm, Int.cast_zero, zero_sub]
      field_simp
      ring
  have o : γ' 1 (-1) = 0 := by
    simp only [hγ', hf, add_neg_cancel, ite_true]
    push_cast
    ring
  refine ⟨2 * γ' 2 (-2), ⟨f, fun m n => ?_⟩, fun c ⟨g, hg⟩ => ?_⟩
  · rw [← eq_virasoroCocycle_of_normalized h' z o m n]
    simp only [hγ']
    ring
  · have key : ∀ m n, virasoroCocycle c m n - virasoroCocycle (2 * γ' 2 (-2)) m n
        = ((m : K) - n) * (f (m + n) - g (m + n)) := fun m n => by
      rw [← eq_virasoroCocycle_of_normalized h' z o m n]
      simp only [hγ']
      linear_combination -hg m n
    have a := key 1 (-1)
    have b := key 2 (-2)
    simp only [virasoroCocycle, show (1 : ℤ) + -1 = 0 by rfl, show (2 : ℤ) + -2 = 0 by rfl,
      ite_true] at a b
    push_cast at a b
    have d : f 0 - g 0 = 0 := by
      have h2 : (2 : K) * (f 0 - g 0) = 0 := by linear_combination -a
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [d, mul_zero] at b
    linear_combination 2 * b

/-! ### Virasoro's algebra -/

section Virasoro

variable (K) [CharZero K]

/-- Virasoro's central term with `c = 1` as a bilinear form on Witt's algebra. -/
def virasoroForm :
    Witt K →ₗ[K] Witt K →ₗ[K] TrivialLieModule K (Witt K) K :=
  wittLift K fun m => wittLift K fun n =>
    (TrivialLieModule.equiv K (Witt K) K).symm (virasoroCocycle 1 m n)

omit [CharZero K] in
theorem virasoroForm_basis (m n : ℤ) :
    virasoroForm K (wittBasis K m) (wittBasis K n)
      = (TrivialLieModule.equiv K (Witt K) K).symm (virasoroCocycle 1 m n) := by
  rw [virasoroForm, wittLift_basis, wittLift_basis]

theorem virasoroForm_skew : (virasoroForm K).flip = -virasoroForm K := by
  refine wittHom_ext K fun n => wittHom_ext K fun m => ?_
  rw [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply, virasoroForm_basis,
    virasoroForm_basis, (isWittCocycle_virasoroCocycle 1).antisymm n m, map_neg]

/-- Virasoro's central term as a 2-cocycle of Witt's algebra. -/
def virasoroTwoCocycle :
    twoCocycle K (Witt K) (TrivialLieModule K (Witt K) K) := by
  refine ⟨⟨virasoroForm K, fun x => ?_⟩, ?_⟩
  · have h : virasoroForm K x x = -virasoroForm K x x :=
      LinearMap.congr_fun₂ (virasoroForm_skew K) x x
    have h2 : (2 : K) • virasoroForm K x x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    -- the identity is trilinear, so it suffices to check it on the basis
    change virasoroForm K x ⁅y, z⁆
      = virasoroForm K ⁅x, y⁆ z + virasoroForm K y ⁅x, z⁆
    set B := virasoroForm K with hB
    have key : ∀ i j k : ℤ, B (wittBasis K i) ⁅wittBasis K j, wittBasis K k⁆
        = B ⁅wittBasis K i, wittBasis K j⁆ (wittBasis K k)
          + B (wittBasis K j) ⁅wittBasis K i, wittBasis K k⁆ := by
      intro i j k
      simp only [lie_wittBasis, map_smul, LinearMap.smul_apply, hB, virasoroForm_basis]
      simp only [← map_smul, ← map_add]
      refine congrArg _ ?_
      have h := (isWittCocycle_virasoroCocycle (1 : K)).jacobi i j k
      have s1 := (isWittCocycle_virasoroCocycle (1 : K)).antisymm i (j + k)
      have s2 := (isWittCocycle_virasoroCocycle (1 : K)).antisymm j (k + i)
      rw [add_comm i k]
      simp only [smul_eq_mul]
      linear_combination -h + ((j : K) - k) * s1 + ((k : K) - i) * s2
    have hx : ∀ i j : ℤ, ∀ z : Witt K, B (wittBasis K i) ⁅wittBasis K j, z⁆
        = B ⁅wittBasis K i, wittBasis K j⁆ z + B (wittBasis K j) ⁅wittBasis K i, z⁆ := by
      intro i j z
      induction z using wittInduction with
      | zero => simp only [lie_zero, map_zero, add_zero]
      | add a b ha hb =>
        simp only [lie_add, map_add, ha, hb]
        abel
      | basis k t =>
        simp only [lie_smul, map_smul]
        rw [key i j k, smul_add]
    have hy : ∀ i : ℤ, ∀ y z : Witt K, B (wittBasis K i) ⁅y, z⁆
        = B ⁅wittBasis K i, y⁆ z + B y ⁅wittBasis K i, z⁆ := by
      intro i y z
      induction y using wittInduction with
      | zero => simp only [zero_lie, lie_zero, map_zero, LinearMap.zero_apply, add_zero]
      | add a b ha hb =>
        simp only [add_lie, lie_add, map_add, LinearMap.add_apply, ha, hb]
        abel
      | basis j t =>
        simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, hx i j, smul_add]
    induction x using wittInduction with
    | zero => simp only [zero_lie, map_zero, LinearMap.zero_apply, add_zero]
    | add a b ha hb =>
      simp only [add_lie, map_add, LinearMap.add_apply, ha, hb]
      abel
    | basis i t =>
      simp only [smul_lie, map_smul, LinearMap.smul_apply, hy i y z, smul_add]

/-- **Virasoro's algebra**: the central extension of Witt's algebra. -/
abbrev Virasoro := ofTwoCocycle (virasoroTwoCocycle K)

namespace Virasoro

/-- The element of `Virasoro K` with the given components along Witt's algebra and the centre. -/
def mk (x : Witt K) (a : K) : Virasoro K :=
  ofProd (virasoroTwoCocycle K) (x, (TrivialLieModule.equiv K (Witt K) K).symm a)

/-- The generator `L_m`. -/
def gen (m : ℤ) : Virasoro K := mk K (wittBasis K m) 0

/-- The central element. Its value in a representation is the central charge. -/
def charge : Virasoro K := mk K 0 1

variable {K}

theorem lie_mk (x y : Witt K) (a b : K) :
    ⁅mk K x a, mk K y b⁆
      = mk K ⁅x, y⁆ ((TrivialLieModule.equiv K (Witt K) K) (virasoroForm K x y)) := by
  rw [mk, mk, bracket_ofTwoCocycle]
  simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero, mk,
    LinearEquiv.symm_apply_apply]
  rfl

/-- `[L_m, L_n] = (m - n) L_(m+n) + (C/12)(m³ - m) δ_(m+n,0)`. -/
theorem lie_gen (m n : ℤ) :
    ⁅gen K m, gen K n⁆ = ((m : K) - n) • gen K (m + n) + virasoroCocycle (1 : K) m n • charge K := by
  rw [gen, gen, lie_mk, lie_wittBasis, virasoroForm_basis, LinearEquiv.apply_symm_apply]
  unfold gen charge mk
  rw [← of_smul, ← of_smul, ← of_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, ← map_smul, ← map_add]
    exact congrArg _ (by simp)

/-- The central element commutes with everything. -/
theorem lie_charge (x : Virasoro K) : ⁅charge K, x⁆ = 0 := by
  obtain ⟨⟨y, b⟩, rfl⟩ := (ofProd (virasoroTwoCocycle K)).surjective x
  have h : ofProd (virasoroTwoCocycle K) (y, b)
      = mk K y ((TrivialLieModule.equiv K (Witt K) K) b) := by
    rw [mk, LinearEquiv.symm_apply_apply]
  rw [h, charge, lie_mk, zero_lie, map_zero, LinearMap.zero_apply, map_zero, mk, map_zero]
  exact of_zero _

end Virasoro

end Virasoro

/-! ### Representations -/

/-- A **representation of Virasoro's algebra** with central charge `c` on a complex vector space:
operators `L n` with `[L m, L n] = (m - n) L (m+n) + (c/12)(m³ - m) δ_(m+n,0)`. -/
structure VirasoroRep (V : Type*) [AddCommGroup V] [Module ℂ V] (c : ℂ) where
  /-- The generators `L_n`. -/
  L : ℤ → Module.End ℂ V
  /-- The relations of Virasoro's algebra. -/
  comm : ∀ m n, L m * L n - L n * L m
    = ((m : ℂ) - n) • L (m + n) + virasoroCocycle c m n • 1

namespace VirasoroRep

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℂ}

/-- The relation applied to a vector. -/
theorem comm_apply (R : VirasoroRep V c) (m n : ℤ) (v : V) :
    R.L m (R.L n v) = R.L n (R.L m v) + ((m : ℂ) - n) • R.L (m + n) v
      + virasoroCocycle c m n • v := by
  have h := LinearMap.congr_fun (R.comm m n) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self] at h
  rw [add_assoc, ← h, add_sub_cancel]

attribute [local instance] LieRing.ofAssociativeRing in
/-- A representation in this sense is a representation of Virasoro's algebra, in which the central
element acts by `c`. -/
def toLieHom (R : VirasoroRep V c) : Virasoro ℂ →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun x :=
    wittLift ℂ R.L ((ofProd _).symm x).1
      + ((TrivialLieModule.equiv ℂ (Witt ℂ) ℂ) ((ofProd _).symm x).2 * c) • 1
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_mul, add_smul]
    abel
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
      mul_assoc, RingHom.id_apply, smul_add, mul_smul]
  map_lie' {x y} := by
    have key : ∀ a b : Witt ℂ, wittLift ℂ R.L ⁅a, b⁆
        + ((TrivialLieModule.equiv ℂ (Witt ℂ) ℂ) (virasoroForm ℂ a b) * c) • 1
          = wittLift ℂ R.L a * wittLift ℂ R.L b - wittLift ℂ R.L b * wittLift ℂ R.L a := by
      intro a b
      have h : (wittBracket ℂ).compr₂ (wittLift ℂ R.L)
          + ((virasoroForm ℂ).compr₂ (TrivialLieModule.equiv ℂ (Witt ℂ) ℂ).toLinearMap).compr₂
            (LinearMap.toSpanSingleton ℂ (Module.End ℂ V) (c • 1))
          = (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (wittLift ℂ R.L) (wittLift ℂ R.L)
            - ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (wittLift ℂ R.L)
              (wittLift ℂ R.L)).flip := by
        refine wittHom_ext ℂ fun m => wittHom_ext ℂ fun n => ?_
        simp only [LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.sub_apply,
          LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', wittBracket,
          virasoroForm_basis, wittLift_basis, map_smul, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply, R.comm, smul_smul]
        congr 2
        unfold virasoroCocycle
        split_ifs <;> ring
      have := LinearMap.congr_fun₂ h a b
      simp only [LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.sub_apply,
        LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply, smul_smul] at this
      exact this
    have comm_one : ∀ (A B : Module.End ℂ V) (s t : ℂ),
        ⁅A + s • 1, B + t • 1⁆ = A * B - B * A := by
      intro A B s t
      rw [Ring.lie_def]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
        smul_smul, mul_comm s t]
      abel
    rw [comm_one, ← key, bracket_ofTwoCocycle]
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero]
    rfl

/-- Commuting representations add, and so do their central charges. -/
def add {c' : ℂ} (R : VirasoroRep V c) (R' : VirasoroRep V c')
    (h : ∀ m n, Commute (R.L m) (R'.L n)) : VirasoroRep V (c + c') where
  L n := R.L n + R'.L n
  comm m n := by
    have e : virasoroCocycle (c + c') m n = virasoroCocycle c m n + virasoroCocycle c' m n := by
      unfold virasoroCocycle
      split_ifs <;> ring
    have expand : (R.L m + R'.L m) * (R.L n + R'.L n) - (R.L n + R'.L n) * (R.L m + R'.L m)
        = (R.L m * R.L n - R.L n * R.L m) + (R'.L m * R'.L n - R'.L n * R'.L m) := by
      simp only [add_mul, mul_add, (h m n).eq, (h n m).eq]
      abel
    rw [expand, R.comm, R'.comm, e, smul_add, add_smul]
    abel

/-- The sum of finitely many commuting representations. -/
def sum {ι : Type*} {c : ι → ℂ} (s : Finset ι) (R : ∀ i, VirasoroRep V (c i))
    (h : ∀ i j, i ≠ j → ∀ m n, Commute ((R i).L m) ((R j).L n)) :
    VirasoroRep V (∑ i ∈ s, c i) where
  L n := ∑ i ∈ s, (R i).L n
  comm m n := by
    classical
    have e : virasoroCocycle (∑ i ∈ s, c i) m n = ∑ i ∈ s, virasoroCocycle (c i) m n := by
      unfold virasoroCocycle
      split_ifs
      · rw [Finset.sum_div, Finset.sum_mul]
      · rw [Finset.sum_const_zero]
    have diag : (∑ i ∈ s, (R i).L m) * (∑ j ∈ s, (R j).L n)
        - (∑ j ∈ s, (R j).L n) * (∑ i ∈ s, (R i).L m)
        = ∑ i ∈ s, ((R i).L m * (R i).L n - (R i).L n * (R i).L m) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
        Finset.sum_comm (f := fun j i => (R j).L n * (R i).L m), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single_of_mem i hi fun j _ hj => ?_
      rw [(h i j hj.symm m n).eq, sub_self]
    rw [diag, e, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (R i).comm m n

end VirasoroRep

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
