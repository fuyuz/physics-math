module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# Conformal transformations of the plane: Witt's algebra and its central terms

The infinitesimal conformal transformations of one complex variable are the vector fields
`ℓ_m = -z^(m+1) d/dz`. They satisfy `[ℓ_m, ℓ_n] = (m - n) ℓ_(m+n)` (Witt's algebra). In a quantum
theory the symmetry is realized only up to a phase, so that the algebra may get a central term. Here
all central terms are classified: up to a change of basis there is a one-parameter family,
`(c/12)(m³ - m) δ_(m+n,0)`.

## Physical assumptions
None: these are statements about Lie algebras. That a quantum theory realizes the conformal
transformations by a central extension is a matter of interpretation.

## Main definitions
- `Witt K`: Witt's algebra, with the basis `wittBasis K m`
- `wittRep K`: its realization by vector fields on formal Laurent series
- `IsWittCocycle γ`: the condition on a central term
- `virasoroCocycle c m n`: `(c/12)(m³ - m) δ_(m+n,0)`

## Main results
- `wittRep_wittBasis`, `wittRep_injective`
- `isWittCocycle_virasoroCocycle`
- `IsWittCocycle.existsUnique`: every central term is `virasoroCocycle c` for exactly one `c`,
  plus a change of the basis of the form `ℓ_m ↦ ℓ_m + f(m)`

## Not covered
The global conformal group, the two copies of the algebra of a theory in two dimensions.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970), doi 10.1103/PhysRevD.1.2933
- A. A. Belavin, A. M. Polyakov, A. B. Zamolodchikov, *Infinite conformal symmetry in
  two-dimensional quantum field theory*, Nucl. Phys. B **241**, 333 (1984),
  doi 10.1016/0550-3213(84)90052-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open Finsupp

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

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
