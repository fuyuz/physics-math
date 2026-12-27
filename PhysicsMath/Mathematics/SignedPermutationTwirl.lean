module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The average of `U M U†` over signed permutation matrices

The signed permutation matrices form a finite family of unitary matrices whose average of `U M U†`
is `(tr M / n) · 1`. It replaces the integral over all unitary matrices with respect to the Haar
measure in constructions such as the partial trace. Pure algebra; no physical assumption is used.

## Main results
- `signedPerm_mem_unitary`: signed permutation matrices are unitary
- `sum_signedPerm_conj`: the sum of `U M U†` over all of them
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.Mathematics

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- The signed permutation matrix with signs `ε` and permutation `π`. -/
def signedPerm (g : (o → Bool) × Equiv.Perm o) : Matrix o o ℂ :=
  Matrix.of fun a b => if b = g.2 a then (if g.1 a then -1 else 1) else 0

/-- `(U M U†) a b = ±M (π a) (π b)` for a signed permutation matrix `U`. -/
theorem signedPerm_conj_apply (g : (o → Bool) × Equiv.Perm o) (M : Matrix o o ℂ) (a b : o) :
    (signedPerm g * M * (signedPerm g)ᴴ) a b
      = (if g.1 a then -1 else 1) * (if g.1 b then -1 else 1) * M (g.2 a) (g.2 b) := by
  have hU : ∀ x y, signedPerm g x y = if y = g.2 x then (if g.1 x then -1 else 1) else 0 :=
    fun _ _ => rfl
  rw [Matrix.mul_apply, sum_eq_single (g.2 b), Matrix.mul_apply, sum_eq_single (g.2 a)]
  · rw [conjTranspose_apply, hU, hU, ite_eq_left rfl, ite_eq_left rfl]
    cases g.1 a <;> cases g.1 b <;> simp
  · intro c _ hc
    rw [hU, ite_eq_right hc, zero_mul]
  · simp
  · intro c _ hc
    rw [conjTranspose_apply, hU, ite_eq_right hc, star_zero, mul_zero]
  · simp

/-- Signed permutation matrices are unitary. -/
theorem signedPerm_mem_unitary (g : (o → Bool) × Equiv.Perm o) :
    signedPerm g ∈ unitary (Matrix o o ℂ) := by
  have h : signedPerm g * star (signedPerm g) = 1 := by
    ext a b
    have h1 := signedPerm_conj_apply g 1 a b
    rw [Matrix.mul_one] at h1
    rw [star_eq_conjTranspose, h1, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      cases g.1 a <;> simp
    · rw [ite_eq_right hab, ite_eq_right fun h => hab (g.2.injective h), mul_zero]
  exact Unitary.mem_iff.2 ⟨mul_eq_one_comm.1 h, h⟩

/-- Random signs are uncorrelated. -/
theorem sum_sign_mul_sign (a b : o) :
    ∑ ε : o → Bool, (if ε a then (-1 : ℂ) else 1) * (if ε b then -1 else 1)
      = if a = b then (Fintype.card (o → Bool) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab
    rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun ε _ => ?_
    cases ε a <;> simp
  · have hflip : Function.Involutive fun ε : o → Bool => Function.update ε a (!ε a) := by
      intro ε
      simp
    have h := Equiv.sum_comp (hflip.toPerm _)
      (fun ε : o → Bool => (if ε a then (-1 : ℂ) else 1) * (if ε b then -1 else 1))
    have h' : ∀ ε : o → Bool,
        (if (hflip.toPerm _ ε) a then (-1 : ℂ) else 1) * (if (hflip.toPerm _ ε) b then -1 else 1)
          = -((if ε a then (-1 : ℂ) else 1) * (if ε b then -1 else 1)) := by
      intro ε
      simp only [Function.Involutive.coe_toPerm, Function.update_self,
        Function.update_of_ne (Ne.symm hab)]
      cases ε a <;> cases ε b <;> simp
    rw [sum_congr rfl fun ε _ => h' ε, sum_neg_distrib] at h
    linear_combination (-(1 : ℂ) / 2) * h

/-- A random permutation sends a point to each point with the same frequency. -/
theorem card_mul_sum_perm_apply (f : o → ℂ) (a : o) :
    (Fintype.card o : ℂ) * ∑ π : Equiv.Perm o, f (π a)
      = (Fintype.card (Equiv.Perm o) : ℂ) * ∑ b, f b := by
  have h : ∀ b : o, ∑ π : Equiv.Perm o, f (π b) = ∑ π : Equiv.Perm o, f (π a) := by
    intro b
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) fun π : Equiv.Perm o => f (π a)]
    simp
  calc (Fintype.card o : ℂ) * ∑ π : Equiv.Perm o, f (π a)
      = ∑ b : o, ∑ π : Equiv.Perm o, f (π b) := by
        rw [sum_congr rfl fun b _ => h b, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm o, ∑ b, f (π b) := sum_comm
    _ = _ := by
        rw [sum_congr rfl fun π _ => Equiv.sum_comp π f, sum_const, card_univ, nsmul_eq_mul]

/-- **Twirl**: the sum of `U M U†` over all signed permutation matrices `U` is the number of these
matrices times `(tr M / n) · 1`. -/
theorem sum_signedPerm_conj [Nonempty o] (M : Matrix o o ℂ) (a b : o) :
    ∑ g : (o → Bool) × Equiv.Perm o, (signedPerm g * M * (signedPerm g)ᴴ) a b
      = (Fintype.card ((o → Bool) × Equiv.Perm o) : ℂ)
        * (if a = b then M.trace / Fintype.card o else 0) := by
  simp only [signedPerm_conj_apply]
  rw [Fintype.sum_prod_type_right]
  simp only [← sum_mul, sum_sign_mul_sign]
  split_ifs with hab
  · subst hab
    have hn : (Fintype.card o : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h := card_mul_sum_perm_apply (fun c => M c c) a
    rw [← mul_sum, Fintype.card_prod, Nat.cast_mul, Matrix.trace]
    simp only [diag_apply]
    field_simp
    linear_combination h
  · simp

end PhysicsMath.Mathematics
