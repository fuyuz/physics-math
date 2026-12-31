module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finset.Powerset

/-!
# The common fixed space of commuting involutions

For finitely many elements `g i` of a complex algebra that commute and have square one, the product
`P = ∏ (1 + g i)/2` satisfies `g i P = P`. If the `g i` are Hermitian, it is the orthogonal
projection onto their common `+1` eigenspace. Pure algebra; no physical assumption is used.

## Main definitions
- `involutionProj g hg`: the product `∏ (1 + g i)/2`

## Main results
- `mul_involutionProj`, `involutionProj_mul`: every `g i` acts on `P` as the identity
- `isStarProjection_involutionProj`: `P` is an orthogonal projection
- `involutionProj_mul_mul_eq_zero`: `P A P = 0` if `A` anticommutes with one `g i`
- `noncommProd_mul_involutionProj`: products of the `g i` act on `P` as the identity
- `involutionProj_eq_sum`: `P = 2^(-r) ∑ (∏_{i ∈ I} g i)`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {κ R : Type*} [Ring R] [Algebra ℂ R]

/-- The factor `(1 + g)/2`. -/
noncomputable def involutionHalf (g : R) : R := (2 : ℂ)⁻¹ • (1 + g)

theorem Commute.involutionHalf_right {a g : R} (h : Commute a g) :
    Commute a (involutionHalf g) :=
  ((Commute.one_right a).add_right h).smul_right _

theorem mul_involutionHalf {g : R} (hg : g * g = 1) : g * involutionHalf g = involutionHalf g := by
  rw [involutionHalf, mul_smul_comm, mul_add, mul_one, hg, add_comm]

theorem isIdempotentElem_involutionHalf {g : R} (hg : g * g = 1) :
    IsIdempotentElem (involutionHalf g) := by
  change involutionHalf g * involutionHalf g = involutionHalf g
  conv_lhs => arg 1; rw [involutionHalf]
  rw [smul_mul_assoc, add_mul, one_mul, mul_involutionHalf hg, ← two_smul ℂ (involutionHalf g),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable {g : κ → R} (hg : ∀ i j, Commute (g i) (g j))
include hg

omit [Algebra ℂ R] in
theorem pairwise_commute_of_commute (s : Finset κ) :
    (s : Set κ).Pairwise (Function.onFun Commute g) :=
  fun i _ j _ _ => hg i j

theorem pairwise_commute_involutionHalf (s : Finset κ) :
    (s : Set κ).Pairwise (Function.onFun Commute fun i => involutionHalf (g i)) :=
  fun i _ j _ _ =>
    Commute.involutionHalf_right (Commute.involutionHalf_right (hg j i)).symm

variable [Fintype κ]

/-- The product `∏ (1 + g i)/2` of commuting elements. -/
noncomputable def involutionProj : R :=
  univ.noncommProd (fun i => involutionHalf (g i)) (pairwise_commute_involutionHalf hg univ)

/-- Every `g i` can be split off the product. -/
theorem involutionHalf_mul_involutionProj (i : κ) (hi : g i * g i = 1) :
    g i * involutionProj hg = involutionProj hg := by
  classical
  rw [involutionProj, ← mul_noncommProd_erase univ (mem_univ i)
    (fun j => involutionHalf (g j)) (pairwise_commute_involutionHalf hg univ),
    ← mul_assoc, mul_involutionHalf hi]

theorem commute_involutionProj {a : R} (h : ∀ i, Commute a (g i)) :
    Commute a (involutionProj hg) :=
  noncommProd_commute _ _ _ _ fun i _ => Commute.involutionHalf_right (h i)

variable (hsq : ∀ i, g i * g i = 1)
include hsq

/-- **Each `g i` acts as the identity** from the left. -/
theorem mul_involutionProj (i : κ) : g i * involutionProj hg = involutionProj hg :=
  involutionHalf_mul_involutionProj hg i (hsq i)

/-- **Each `g i` acts as the identity** from the right. -/
theorem involutionProj_mul (i : κ) : involutionProj hg * g i = involutionProj hg := by
  rw [← (commute_involutionProj hg fun j => hg i j).eq, mul_involutionProj hg hsq]

theorem isIdempotentElem_involutionProj : IsIdempotentElem (involutionProj hg) := by
  classical
  change involutionProj hg * involutionProj hg = involutionProj hg
  have h : ∀ s : Finset κ, ∀ x : R, (∀ i ∈ s, involutionHalf (g i) * x = x) →
      s.noncommProd (fun i => involutionHalf (g i)) (pairwise_commute_involutionHalf hg s) * x
        = x := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hx
      rw [noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc,
        ih fun i hi => hx i (mem_insert_of_mem hi), hx a (mem_insert_self a s)]
  refine h univ _ fun i _ => ?_
  rw [involutionHalf, smul_mul_assoc, add_mul, one_mul, mul_involutionProj hg hsq,
    ← two_smul ℂ (involutionProj hg), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A product of some of the `g i` acts as the identity. -/
theorem noncommProd_mul_involutionProj (s : Finset κ)
    (hs : (s : Set κ).Pairwise (Function.onFun Commute g)) :
    s.noncommProd g hs * involutionProj hg = involutionProj hg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc,
      ih (hs.mono (by simp)), mul_involutionProj hg hsq]

/-- **An element that anticommutes with one `g i` vanishes on the fixed space.** -/
theorem involutionProj_mul_mul_eq_zero {A : R} {i : κ} (hA : A * g i = -(g i * A)) :
    involutionProj hg * A * involutionProj hg = 0 := by
  set P := involutionProj hg with hP
  have h : P * A * P = -(P * A * P) := by
    calc P * A * P = P * A * (g i * P) := by rw [mul_involutionProj hg hsq]
      _ = P * (A * g i) * P := by simp only [mul_assoc]
      _ = -(P * g i * (A * P)) := by rw [hA]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(P * A * P) := by rw [involutionProj_mul hg hsq, mul_assoc]
  have h2 : (2 : ℂ) • (P * A * P) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit hsq in
/-- **The projection as an average** over the products of the `g i`. -/
theorem involutionProj_eq_sum :
    involutionProj hg = (2 : ℂ)⁻¹ ^ Fintype.card κ
      • ∑ s ∈ (univ : Finset κ).powerset, s.noncommProd g (pairwise_commute_of_commute hg s) := by
  classical
  have h : ∀ t : Finset κ,
      t.noncommProd (fun i => involutionHalf (g i)) (pairwise_commute_involutionHalf hg t)
        = (2 : ℂ)⁻¹ ^ #t
          • ∑ s ∈ t.powerset, s.noncommProd g (pairwise_commute_of_commute hg s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [noncommProd_empty, powerset_empty, sum_singleton, card_empty, pow_zero, one_smul,
      noncommProd_empty]
    | insert a t ha ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ ha, ih, sum_powerset_insert ha,
        card_insert_of_notMem ha, involutionHalf, smul_mul_smul_comm, ← pow_succ']
      congr 1
      rw [add_mul, one_mul, mul_sum]
      refine congrArg _ (sum_congr rfl fun s hs => ?_)
      rw [noncommProd_insert_of_notMem _ _ _ _ fun h => ha (mem_powerset.1 hs h)]
  exact h univ

omit hsq in
/-- For Hermitian `g i` of square one the product is an orthogonal projection. -/
theorem isStarProjection_involutionProj [StarRing R] [StarModule ℂ R]
    (hsq : ∀ i, g i * g i = 1) (hstar : ∀ i, IsSelfAdjoint (g i)) :
    IsStarProjection (involutionProj hg) := by
  classical
  refine ⟨isIdempotentElem_involutionProj hg hsq, ?_⟩
  have hf : ∀ i, IsSelfAdjoint (involutionHalf (g i)) := fun i => by
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [star_inv₀, star_ofNat]
    rw [isSelfAdjoint_iff, involutionHalf, star_smul, star_add, star_one, (hstar i).star_eq, h2]
  have h : ∀ s : Finset κ, IsSelfAdjoint (s.noncommProd (fun i => involutionHalf (g i))
      (pairwise_commute_involutionHalf hg s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [noncommProd_empty]; exact .one R
    | insert a s ha ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ ha]
      refine ((hf a).commute_iff ih).1 ?_
      exact noncommProd_commute _ _ _ _ fun i _ =>
        Commute.involutionHalf_right (Commute.involutionHalf_right (hg i a)).symm
  exact h univ

end PhysicsMath.Mathematics
