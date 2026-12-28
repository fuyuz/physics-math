module

public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.BoundaryDriven

/-!
# The asymmetric exclusion process with open ends: the matrix solution

Particles on a chain of `L = n + 1` sites jump to the right with rate `1` if the target is free.
They enter at the left end with rate `α` and leave at the right end with rate `β`. Derrida, Evans,
Hakim and Pasquier: if linear maps `D`, `E`, a vector `V` and a functional `W` satisfy
`D E = D + E`, `D V = V/β` and `W E = W/α`, then the weights `W (X₁ ⋯ X_L) V`, with `X_i = D` for
an occupied and `E` for an empty site, are stationary. The current is `Z_{L-1}/Z_L` with
`Z_L = W (D + E)^L V`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process. The exclusion process is a
description of a system, not a further assumption.

## Main definitions
- `tasepRates α β`, `MatrixAnsatz α β M`, `MatrixAnsatz.weight`, `MatrixAnsatz.partition`,
  `MatrixAnsatz.distribution`

## Main results
- `MatrixAnsatz.weight_pos`: for `α, β > 0` the weights are positive
- `MatrixAnsatz.sum_weight`: `∑ weights = W (D + E)^L V`
- `MatrixAnsatz.isStationary_distribution`: **the weights are stationary**
- `MatrixAnsatz.current_eq`: **the current `Z_{L-1}/Z_L`** at both ends and through every bond

## Not covered
Uniqueness is in `Uniqueness.lean`, a representation of the algebra in `Representation.lean`, the
phase diagram and the density in `PhaseDiagram/`. Fluctuations of the current are not treated.

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {n : ℕ} {α β : ℝ}

/-- The rates of the moves: a particle jumps right across a bond, enters at the left end with rate
`α` or leaves at the right end with rate `β`. -/
def tasepRate (α β : ℝ) (m : ChainMove n) (η : Fin (n + 1) → Bool) : ℝ :=
  m.elim (fun x => occupation η x.castSucc * (1 - occupation η x.succ))
    fun b => if b then β * occupation η (Fin.last n) else α * (1 - occupation η 0)

/-- The rates of the totally asymmetric exclusion process with open ends. -/
def tasepRates (α β : ℝ) : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ :=
  moveRates chainMove (tasepRate α β)

theorem tasepRate_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (m : ChainMove n) (η : Fin (n + 1) → Bool) :
    0 ≤ tasepRate α β m η := by
  rcases m with x | (_ | _) <;>
    simp only [tasepRate, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
      occupation] <;>
    split_ifs <;> norm_num [hα, hβ]

theorem isRateMatrix_tasepRates (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsRateMatrix (tasepRates (n := n) α β) :=
  isRateMatrix_moveRates (tasepRate_nonneg hα hβ)

/-! ### The algebra -/

/-- A representation of the algebra of Derrida, Evans, Hakim and Pasquier. -/
structure MatrixAnsatz (α β : ℝ) (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- The matrix of an occupied site. -/
  D : Module.End ℝ M
  /-- The matrix of an empty site. -/
  E : Module.End ℝ M
  /-- The vector at the right end. -/
  V : M
  /-- The covector at the left end. -/
  W : M →ₗ[ℝ] ℝ
  /-- `D E = D + E`. -/
  mul_eq : D * E = D + E
  /-- `D V = V/β`. -/
  right_eq : D V = β⁻¹ • V
  /-- `W E = W/α`. -/
  left_eq : ∀ x, W (E x) = α⁻¹ * W x
  /-- The normalization is positive. -/
  pos : 0 < W V

namespace MatrixAnsatz

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (A : MatrixAnsatz α β M)

/-- The matrix of a site with the occupation `b`. -/
def op (b : Bool) : Module.End ℝ M := if b then A.D else A.E

/-- The **weight** `W (X₁ ⋯ X_L) V` of a word of occupations. -/
def weight (u : List Bool) : ℝ := A.W ((u.map A.op).prod A.V)

/-- The partition function `Z_L = W (D + E)^L V`. -/
def partition (L : ℕ) : ℝ := A.W (((A.D + A.E) ^ L) A.V)

/-- The stationary distribution of the chain of `n + 1` sites. -/
noncomputable def distribution (n : ℕ) (η : Fin (n + 1) → Bool) : ℝ :=
  A.weight (List.ofFn η) / A.partition (n + 1)

/-- A particle followed by a hole can be replaced by either one of them. -/
theorem weight_reduce (u v : List Bool) :
    A.weight (u ++ true :: false :: v)
      = A.weight (u ++ true :: v) + A.weight (u ++ false :: v) := by
  have h : A.op true * (A.op false * (v.map A.op).prod)
      = A.op true * (v.map A.op).prod + A.op false * (v.map A.op).prod := by
    rw [← mul_assoc, show A.op true * A.op false = A.op true + A.op false from A.mul_eq, add_mul]
  simp only [weight, List.map_append, List.map_cons, List.prod_append, List.prod_cons, h, mul_add,
    LinearMap.add_apply, map_add]

/-- A hole at the left end. -/
theorem weight_cons_false (u : List Bool) : A.weight (false :: u) = α⁻¹ * A.weight u := by
  rw [weight, weight, List.map_cons, List.prod_cons, mul_apply_eq_comp]
  exact A.left_eq _

/-- A particle at the right end. -/
theorem weight_append_true (u : List Bool) : A.weight (u ++ [true]) = β⁻¹ * A.weight u := by
  have h : A.op true A.V = β⁻¹ • A.V := A.right_eq
  simp only [weight, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, mul_apply_eq_comp, h, map_smul, smul_eq_mul]

private theorem weight_replicate (a b : ℕ) :
    A.weight (List.replicate a false ++ List.replicate b true) = α⁻¹ ^ a * β⁻¹ ^ b * A.W A.V := by
  have hb : ∀ b, A.weight (List.replicate b true) = β⁻¹ ^ b * A.W A.V := by
    intro b
    induction b with
    | zero => simp [weight]
    | succ b ih =>
      rw [List.replicate_succ', weight_append_true, ih, pow_succ]
      ring
  induction a with
  | zero => rw [List.replicate_zero, List.nil_append, hb, pow_zero, one_mul]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, weight_cons_false, ih, pow_succ]
    ring

/-- Every word has a particle followed by a hole, or all its holes are left of its particles. -/
private theorem reducible_or_sorted (u : List Bool) :
    (∃ v w, u = v ++ true :: false :: w) ∨
      ∃ a b, u = List.replicate a false ++ List.replicate b true := by
  induction u with
  | nil => exact Or.inr ⟨0, 0, rfl⟩
  | cons c u ih =>
    rcases ih with ⟨v, w, h⟩ | ⟨a, b, h⟩
    · exact Or.inl ⟨c :: v, w, by rw [h, List.cons_append]⟩
    cases c
    · exact Or.inr ⟨a + 1, b, by rw [h, List.replicate_succ, List.cons_append]⟩
    cases a with
    | zero => exact Or.inr ⟨0, b + 1, by rw [h]; simp [List.replicate_succ]⟩
    | succ a =>
      exact Or.inl ⟨[], List.replicate a false ++ List.replicate b true, by
        rw [h, List.replicate_succ, List.cons_append, List.nil_append]⟩

/-- **The weights are positive.** -/
theorem weight_pos (hα : 0 < α) (hβ : 0 < β) (u : List Bool) : 0 < A.weight u := by
  induction hk : u.length using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases reducible_or_sorted u with ⟨v, w, rfl⟩ | ⟨a, b, rfl⟩
    · rw [weight_reduce]
      simp only [List.length_append, List.length_cons] at hk
      exact add_pos (ih _ (by simp; omega) _ rfl) (ih _ (by simp; omega) _ rfl)
    · rw [weight_replicate]
      exact mul_pos (mul_pos (pow_pos (inv_pos.2 hα) _) (pow_pos (inv_pos.2 hβ) _)) A.pos

/-- The words of all configurations of `L` sites add up to `(D + E)^L`. -/
theorem sum_prod_map_op (L : ℕ) :
    ∑ η : Fin L → Bool, ((List.ofFn η).map A.op).prod = (A.D + A.E) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← (Fin.consEquiv fun _ : Fin (L + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, pow_succ', ← ih, add_mul, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun η _ => by
      rw [Fin.consEquiv_apply, List.ofFn_cons, List.map_cons, List.prod_cons]
      simp [op]

/-- The sum of the weights of all configurations of `L` sites is `Z_L`. -/
theorem sum_weight (L : ℕ) :
    ∑ η : Fin L → Bool, A.weight (List.ofFn η) = A.partition L := by
  simp only [weight, partition, ← A.sum_prod_map_op L, LinearMap.sum_apply, map_sum]

theorem partition_pos (hα : 0 < α) (hβ : 0 < β) (L : ℕ) : 0 < A.partition L := by
  rw [← sum_weight]
  exact sum_pos (fun η _ => A.weight_pos hα hβ _) univ_nonempty

theorem isDistribution_distribution (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    IsDistribution (A.distribution n) := by
  refine ⟨fun η => (div_pos (A.weight_pos hα hβ _) (A.partition_pos hα hβ _)).le, ?_⟩
  simp only [distribution, ← sum_div, sum_weight]
  exact div_self (A.partition_pos hα hβ _).ne'

/-! ### Stationarity -/

/-- The term of the site `k`: the weight without this site, negative if it is occupied. -/
private def siteTerm (u : List Bool) (k : ℕ) : ℝ :=
  (if u.getD k false then -1 else 1) * A.weight (u.eraseIdx k)

private theorem siteTerm_sub (a v : List Bool) (s t : Bool) :
    A.siteTerm (a ++ s :: t :: v) a.length - A.siteTerm (a ++ s :: t :: v) (a.length + 1)
      = (if s then -1 else 1) * A.weight (a ++ t :: v)
        - (if t then -1 else 1) * A.weight (a ++ s :: v) := by
  have h1 : (a ++ s :: t :: v).eraseIdx a.length = a ++ t :: v := by
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_zero,
      List.tail_cons]
  have h2 : (a ++ s :: t :: v).eraseIdx (a.length + 1) = a ++ s :: v := by
    rw [List.eraseIdx_append_of_length_le (Nat.le_succ _),
      show a.length.succ - a.length = 1 by omega, List.eraseIdx_cons_succ, List.eraseIdx_zero,
        List.tail_cons]
  have h3 : (a ++ s :: t :: v).getD a.length false = s := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  have h4 : (a ++ s :: t :: v).getD (a.length + 1) false = t := by
    rw [List.getD_append_right _ _ _ _ (Nat.le_succ _),
      show a.length.succ - a.length = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
  rw [siteTerm, siteTerm, h1, h2, h3, h4]

/-- A list split at a bond. -/
private theorem ofFn_split (η : Fin (n + 1) → Bool) (x : Fin n) :
    List.ofFn η = (List.ofFn η).take x
      ++ η x.castSucc :: η x.succ :: (List.ofFn η).drop (x + 2) := by
  have h1 : (x : ℕ) < (List.ofFn η).length := by rw [List.length_ofFn]; omega
  have h2 : (x : ℕ) + 1 < (List.ofFn η).length := by rw [List.length_ofFn]; omega
  conv_lhs => rw [← List.take_append_drop x (List.ofFn η), List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2]
  simp only [List.getElem_ofFn]
  congr 3

private theorem ofFn_exchange (η : Fin (n + 1) → Bool) (x : Fin n) :
    List.ofFn (η ∘ Equiv.swap x.castSucc x.succ) = (List.ofFn η).take x
      ++ η x.succ :: η x.castSucc :: (List.ofFn η).drop (x + 2) := by
  have htake : (List.ofFn (η ∘ Equiv.swap x.castSucc x.succ)).take x = (List.ofFn η).take x := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;>
      exact fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
  have hdrop : (List.ofFn (η ∘ Equiv.swap x.castSucc x.succ)).drop (x + 2)
      = (List.ofFn η).drop (x + 2) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;>
      exact fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
  have h := ofFn_split (η ∘ Equiv.swap x.castSucc x.succ) x
  rw [htake, hdrop, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h
  exact h

/-- The gain minus the loss by the jump across the bond `x`. -/
private theorem bond_term (η : Fin (n + 1) → Bool) (x : Fin n) :
    A.weight (List.ofFn (chainMove (.inl x) η)) * tasepRate α β (.inl x) (chainMove (.inl x) η)
        - A.weight (List.ofFn η) * tasepRate α β (.inl x) η
      = A.siteTerm (List.ofFn η) x - A.siteTerm (List.ofFn η) (x + 1) := by
  have hlen : ((List.ofFn η).take x).length = x := by
    rw [List.length_take, List.length_ofFn]
    omega
  have hsub := A.siteTerm_sub ((List.ofFn η).take x) ((List.ofFn η).drop (x + 2))
    (η x.castSucc) (η x.succ)
  rw [← ofFn_split, hlen] at hsub
  have h1 : occupation (chainMove (.inl x) η) x.castSucc = occupation η x.succ := by
    simp only [occupation, chainMove, Sum.elim_inl, Function.comp_apply, Equiv.swap_apply_left]
  have h2 : occupation (chainMove (.inl x) η) x.succ = occupation η x.castSucc := by
    simp only [occupation, chainMove, Sum.elim_inl, Function.comp_apply, Equiv.swap_apply_right]
  have hw : A.weight (List.ofFn (chainMove (.inl x) η)) = A.weight ((List.ofFn η).take x
      ++ η x.succ :: η x.castSucc :: (List.ofFn η).drop (x + 2)) :=
    congrArg A.weight (ofFn_exchange η x)
  have hw' := congrArg A.weight (ofFn_split η x)
  simp only [tasepRate, Sum.elim_inl, h1, h2]
  rw [hsub, hw, hw']
  unfold occupation
  cases η x.castSucc <;> cases η x.succ <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, weight_reduce] <;> ring

/-- The gain minus the loss at the left end. -/
private theorem left_term (hα : α ≠ 0) (η : Fin (n + 1) → Bool) :
    A.weight (List.ofFn (chainMove (.inr false) η))
          * tasepRate α β (.inr false) (chainMove (.inr false) η)
        - A.weight (List.ofFn η) * tasepRate α β (.inr false) η
      = -A.siteTerm (List.ofFn η) 0 := by
  have hflip : chainMove (.inr false) η = Fin.cons (!η 0) (Fin.tail η) := by
    rw [chainMove, Sum.elim_inr, endSite, ite_eq_right Bool.false_ne_true]
    conv_lhs => rw [← Fin.cons_self_tail η]
    rw [Fin.update_cons_zero, Fin.cons_self_tail]
  have hη : List.ofFn η = η 0 :: List.ofFn (Fin.tail η) := List.ofFn_succ
  have h0 : occupation (chainMove (.inr false) η) 0 = if !η 0 then 1 else 0 := by
    rw [hflip, occupation, Fin.cons_zero]
  have hterm : A.siteTerm (List.ofFn η) 0
      = (if η 0 then -1 else 1) * A.weight (List.ofFn (Fin.tail η)) := by
    rw [siteTerm, hη, List.getD_cons_zero, List.eraseIdx_zero, List.tail_cons]
  simp only [tasepRate, Sum.elim_inr, Bool.false_eq_true, ite_false, h0]
  rw [hterm, hflip, List.ofFn_cons, hη, occupation]
  cases η 0 <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      weight_cons_false] <;> field_simp <;> ring

/-- The gain minus the loss at the right end. -/
private theorem right_term (hβ : β ≠ 0) (η : Fin (n + 1) → Bool) :
    A.weight (List.ofFn (chainMove (.inr true) η))
          * tasepRate α β (.inr true) (chainMove (.inr true) η)
        - A.weight (List.ofFn η) * tasepRate α β (.inr true) η
      = A.siteTerm (List.ofFn η) n := by
  set a := List.ofFn (Fin.init η) with ha
  have hlen : a.length = n := List.length_ofFn
  have hofFn : ∀ b : Bool, List.ofFn (Fin.snoc (α := fun _ => Bool) (Fin.init η) b) = a ++ [b] :=
    fun b => by
      rw [List.ofFn_succ', List.concat_eq_append, Fin.snoc_last]
      simp only [Fin.snoc_castSucc, ← ha]
  have hη : List.ofFn η = a ++ [η (Fin.last n)] := by
    conv_lhs => rw [← Fin.snoc_init_self η]
    exact hofFn _
  have hflip : chainMove (.inr true) η = Fin.snoc (Fin.init η) (!η (Fin.last n)) := by
    rw [chainMove, Sum.elim_inr, endSite, ite_eq_left rfl]
    conv_lhs => rw [← Fin.snoc_init_self η]
    rw [Fin.update_snoc_last, Fin.snoc_last]
  have h0 : occupation (chainMove (.inr true) η) (Fin.last n)
      = if !η (Fin.last n) then 1 else 0 := by
    rw [hflip, occupation, Fin.snoc_last]
  have hterm : A.siteTerm (List.ofFn η) n
      = (if η (Fin.last n) then -1 else 1) * A.weight a := by
    rw [siteTerm, hη, List.getD_append_right _ _ _ _ hlen.le,
      List.eraseIdx_append_of_length_le hlen.le, hlen, Nat.sub_self, List.getD_cons_zero,
      List.eraseIdx_zero, List.tail_cons, List.append_nil]
  simp only [tasepRate, Sum.elim_inr, ite_true, h0]
  rw [hterm, hflip, hofFn, hη, occupation]
  cases η (Fin.last n) <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      weight_append_true] <;> field_simp <;> ring

/-- **The matrix weights are stationary.** -/
theorem isStationary_distribution (hα : α ≠ 0) (hβ : β ≠ 0) (n : ℕ) :
    IsStationaryDistribution (tasepRates α β) (A.distribution n) := by
  refine isStationary_of_balance chainMove_involutive fun η => ?_
  have h : ∑ m, (A.weight (List.ofFn (chainMove m η)) * tasepRate α β m (chainMove m η)
      - A.weight (List.ofFn η) * tasepRate α β m η) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, A.left_term hα, A.right_term hβ,
      sum_congr rfl fun x _ => A.bond_term (α := α) (β := β) η x,
      Fin.sum_univ_eq_sum_range fun k => A.siteTerm (List.ofFn η) k - A.siteTerm (List.ofFn η) (k
        + 1),
      sum_range_sub' fun k => A.siteTerm (List.ofFn η) k]
    ring
  simp only [distribution, div_mul_eq_mul_div, ← sub_div, ← sum_div, h, zero_div]

/-! ### The current -/

/-- The equation of the occupation of a site: it gains what flows in and loses what flows out. -/
private theorem generator_occupation_tasep (α β : ℝ) (i : Fin (n + 1))
    (η : Fin (n + 1) → Bool) :
    generatorOn chainMove (tasepRate α β) (fun η => occupation η i) η
      = ∑ x : Fin n, ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0))
            * (occupation η x.castSucc * (1 - occupation η x.succ))
        + (if i = 0 then α * (1 - occupation η 0) else 0)
        - if i = Fin.last n then β * occupation η (Fin.last n) else 0 := by
  have hbond : ∀ x : Fin n, tasepRate α β (.inl x) η
        * (occupation (chainMove (.inl x) η) i - occupation η i)
      = ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0))
          * (occupation η x.castSucc * (1 - occupation η x.succ)) := by
    intro x
    have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
    have hval : occupation (chainMove (.inl x) η) i
        = occupation η (Equiv.swap x.castSucc x.succ i) := by
      simp only [occupation, chainMove, Sum.elim_inl, Function.comp_apply]
      congr
    simp only [tasepRate, Sum.elim_inl, hval]
    by_cases h1 : x.castSucc = i
    · rw [← h1, Equiv.swap_apply_left, ite_eq_right hne.symm, ite_eq_left rfl]
      unfold occupation
      cases η x.castSucc <;> cases η x.succ <;> norm_num
    by_cases h2 : x.succ = i
    · rw [← h2, Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right hne]
      unfold occupation
      cases η x.castSucc <;> cases η x.succ <;> norm_num
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2), ite_eq_right h1,
      ite_eq_right h2, sub_self, sub_self, mul_zero, zero_mul]
  have hend : ∀ b : Bool, tasepRate α β (.inr b) η
        * (occupation (chainMove (.inr b) η) i - occupation η i)
      = if i = endSite n b then
          (if b then -(β * occupation η (Fin.last n)) else α * (1 - occupation η 0))
        else 0 := by
    intro b
    split_ifs with h hb
    · subst h hb
      simp only [tasepRate, chainMove, endSite, Sum.elim_inr, ite_true, occupation,
        Function.update_self]
      cases η (Fin.last n) <;> norm_num
    · rw [Bool.not_eq_true] at hb
      subst h hb
      simp only [tasepRate, chainMove, endSite, Sum.elim_inr, Bool.false_eq_true, ite_false,
        occupation, Function.update_self]
      cases η 0 <;> norm_num
    · simp only [occupation, chainMove, Sum.elim_inr, Function.update_of_ne h, sub_self,
        mul_zero]
  rw [generatorOn, Fintype.sum_sum_type, Fintype.sum_bool, sum_congr rfl fun x _ => hbond x,
    hend, hend]
  simp only [endSite, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

/-- The current that enters from the left is `Z_{L-1}/Z_L`. -/
private theorem left_current (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    α * (1 - density (A.distribution n) 0) = A.partition n / A.partition (n + 1) := by
  set p := A.distribution n with hp
  have hdist := A.isDistribution_distribution hα hβ n
  have h1 : α * (1 - density p 0) = ∑ η, p η * (α * (1 - occupation η 0)) := by
    have h : ∀ η, p η * (α * (1 - occupation η 0))
        = α * p η - α * (p η * occupation η 0) := fun η => by ring
    rw [sum_congr rfl fun η _ => h η, sum_sub_distrib, ← mul_sum, ← mul_sum, hdist.sum_eq_one,
      density, meanOf]
    ring
  have h2 : ∑ η : Fin (n + 1) → Bool, A.weight (List.ofFn η) * (α * (1 - occupation η 0))
      = A.partition n := by
    have h3 : ∀ y : Fin n → Bool, A.weight (List.ofFn (Fin.cons false y : Fin (n + 1) → Bool))
        * (α * (1 - occupation (Fin.cons false y : Fin (n + 1) → Bool) 0))
          = A.weight (List.ofFn y) := fun y => by
      rw [List.ofFn_cons, weight_cons_false, occupation, Fin.cons_zero,
        ite_eq_right Bool.false_ne_true]
      field_simp
      ring
    have h4 : ∀ y : Fin n → Bool, A.weight (List.ofFn (Fin.cons true y : Fin (n + 1) → Bool))
        * (α * (1 - occupation (Fin.cons true y : Fin (n + 1) → Bool) 0)) = 0 := fun y => by
      rw [occupation, Fin.cons_zero, ite_eq_left rfl, sub_self, mul_zero, mul_zero]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← sum_weight]
    simp only [Fin.consEquiv_apply, h3, h4, sum_const_zero, zero_add]
  rw [h1, ← h2, sum_div]
  exact sum_congr rfl fun η _ => by rw [hp, distribution, div_mul_eq_mul_div]

/-- **The stationary current is `Z_{L-1}/Z_L`**, `L = n + 1`: it enters from the left, passes every
bond and leaves at the right end. -/
theorem current_eq (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    α * (1 - density (A.distribution n) 0) = A.partition n / A.partition (n + 1) ∧
      (∀ x : Fin n, meanOf (A.distribution n)
          (fun η => occupation η x.castSucc * (1 - occupation η x.succ))
        = A.partition n / A.partition (n + 1)) ∧
      β * density (A.distribution n) (Fin.last n) = A.partition n / A.partition (n + 1) := by
  have hleft := A.left_current hα hβ n
  set p := A.distribution n with hp
  have hdist := A.isDistribution_distribution hα hβ n
  have hstat := A.isStationary_distribution hα.ne' hβ.ne' n
  have hg := fun i => isStationary_iff.1 hstat fun η => occupation η i
  -- the mean current through the bond `x`
  set J : Fin n → ℝ := fun x => meanOf p fun η =>
    occupation η x.castSucc * (1 - occupation η x.succ) with hJ
  have hbal : ∀ i : Fin (n + 1),
      ∑ x : Fin n, ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0)) * J x
        + (if i = 0 then α * (1 - density p 0) else 0)
        - (if i = Fin.last n then β * density p (Fin.last n) else 0) = 0 := by
    intro i
    refine Eq.trans ?_ (hg i)
    have hl : ∑ η, p η * (α * (1 - occupation η 0)) = α * (1 - density p 0) := by
      have h : ∀ η, p η * (α * (1 - occupation η 0))
          = α * p η - α * (p η * occupation η 0) := fun η => by ring
      rw [sum_congr rfl fun η _ => h η, sum_sub_distrib, ← mul_sum, ← mul_sum, hdist.sum_eq_one,
        density, meanOf]
      ring
    have hr : ∑ η, p η * (β * occupation η (Fin.last n)) = β * density p (Fin.last n) := by
      rw [density, meanOf, mul_sum]
      exact sum_congr rfl fun η _ => by ring
    have hb : ∑ η, p η * ∑ x : Fin n,
          ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0))
            * (occupation η x.castSucc * (1 - occupation η x.succ))
        = ∑ x : Fin n, ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0))
            * J x := by
      simp only [hJ, meanOf, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun η _ => by ring
    have hite : ∀ (c : Prop) [Decidable c] (g : (Fin (n + 1) → Bool) → ℝ),
        ∑ η, p η * (if c then g η else 0) = if c then ∑ η, p η * g η else 0 := by
      intro c _ g
      split_ifs
      · rfl
      · simp
    have hsum : meanOf p (generatorOn chainMove (tasepRate α β) fun η => occupation η i)
        = ∑ η, (p η * ∑ x : Fin n,
              ((if x.succ = i then 1 else 0) - (if x.castSucc = i then 1 else 0))
                * (occupation η x.castSucc * (1 - occupation η x.succ))
            + p η * (if i = 0 then α * (1 - occupation η 0) else 0)
            - p η * (if i = Fin.last n then β * occupation η (Fin.last n) else 0)) :=
      sum_congr rfl fun η _ => by rw [generator_occupation_tasep, mul_sub, mul_add]
    rw [hsum, sum_sub_distrib, sum_add_distrib, hb, hite, hite, hl, hr]
  -- summing the balance of the first `k + 1` sites
  have hcur : ∀ x : Fin n, J x = α * (1 - density p 0) := by
    intro x
    have hsum := sum_eq_zero (s := Finset.Iic x.castSucc) fun i _ => hbal i
    have h0 : ∑ i ∈ Finset.Iic x.castSucc, (if i = 0 then α * (1 - density p 0) else 0)
        = α * (1 - density p 0) := by
      rw [sum_ite_eq' (Finset.Iic x.castSucc) 0, ite_eq_left (mem_Iic.2 (Fin.zero_le _))]
    have hlast : ∑ i ∈ Finset.Iic x.castSucc,
        (if i = Fin.last n then β * density p (Fin.last n) else 0) = 0 := by
      rw [sum_ite_eq' (Finset.Iic x.castSucc) (Fin.last n), ite_eq_right]
      exact fun h => absurd (mem_Iic.1 h) (not_le.2 (Fin.castSucc_lt_last x))
    have hflow : ∑ i ∈ Finset.Iic x.castSucc, ∑ y : Fin n,
          ((if y.succ = i then 1 else 0) - (if y.castSucc = i then 1 else 0)) * J y
        = -J x := by
      rw [sum_comm]
      have hy : ∀ y : Fin n, ∑ i ∈ Finset.Iic x.castSucc,
            ((if y.succ = i then 1 else 0) - (if y.castSucc = i then 1 else 0)) * J y
          = if y = x then -J x else 0 := by
        intro y
        rw [← sum_mul, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
        simp only [mem_Iic, Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
        rcases lt_trichotomy y x with h | rfl | h
        · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_right h.ne, sub_self, zero_mul]
        · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, ite_eq_left rfl, zero_sub,
          neg_one_mul]
        · rw [ite_eq_right h.not_gt, ite_eq_right h.not_ge, ite_eq_right h.ne', sub_self, zero_mul]
      rw [sum_congr rfl fun y _ => hy y, sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
    rw [sum_sub_distrib, sum_add_distrib, h0, hlast, hflow] at hsum
    linarith
  have hright : β * density p (Fin.last n) = α * (1 - density p 0) := by
    have hsum := sum_eq_zero (s := univ) fun i _ => hbal i
    have hflow : ∑ i : Fin (n + 1), ∑ y : Fin n,
        ((if y.succ = i then 1 else 0) - (if y.castSucc = i then 1 else 0)) * J y = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun y _ => ?_
      rw [← sum_mul, sum_sub_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _),
        ite_eq_left (mem_univ _), sub_self, zero_mul]
    rw [sum_sub_distrib, sum_add_distrib, hflow, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _)] at hsum
    linarith
  exact ⟨hleft, fun x => (hcur x).trans hleft, hright.trans hleft⟩

end MatrixAnsatz

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
