module

public import PhysicsMath.Mathematics.BlockVariance
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.SymmDiff
public import PhysicsMath.Mathematics.ReversibleChains
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The East model: a liquid whose particles need room to move

A chain of `L` sites. Each site is **empty** (mobile) or **filled**; a configuration is the set of
empty sites. A site is refreshed at the rate `1`, being empty afterwards with the probability `q`
and filled with `1 - q`, **only if its left neighbour is empty**; the site to the left of the first
one counts as empty. The site `x : Fin L` is the site number `x + 1` of the chain `1, …, L`.

The rates obey detailed balance for the product measure with the probability `q` of an empty site,
which is the equilibrium of independent sites of energy `1` per empty site at the temperature `T`,
`q = 1 / (1 + e^{1/T})`. So there is nothing special in equilibrium: the free energy per site is
`-T log (1 + e^{-1/T})`, an analytic function of `T > 0`. All that the constraint changes is the
dynamics (`EastSlow.lean`).

This is a model. Whether a real liquid in three dimensions has a thermodynamic glass transition is
open; the model shows that dynamics can become very slow without any.

## Physical assumptions (inputs that describe the system)
The rates above; a Markov jump process as in `StochasticThermodynamics/Postulates.lean`.

## Main definitions
- `IsFree`, `flipSite`, `eastRates`, `productWeight`, `emptyProbability`

## Main results
- `eastRates_reversible`, `isLocalDetailedBalance_eastRates`
- `isIrreducible_eastRates`, `isStationaryDistribution_productWeight`
- `productWeight_emptyProbability`: it is the Boltzmann distribution of the energy `#empty`
- `eastFreeEnergy_eq`, `analyticOnNhd_eastFreeEnergy`: no transition in equilibrium

## References
- J. Jäckle, S. Eisinger, *A hierarchically constrained kinetic Ising model*,
  Z. Phys. B **84**, 115 (1991)
- F. Ritort, P. Sollich, *Glassy dynamics of kinetically constrained models*,
  Adv. Phys. **52**, 219 (2003)
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open StochasticThermodynamics Mathematics

variable {L : ℕ} {q T : ℝ} {S S' : Finset (Fin L)} {x : Fin L}

/-- **The constraint of the East model**: the site `x` may be refreshed if it is the first one or
its left neighbour is empty. -/
def IsFree (S : Finset (Fin L)) (x : Fin L) : Prop := x.val = 0 ∨ ∃ y ∈ S, y.val + 1 = x.val

instance (S : Finset (Fin L)) (x : Fin L) : Decidable (IsFree S x) := by
  unfold IsFree
  infer_instance

/-- The configuration with the state of the site `x` changed. -/
def flipSite (S : Finset (Fin L)) (x : Fin L) : Finset (Fin L) := S ∆ {x}

theorem mem_flipSite {y : Fin L} : y ∈ flipSite S x ↔ ¬(y ∈ S ↔ y = x) := by
  rw [flipSite, mem_symmDiff, mem_singleton]
  tauto

theorem flipSite_of_mem (h : x ∈ S) : flipSite S x = S.erase x := by
  ext y
  rw [mem_flipSite, mem_erase]
  by_cases hy : y = x <;> simp [hy, h]

theorem flipSite_of_notMem (h : x ∉ S) : flipSite S x = insert x S := by
  ext y
  rw [mem_flipSite, mem_insert]
  by_cases hy : y = x <;> simp [hy, h]

@[simp]
theorem flipSite_flipSite : flipSite (flipSite S x) x = S := symmDiff_symmDiff_cancel_right _ _

/-- Whether a site is free does not depend on its own state. -/
theorem isFree_flipSite : IsFree (flipSite S x) x ↔ IsFree S x := by
  refine or_congr_right (exists_congr fun y => and_congr_left fun hy => ?_)
  have : y ≠ x := fun h => by
    subst h
    omega
  simp [mem_flipSite, this]

/-- **The rates of the East model**: a free site changes from empty to filled with the rate
`1 - q` and from filled to empty with the rate `q`. -/
noncomputable def eastRates (q : ℝ) (L : ℕ) (S S' : Finset (Fin L)) : ℝ :=
  ∑ x, if IsFree S x ∧ S' = flipSite S x then (if x ∈ S then 1 - q else q) else 0

/-- **Independent sites**, each empty with the probability `q`. -/
def productWeight (q : ℝ) (S : Finset (Fin L)) : ℝ := q ^ #S * (1 - q) ^ (L - #S)

/-- The probability `q = 1 / (1 + e^{1/T})` of an empty site at the temperature `T`, for the energy
`1` of an empty site. -/
noncomputable def emptyProbability (T : ℝ) : ℝ := (1 + Real.exp (1 / T))⁻¹

theorem emptyProbability_pos : 0 < emptyProbability T := by
  unfold emptyProbability
  positivity

theorem emptyProbability_lt_one : emptyProbability T < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (1 / T)])

/-- The product weight is that of the block `{0, …, L - 1}` in
`Mathematics/BlockVariance.lean`. -/
theorem productWeight_eq_blockWeight (q : ℝ) (S : Finset (Fin L)) :
    productWeight q S = blockWeight q (Finset.range L) (S.map Fin.valEmbedding) := by
  rw [productWeight, blockWeight, Finset.card_map, Finset.card_range]

theorem productWeight_pos (hq : 0 < q) (hq1 : q < 1) (S : Finset (Fin L)) :
    0 < productWeight q S :=
  mul_pos (pow_pos hq _) (pow_pos (sub_pos.2 hq1) _)

theorem sum_productWeight (q : ℝ) (L : ℕ) : ∑ S : Finset (Fin L), productWeight q S = 1 := by
  have h := sum_pow_mul_eq_add_pow q (1 - q) (univ : Finset (Fin L))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [show q + (1 - q) = 1 by ring, one_pow] at h
  exact h

/-- The probability that all sites of `A` are empty is `q ^ #A`. -/
theorem sum_productWeight_superset (q : ℝ) (A : Finset (Fin L)) :
    ∑ S with A ⊆ S, productWeight q S = q ^ #A := by
  have hA : #A ≤ L := by simpa using card_le_univ A
  have h : ∑ S with A ⊆ S, productWeight q S
      = ∑ t ∈ Aᶜ.powerset, q ^ #A * (q ^ #t * (1 - q) ^ (#Aᶜ - #t)) := by
    refine sum_bij' (fun S _ => S \ A) (fun t _ => A ∪ t) (fun S _ => ?_) (fun t _ => ?_)
      (fun S hS => ?_) (fun t ht => ?_) (fun S hS => ?_)
    · rw [mem_powerset, compl_eq_univ_sdiff]
      exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
    · exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
    · exact union_sdiff_of_subset (mem_filter.1 hS).2
    · rw [mem_powerset] at ht
      exact union_sdiff_cancel_left (disjoint_of_subset_right ht disjoint_compl_right)
    · have hAS := (mem_filter.1 hS).2
      have h1 : #(S \ A) + #A = #S := card_sdiff_add_card_eq_card hAS
      have h2 : #S ≤ L := by simpa using card_le_univ S
      rw [productWeight, card_compl, Fintype.card_fin, ← mul_assoc, ← pow_add,
        show #A + #(S \ A) = #S by omega, show L - #A - #(S \ A) = L - #S by omega]
  rw [h, ← mul_sum, sum_pow_mul_eq_add_pow, show q + (1 - q) = 1 by ring, one_pow, mul_one]

/-- A sum over the rates from `S` is a sum over the free sites. -/
theorem sum_eastRates_mul (q : ℝ) (S : Finset (Fin L)) (g : Finset (Fin L) → ℝ) :
    ∑ S', eastRates q L S S' * g S'
      = ∑ x, if IsFree S x then (if x ∈ S then 1 - q else q) * g (flipSite S x) else 0 := by
  simp only [eastRates, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : IsFree S x <;> simp [h, ite_mul]

theorem eastRates_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) (S S' : Finset (Fin L)) :
    0 ≤ eastRates q L S S' := by
  refine sum_nonneg fun x _ => ?_
  split_ifs
  exacts [sub_nonneg.2 hq1, hq, le_rfl]

theorem isRateMatrix_eastRates (hq : 0 ≤ q) (hq1 : q ≤ 1) : IsRateMatrix (eastRates q L) :=
  fun S S' _ => eastRates_nonneg hq hq1 S S'

private theorem productWeight_mul_flip (q : ℝ) (S : Finset (Fin L)) (x : Fin L) :
    productWeight q S * (if x ∈ S then 1 - q else q)
      = productWeight q (flipSite S x) * (if x ∈ flipSite S x then 1 - q else q) := by
  have key : ∀ A : Finset (Fin L), x ∉ A →
      productWeight q A * q = productWeight q (insert x A) * (1 - q) := by
    intro A hx
    have h : #(insert x A) ≤ L := by simpa using card_le_univ (insert x A)
    rw [card_insert_of_notMem hx] at h
    rw [productWeight, productWeight, card_insert_of_notMem hx,
      show L - #A = L - (#A + 1) + 1 by omega, pow_succ, pow_succ]
    ring
  by_cases hx : x ∈ S
  · rw [flipSite_of_mem hx, ite_eq_left hx, ite_eq_right (notMem_erase x S),
      key _ (notMem_erase x S), insert_erase hx]
  · rw [flipSite_of_notMem hx, ite_eq_right hx, ite_eq_left (mem_insert_self x S), key S hx]

/-- **Detailed balance** with respect to the product measure. -/
theorem eastRates_reversible (q : ℝ) (S S' : Finset (Fin L)) :
    productWeight q S * eastRates q L S S' = productWeight q S' * eastRates q L S' S := by
  simp only [eastRates, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : IsFree S x ∧ S' = flipSite S x
  · obtain ⟨hf, rfl⟩ := h
    rw [ite_eq_left (show IsFree S x ∧ flipSite S x = flipSite S x from ⟨hf, rfl⟩),
      ite_eq_left (show IsFree (flipSite S x) x ∧ S = flipSite (flipSite S x) x from
        ⟨isFree_flipSite.2 hf, flipSite_flipSite.symm⟩)]
    exact productWeight_mul_flip q S x
  · have h' : ¬(IsFree S' x ∧ S = flipSite S' x) := by
      rintro ⟨hf, rfl⟩
      exact h ⟨isFree_flipSite.2 hf, flipSite_flipSite.symm⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

/-- **The product measure is stationary.** -/
theorem isStationaryDistribution_productWeight (q : ℝ) (L : ℕ) :
    IsStationaryDistribution (eastRates q L) (productWeight q) := by
  intro S
  refine sum_eq_zero fun S' _ => sub_eq_zero.2 ?_
  unfold flux
  rcases eq_or_ne S S' with rfl | h
  · simp
  · rw [ite_eq_right h.symm, ite_eq_right h, eastRates_reversible]

/-! ### Irreducibility -/

/-- A possible jump of the East chain. -/
def EastStep (S S' : Finset (Fin L)) : Prop := ∃ x, IsFree S x ∧ S' = flipSite S x

theorem EastStep.symm (h : EastStep S S') : EastStep S' S := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, isFree_flipSite.2 hx, flipSite_flipSite.symm⟩

theorem EastStep.rate_pos (h : EastStep S S') (hq : 0 < q) (hq1 : q < 1) :
    S ≠ S' ∧ 0 < eastRates q L S S' := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (x ∈ ·) h
    simp [mem_flipSite] at this
  · have hc : ∀ y : Fin L, 0 < if y ∈ S then 1 - q else q := fun y => by
      split_ifs
      exacts [sub_pos.2 hq1, hq]
    refine sum_pos' (fun y _ => ?_) ⟨x, mem_univ x, ?_⟩
    · split_ifs
      exacts [(sub_pos.2 hq1).le, hq.le, le_rfl]
    · rw [ite_eq_left ⟨hx, rfl⟩]
      exact hc x

private theorem isFree_of_forall_lt (h : ∀ y : Fin L, y.val < x.val → y ∈ S) : IsFree S x := by
  rcases Nat.eq_zero_or_pos x.val with h0 | h0
  · exact .inl h0
  · exact .inr ⟨⟨x.val - 1, by omega⟩, h _ (by simp; omega), by simp; omega⟩

/-- From the filled chain one can reach the chain whose first `n` sites are empty. -/
private theorem reach_initial (n : ℕ) (hn : n ≤ L) :
    Relation.ReflTransGen (EastStep (L := L)) ∅ (univ.filter fun y : Fin L => y.val < n) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    refine (ih (by omega)).tail ⟨⟨n, by omega⟩, isFree_of_forall_lt
      fun y hy => by simpa using hy, ?_⟩
    rw [flipSite_of_notMem (by simp)]
    ext y
    simp [Fin.ext_iff]
    omega

/-- With the first `n` sites empty one can bring them into any state. -/
private theorem reach_of_initial (B : Finset (Fin L)) (n : ℕ) (hn : n ≤ L) (A : Finset (Fin L))
    (hA : ∀ y : Fin L, y.val < n → y ∈ A) :
    Relation.ReflTransGen EastStep A ({y ∈ A | n ≤ y.val} ∪ {y ∈ B | y.val < n}) := by
  induction n generalizing A with
  | zero =>
    have h : A.filter (fun y => 0 ≤ y.val) ∪ B.filter (fun y => y.val < 0) = A := by
      rw [filter_true_of_mem fun y _ => Nat.zero_le _,
        filter_false_of_mem fun y _ => Nat.not_lt_zero _, union_empty]
    rw [h]
  | succ n ih =>
    set x : Fin L := ⟨n, by omega⟩ with hx
    have hxA : x ∈ A := hA x (by simp [hx])
    set A' : Finset (Fin L) := if x ∈ B then A else A.erase x with hA'
    have hstep : Relation.ReflTransGen EastStep A A' := by
      rw [hA']
      split_ifs with h
      · exact .refl
      · refine .single ⟨x, isFree_of_forall_lt fun y hy => hA y ?_, (flipSite_of_mem hxA).symm⟩
        simp only [hx] at hy
        omega
    have hmem : ∀ y : Fin L, y ≠ x → (y ∈ A' ↔ y ∈ A) := fun y hy => by
      rw [hA']
      split_ifs
      exacts [Iff.rfl, by simp [hy]]
    have hlow : ∀ y : Fin L, y.val < n → y ∈ A' := fun y hy =>
      (hmem y fun h => by simp [h, hx] at hy).2 (hA y (by omega))
    refine hstep.trans ?_
    convert ih (by omega) A' hlow using 1
    ext y
    simp only [mem_union, mem_filter]
    by_cases hy : y = x
    · subst hy
      have h1 : x ∈ A' ↔ x ∈ B := by
        rw [hA']
        split_ifs with h
        exacts [iff_of_true hxA h, iff_of_false (notMem_erase x A) h]
      have h2 : x.val = n := by simp [hx]
      simp [h1, h2]
    · have : y.val ≠ n := fun h => hy (Fin.ext h)
      rw [hmem y hy]
      exact or_congr (and_congr_right fun _ => by omega) (and_congr_right fun _ => by omega)

/-- **The East chain is irreducible**: every configuration can be reached from every other one. -/
theorem isIrreducible_eastRates (hq : 0 < q) (hq1 : q < 1) : IsIrreducible (eastRates q L) := by
  have h : ∀ S : Finset (Fin L), Relation.ReflTransGen EastStep ∅ S := fun S => by
    refine (reach_initial L le_rfl).trans ?_
    have h := reach_of_initial S L le_rfl (univ.filter fun y : Fin L => y.val < L) (by simp)
    have e : (univ.filter fun z : Fin L => z.val < L).filter (fun y => L ≤ y.val)
        ∪ S.filter (fun y => y.val < L) = S := by
      ext y
      simp [not_le.2 y.isLt]
    rwa [e] at h
  intro S S'
  have : Std.Symm (EastStep (L := L)) := ⟨fun _ _ h => h.symm⟩
  exact Relation.ReflTransGen.mono (fun a b hab => hab.rate_pos hq hq1) _ _
    ((Std.Symm.symm _ _ (h S)).trans (h S'))

/-! ### Equilibrium -/

private theorem emptyProbability_div (T : ℝ) :
    emptyProbability T = Real.exp (-1 / T) * (1 - emptyProbability T) := by
  have h : Real.exp (-1 / T) = (Real.exp (1 / T))⁻¹ := by rw [neg_div, Real.exp_neg]
  have h1 : 1 + Real.exp (1 / T) ≠ 0 := by positivity
  rw [h, emptyProbability]
  field_simp
  ring

/-- **The product measure is the Boltzmann distribution** `e^{-n/T} / Z` of the energy `n`, the
number of empty sites. -/
theorem productWeight_emptyProbability (T : ℝ) (S : Finset (Fin L)) :
    productWeight (emptyProbability T) S
      = Real.exp (-(#S : ℝ) / T) / (1 + Real.exp (-1 / T)) ^ L := by
  have hS : #S ≤ L := by simpa using card_le_univ S
  have h1 : 1 - emptyProbability T = (1 + Real.exp (-1 / T))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination -emptyProbability_div T
  have hpow : Real.exp (-(#S : ℝ) / T) = Real.exp (-1 / T) ^ #S := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [productWeight]
  conv_lhs => enter [1, 1]; rw [emptyProbability_div T]
  rw [mul_pow, mul_assoc, ← pow_add, add_tsub_cancel_of_le hS, h1, hpow, inv_pow]
  exact (div_eq_mul_inv _ _).symm

/-- **Detailed balance at the temperature `T`** for the energy `#S`. -/
theorem isLocalDetailedBalance_eastRates :
    IsLocalDetailedBalance T⁻¹ (fun S : Finset (Fin L) => (#S : ℝ)) (fun _ _ => 0)
      (eastRates (emptyProbability T) L) := by
  intro S S' _ h
  have hq := emptyProbability_pos (T := T)
  have hq1 := emptyProbability_lt_one (T := T)
  have hπ := productWeight_pos (L := L) hq hq1
  have hrev := eastRates_reversible (emptyProbability T) S S'
  have h' : 0 < eastRates (emptyProbability T) L S' S := by
    refine pos_of_mul_pos_right ?_ (hπ S').le
    rw [← hrev]
    exact mul_pos (hπ S) h
  have hr : eastRates (emptyProbability T) L S S' / eastRates (emptyProbability T) L S' S
      = productWeight (emptyProbability T) S' / productWeight (emptyProbability T) S := by
    rw [div_eq_div_iff h'.ne' (hπ S).ne', mul_comm, hrev]
  have hZ : (1 + Real.exp (-1 / T)) ^ L ≠ 0 := by positivity
  rw [hr, productWeight_emptyProbability, productWeight_emptyProbability,
    div_div_div_cancel_right₀ hZ, ← Real.exp_sub, Real.log_exp]
  ring

/-- The free energy `-T log Z` of the chain, `Z = ∑_S e^{-#S/T}`. -/
noncomputable def eastFreeEnergy (L : ℕ) (T : ℝ) : ℝ :=
  -T * Real.log (∑ S : Finset (Fin L), Real.exp (-(#S : ℝ) / T))

/-- **The free energy is that of independent sites**: `-L T log (1 + e^{-1/T})`. -/
theorem eastFreeEnergy_eq (L : ℕ) (T : ℝ) :
    eastFreeEnergy L T = L * (-T * Real.log (1 + Real.exp (-1 / T))) := by
  have hZ : ∑ S : Finset (Fin L), Real.exp (-(#S : ℝ) / T) = (1 + Real.exp (-1 / T)) ^ L := by
    have h := sum_pow_mul_eq_add_pow (Real.exp (-1 / T)) 1 (univ : Finset (Fin L))
    rw [powerset_univ, card_univ, Fintype.card_fin, add_comm] at h
    rw [← h]
    refine sum_congr rfl fun S _ => ?_
    rw [one_pow, mul_one, ← Real.exp_natCast_mul]
    congr 1
    ring
  rw [eastFreeEnergy, hZ, Real.log_pow]
  ring

/-- **There is no transition in equilibrium**: the free energy is an analytic function of the
temperature, for every length. -/
theorem analyticOnNhd_eastFreeEnergy (L : ℕ) :
    AnalyticOnNhd ℝ (eastFreeEnergy L) (Set.Ioi 0) := by
  intro T hT
  rw [show eastFreeEnergy L = fun T => L * (-T * Real.log (1 + Real.exp (-1 / T))) from
    funext (eastFreeEnergy_eq L)]
  have h : AnalyticAt ℝ (fun T : ℝ => 1 + Real.exp (-1 / T)) T :=
    analyticAt_const.add (analyticAt_const.div analyticAt_id (ne_of_gt hT)).rexp
  exact analyticAt_const.mul (analyticAt_id.neg.mul (h.log (by positivity)))

end PhysicsMath.StatisticalMechanics.GlassyDynamics
