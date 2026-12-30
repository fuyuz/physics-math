module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.OrderClosed
public import PhysicsMath.Mathematics.SignValue

/-!
# Cover's count: how many labellings a perceptron can realize

A perceptron with `N` weights and no threshold realizes the labelling `σ ∈ {±1}^P` of `P` inputs
`x_i ∈ ℝ^N` if some linear functional `w` has `σ_i w(x_i) > 0` for all `i`. For inputs in general
position the number of such labellings does not depend on the inputs: it is
`2 ∑_{k < N} C(P - 1, k)`. For `P = 2N` it is exactly half of all labellings.

## Physical assumptions
Those of `NeuralNetworks/Perceptron.lean`.

## Main definitions
- `linearLabellings x`: the labellings of the points `x` that a linear functional realizes
- `InGeneralPosition n x`: every `n` or fewer of the points are linearly independent

## Main results
- `ncard_linearLabellings`: **Cover's theorem**
- `two_mul_ncard_linearLabellings_of_two_mul`: at `P = 2N` half of all labellings
- `inGeneralPosition_momentCurve`: points in general position exist, for every `P` and `N`

## References
- T. M. Cover, *Geometrical and Statistical Properties of Systems of Linear Inequalities with
  Applications in Pattern Recognition*, IEEE Trans. Electron. Comput. **EC-14**, 326 (1965),
  doi 10.1109/PGEC.1965.264137
-/

@[expose] public section

open Finset Filter Module Polynomial
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {P n : ℕ}

/-- The labellings `σ` of the points `x_i` for which a linear functional `w` has
`σ_i w(x_i) > 0` for every `i`. -/
def linearLabellings (x : Fin P → E) : Set (Fin P → ℤˣ) :=
  {σ | ∃ w : E →ₗ[ℝ] ℝ, ∀ i, 0 < signValue (σ i) * w (x i)}

/-- Every `n` or fewer of the points are linearly independent. -/
def InGeneralPosition (n : ℕ) (x : Fin P → E) : Prop :=
  ∀ s : Finset (Fin P), s.card ≤ n → ∀ c : Fin P → ℝ, ∑ i ∈ s, c i • x i = 0 → ∀ i ∈ s, c i = 0

/-- The numbers that the recursion of Cover produces. -/
private def coverNumber : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | P + 1, n + 1 => coverNumber P (n + 1) + coverNumber P n

private theorem coverNumber_succ (P n : ℕ) :
    coverNumber (P + 1) n = 2 * ∑ k ∈ range n, P.choose k := by
  induction P generalizing n with
  | zero =>
    cases n with
    | zero => simp [coverNumber]
    | succ n => simp [coverNumber, sum_range_succ']
  | succ P ih =>
    cases n with
    | zero => simp [coverNumber]
    | succ n =>
      rw [coverNumber, ih, ih, ← mul_add]
      congr 1
      rw [sum_range_succ' (fun k => (P + 1).choose k)]
      simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
      rw [sum_range_succ' (fun k => P.choose k)]
      simp only [Nat.choose_zero_right]
      ring

/-- A functional that realizes a labelling can be changed so that it does not vanish at a further
point, on either side on which it is not yet strictly. -/
private theorem exists_functional_ne {x : Fin P → E} {z : E} (hz : z ≠ 0) {σ : Fin P → ℤˣ}
    {w : E →ₗ[ℝ] ℝ} (hw : ∀ i, 0 < signValue (σ i) * w (x i)) (u : ℤˣ)
    (h0 : 0 ≤ signValue u * w z) :
    ∃ w' : E →ₗ[ℝ] ℝ, (∀ i, 0 < signValue (σ i) * w' (x i)) ∧ 0 < signValue u * w' z := by
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] ℝ, φ z ≠ 0 := by
    by_contra h
    exact hz ((forall_dual_apply_eq_zero_iff ℝ z).1 fun φ => not_not.1 fun hφ => h ⟨φ, hφ⟩)
  set ψ : E →ₗ[ℝ] ℝ := (signValue u * (φ z)⁻¹) • φ with hψ
  have hψz : signValue u * ψ z = 1 := by
    rw [hψ, LinearMap.smul_apply, smul_eq_mul, mul_assoc (signValue u), inv_mul_cancel₀ hφ,
      mul_one, signValue_mul_self]
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, 0 < signValue (σ i) * (w (x i) + e * ψ (x i)) := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun e : ℝ => signValue (σ i) * (w (x i) + e * ψ (x i)) := by fun_prop
    refine (hc.tendsto 0).eventually_const_lt ?_
    simpa using hw i
  obtain ⟨e, he, he0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨w + e • ψ, fun i => by simpa using he i, ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, mul_left_comm, hψz,
    mul_one]
  exact add_pos_of_nonneg_of_pos h0 he0

/-- The labellings of one point more: those of the old points, and once more those that a
functional vanishing at the new point realizes. -/
private theorem ncard_linearLabellings_succ (x : Fin (P + 1) → E) (hz : x (Fin.last P) ≠ 0) :
    (linearLabellings x).ncard
      = (linearLabellings (x ∘ Fin.castSucc)).ncard
        + (linearLabellings (Submodule.mkQ (ℝ ∙ x (Fin.last P)) ∘ x ∘ Fin.castSucc)).ncard := by
  set z := x (Fin.last P) with hzdef
  set y := x ∘ Fin.castSucc with hy
  set A : ℤˣ → Set (Fin P → ℤˣ) := fun u =>
    {σ | ∃ w : E →ₗ[ℝ] ℝ, (∀ i, 0 < signValue (σ i) * w (y i)) ∧ 0 < signValue u * w z} with hA
  have hsplit : (linearLabellings x).ncard = (A 1).ncard + (A (-1)).ncard := by
    set f : ℤˣ → (Fin P → ℤˣ) → (Fin (P + 1) → ℤˣ) := fun u σ => Fin.snoc σ u with hf
    have hinj : ∀ u, Function.Injective (f u) := fun u a b h => (Fin.snoc_inj.1 h).1
    have h : linearLabellings x = f 1 '' A 1 ∪ f (-1) '' A (-1) := by
      have key : ∀ σ : Fin (P + 1) → ℤˣ,
          σ ∈ linearLabellings x ↔ Fin.init σ ∈ A (σ (Fin.last P)) := fun σ => by
        refine exists_congr fun w => ?_
        rw [Fin.forall_fin_succ']
        rfl
      ext σ
      constructor
      · intro hσ
        have h1 := (key σ).1 hσ
        rcases Int.units_eq_one_or (σ (Fin.last P)) with h | h
        · exact .inl ⟨Fin.init σ, h ▸ h1, by rw [hf, ← h]; exact Fin.snoc_init_self σ⟩
        · exact .inr ⟨Fin.init σ, h ▸ h1, by rw [hf, ← h]; exact Fin.snoc_init_self σ⟩
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) <;>
          exact (key _).2 (by simpa [hf] using hτ)
    rw [h, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (hinj 1), Set.ncard_image_of_injective _ (hinj (-1))]
    rw [Set.disjoint_left]
    rintro σ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact absurd (Fin.snoc_inj.1 h).2 (by decide)
  have hunion : A 1 ∪ A (-1) = linearLabellings y := by
    refine Set.Subset.antisymm ?_ fun σ ⟨w, hw⟩ => ?_
    · rintro σ (⟨w, hw, _⟩ | ⟨w, hw, _⟩) <;> exact ⟨w, hw⟩
    rcases le_total 0 (w z) with h | h
    · exact .inl (exists_functional_ne hz hw 1 (by simpa using h))
    · exact .inr (exists_functional_ne hz hw (-1) (by simpa using h))
  have hinter : A 1 ∩ A (-1) = linearLabellings (Submodule.mkQ (ℝ ∙ z) ∘ y) := by
    ext σ
    constructor
    · rintro ⟨⟨w₁, h1, p1⟩, ⟨w₂, h2, p2⟩⟩
      rw [signValue_one, one_mul] at p1
      rw [signValue_neg_one, neg_one_mul, neg_pos] at p2
      set w : E →ₗ[ℝ] ℝ := w₁ z • w₂ - w₂ z • w₁ with hw
      have hwz : w z = 0 := by
        rw [hw, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_comm, sub_self]
      have hle : ℝ ∙ z ≤ LinearMap.ker w :=
        (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 hwz)
      refine ⟨(ℝ ∙ z).liftQ w hle, fun i => ?_⟩
      have e : (ℝ ∙ z).liftQ w hle ((Submodule.mkQ (ℝ ∙ z) ∘ y) i) = w (y i) := rfl
      have e' : signValue (σ i) * w (y i)
          = w₁ z * (signValue (σ i) * w₂ (y i)) + -w₂ z * (signValue (σ i) * w₁ (y i)) := by
        rw [hw, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [e, e']
      exact add_pos (mul_pos p1 (h2 i)) (mul_pos (neg_pos.2 p2) (h1 i))
    · rintro ⟨w, hw⟩
      have h0 : (w ∘ₗ Submodule.mkQ (ℝ ∙ z)) z = 0 := by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self z), map_zero]
      exact ⟨exists_functional_ne hz (w := w ∘ₗ Submodule.mkQ (ℝ ∙ z)) hw 1
          (by rw [h0, mul_zero]),
        exists_functional_ne hz (w := w ∘ₗ Submodule.mkQ (ℝ ∙ z)) hw (-1)
          (by rw [h0, mul_zero])⟩
  rw [hsplit, ← Set.ncard_union_add_ncard_inter (A 1) (A (-1)) (Set.toFinite _)
    (Set.toFinite _), hunion, hinter]

private theorem InGeneralPosition.castSucc {x : Fin (P + 1) → E} (h : InGeneralPosition n x) :
    InGeneralPosition n (x ∘ Fin.castSucc) := fun s hs c hc i hi => by
  have h' := h (s.map Fin.castSuccEmb) (by rwa [card_map])
    (Fin.snoc c 0 : Fin (P + 1) → ℝ) (by
      rw [sum_map]
      simpa using hc) i.castSucc (mem_map_of_mem _ hi)
  simpa using h'

/-- The other points stay in general position if one point is divided out. -/
private theorem InGeneralPosition.mkQ {x : Fin (P + 1) → E} (h : InGeneralPosition (n + 1) x) :
    InGeneralPosition n
      (Submodule.mkQ (ℝ ∙ x (Fin.last P)) ∘ x ∘ Fin.castSucc) := fun s hs c hc i hi => by
  have hmem : ∑ j ∈ s, c j • x j.castSucc ∈ ℝ ∙ x (Fin.last P) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul, Function.comp_apply] using hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have hlast : Fin.last P ∉ s.map Fin.castSuccEmb := fun hm => by
    obtain ⟨j, _, hj⟩ := mem_map.1 hm
    exact Fin.castSucc_ne_last j hj
  have h' := h (insert (Fin.last P) (s.map Fin.castSuccEmb))
    (by rw [card_insert_of_notMem hlast, card_map]; omega)
    (Fin.snoc c (-a) : Fin (P + 1) → ℝ) (by
      rw [sum_insert hlast, sum_map]
      simp only [Fin.snoc_last, Fin.coe_castSuccEmb, Fin.snoc_castSucc]
      rw [← ha, neg_smul, neg_add_cancel]) i.castSucc
    (mem_insert_of_mem (mem_map_of_mem _ hi))
  simpa using h'

private theorem ncard_linearLabellings_eq_coverNumber :
    ∀ (P : ℕ) {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (x : Fin P → E), InGeneralPosition (finrank ℝ E) x →
      (linearLabellings x).ncard = coverNumber P (finrank ℝ E)
  | 0, E, _, _, _, x, _ => by
    have h : linearLabellings x = Set.univ :=
      Set.eq_univ_of_forall fun σ => ⟨0, fun i => i.elim0⟩
    rw [h, Set.ncard_univ, Nat.card_unique, coverNumber]
  | P + 1, E, _, _, _, x, hx => by
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
    · have h : linearLabellings x = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun σ ⟨w, hw⟩ => ?_
        have : Subsingleton E := finrank_zero_iff.1 h0
        have := hw 0
        rw [Subsingleton.elim (x 0) 0, map_zero, mul_zero] at this
        exact lt_irrefl _ this
      rw [h, Set.ncard_empty, h0, coverNumber]
    obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    have hz : x (Fin.last P) ≠ 0 := fun h => by
      have := hx {Fin.last P} (by rw [card_singleton]; omega) (fun _ => 1)
        (by rw [sum_singleton, h, smul_zero]) _ (mem_singleton_self _)
      exact one_ne_zero this
    have hq : finrank ℝ (E ⧸ ℝ ∙ x (Fin.last P)) = m := by
      have := Submodule.finrank_quotient_add_finrank (ℝ ∙ x (Fin.last P))
      rw [finrank_span_singleton hz, hm] at this
      omega
    rw [hm] at hx
    rw [ncard_linearLabellings_succ x hz,
      ncard_linearLabellings_eq_coverNumber P (x ∘ Fin.castSucc) (hm ▸ hx.castSucc),
      ncard_linearLabellings_eq_coverNumber P _ (hq.symm ▸ hx.mkQ), hq, hm, coverNumber]

/-- **Cover's theorem**: `P + 1` points in general position in a space of dimension `N` have
`2 ∑_{k < N} C(P, k)` labellings that a linear functional realizes. -/
theorem ncard_linearLabellings [FiniteDimensional ℝ E] (x : Fin (P + 1) → E)
    (hx : InGeneralPosition (finrank ℝ E) x) :
    (linearLabellings x).ncard = 2 * ∑ k ∈ range (finrank ℝ E), P.choose k := by
  rw [ncard_linearLabellings_eq_coverNumber _ x hx, coverNumber_succ]

/-- **The capacity of the perceptron**: of the labellings of `2N` points in general position in
dimension `N ≥ 1` exactly half can be realized. -/
theorem two_mul_ncard_linearLabellings_of_two_mul [FiniteDimensional ℝ E]
    (hN : 0 < finrank ℝ E) (x : Fin (2 * finrank ℝ E) → E)
    (hx : InGeneralPosition (finrank ℝ E) x) :
    2 * (linearLabellings x).ncard = 2 ^ (2 * finrank ℝ E) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hN).symm⟩
  rw [ncard_linearLabellings_eq_coverNumber _ x hx, hm,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coverNumber_succ,
    Nat.sum_range_choose_halfway, pow_succ, pow_succ, pow_mul]
  ring

/-- **Points in general position exist**: the points `(1, t_i, …, t_i^{n-1})` with different
`t_i`. -/
theorem inGeneralPosition_momentCurve {t : Fin P → ℝ} (ht : Function.Injective t) (n : ℕ) :
    InGeneralPosition n fun (i : Fin P) (k : Fin n) => t i ^ (k : ℕ) := by
  intro s hs c hc j hj
  set L : ℝ[X] := ∏ i ∈ s.erase j, (X - C (t i)) with hL
  have hdeg : L.natDegree < n := by
    rw [hL, natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hj]
    have := card_pos.2 ⟨j, hj⟩
    omega
  have h0 : ∑ i ∈ s, c i * L.eval (t i) = 0 := by
    have h : ∀ k : Fin n, ∑ i ∈ s, c i * t i ^ (k : ℕ) = 0 := fun k => by
      have := congrFun hc k
      simpa [Finset.sum_apply] using this
    simp only [eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    have e : ∑ i ∈ s, c i * (L.coeff k * t i ^ k) = L.coeff k * ∑ i ∈ s, c i * t i ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e, h ⟨k, mem_range.1 hk⟩, mul_zero]
  have hvan : ∀ i ∈ s, i ≠ j → L.eval (t i) = 0 := fun i hi hij => by
    rw [hL, eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨hij, hi⟩) (by simp)
  rw [sum_eq_single j (fun i hi hij => by rw [hvan i hi hij, mul_zero])
    (fun h => absurd hj h)] at h0
  refine (mul_eq_zero.1 h0).resolve_right ?_
  rw [hL, eval_prod]
  refine prod_ne_zero_iff.2 fun i hi => ?_
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => (mem_erase.1 hi).1 (ht h).symm

end PhysicsMath.StatisticalMechanics.NeuralNetworks
