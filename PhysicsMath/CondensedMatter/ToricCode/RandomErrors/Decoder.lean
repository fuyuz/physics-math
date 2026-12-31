module

public import PhysicsMath.CondensedMatter.ToricCode.Indistinguishability
public import PhysicsMath.Mathematics.CoinEvents

/-!
# Random flips of the qubits and the decoder of the smallest weight

Every edge of a two-dimensional complex carries, independently and with the probability `p`, a flip:
the noise applies `Z^e` for a random chain `e`. One measures the syndrome `∂e` and applies a chain
`e'` with the same syndrome. The stored state is restored exactly if `e + e'` is a boundary. A
**decoder of the smallest weight** chooses for every syndrome a chain with the fewest edges.

## Physical assumptions
None beyond the postulates of quantum mechanics. The inputs of the model: the flips of different
qubits are independent and of the same probability, and measurement and correction are perfect.

## Main definitions
- `chainWeight p e = p^|e| (1 - p)^(E - |e|)`
- `IsDecoder C dec`, `IsMinWeightDecoder C dec`
- `failureProbability C dec p`

## Main results
- `exists_isMinWeightDecoder`
- `half_le_card_errors`: at least half of a closed chain contained in error plus correction carries
  errors

## Not covered
Faulty syndrome measurements and faulty gates (fault tolerance), other decoders, correlated errors.

## References
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys.
  **43**, 4452 (2002), doi 10.1063/1.1499754
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]

/-! ### Chains as sets of edges -/

omit [DecidableEq E] in
private theorem bit_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  have key : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  exact key x h

/-- The edges of a chain. -/
def chainSupport (e : E → ZMod 2) : Finset E := univ.filter fun x => e x ≠ 0

/-- The chain of a set of edges. -/
def chainOf (S : Finset E) : E → ZMod 2 := fun x => if x ∈ S then 1 else 0

@[simp]
theorem chainSupport_chainOf (S : Finset E) : chainSupport (chainOf S) = S := by
  ext x
  simp [chainSupport, chainOf]

@[simp]
theorem chainOf_chainSupport (e : E → ZMod 2) : chainOf (chainSupport e) = e := by
  funext x
  simp only [chainOf, chainSupport, mem_filter, mem_univ, true_and]
  split_ifs with h
  · exact (bit_eq_one h).symm
  · exact (not_not.1 h).symm

/-- Chains over `ZMod 2` are sets of edges. -/
def chainEquiv : (E → ZMod 2) ≃ Finset E :=
  ⟨chainSupport, chainOf, chainOf_chainSupport, chainSupport_chainOf⟩

/-! ### The probability of a chain -/

/-- The probability that exactly the edges of the chain `e` are flipped. -/
def chainWeight (p : ℝ) (e : E → ZMod 2) : ℝ :=
  p ^ hammingNorm e * (1 - p) ^ (Fintype.card E - hammingNorm e)

theorem chainWeight_eq_coinWeight (p : ℝ) (e : E → ZMod 2) :
    chainWeight p e = coinWeight (fun _ => p) (chainSupport e) := by
  rw [chainWeight, coinWeight, prod_const, prod_const, card_compl]
  rfl

omit [DecidableEq E] in
theorem chainWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : E → ZMod 2) :
    0 ≤ chainWeight p e :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

/-- A sum over chains with their probabilities is a sum over sets of flipped edges. -/
theorem sum_chainWeight_mul (p : ℝ) (f : Finset E → ℝ) :
    ∑ e : E → ZMod 2, chainWeight p e * f (chainSupport e)
      = ∑ S, coinWeight (fun _ => p) S * f S := by
  simp only [chainWeight_eq_coinWeight]
  exact chainEquiv.sum_comp fun S => coinWeight (fun _ => p) S * f S

theorem sum_chainWeight (p : ℝ) : ∑ e : E → ZMod 2, chainWeight p e = 1 := by
  have h := sum_chainWeight_mul (E := E) p 1
  simpa [sum_coinWeight] using h

/-! ### Decoders -/

variable (C : Complex2 V E F)

/-- A **decoder** returns for every syndrome `∂e` a chain with this syndrome. -/
def IsDecoder (dec : (V → ZMod 2) → E → ZMod 2) : Prop :=
  ∀ e : E → ZMod 2, C.d1 *ᵥ dec (C.d1 *ᵥ e) = C.d1 *ᵥ e

/-- A **decoder of the smallest weight**: the returned chain has as few edges as possible. -/
structure IsMinWeightDecoder (dec : (V → ZMod 2) → E → ZMod 2) : Prop where
  /-- The returned chain has the given syndrome. -/
  syndrome : IsDecoder C dec
  /-- No chain with the same syndrome has fewer edges. -/
  minimal : ∀ e : E → ZMod 2, hammingNorm (dec (C.d1 *ᵥ e)) ≤ hammingNorm e

omit [Fintype F] in
/-- Decoders of the smallest weight exist. -/
theorem exists_isMinWeightDecoder : ∃ dec, IsMinWeightDecoder C dec := by
  classical
  have h : ∀ s : V → ZMod 2, ∃ c : E → ZMod 2, (∃ e, C.d1 *ᵥ e = s) →
      C.d1 *ᵥ c = s ∧ ∀ e, C.d1 *ᵥ e = s → hammingNorm c ≤ hammingNorm e := by
    intro s
    by_cases hs : ∃ e, C.d1 *ᵥ e = s
    · obtain ⟨e, he⟩ := hs
      obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun c => C.d1 *ᵥ c = s) hammingNorm
        ⟨e, mem_filter.2 ⟨mem_univ _, he⟩⟩
      exact ⟨c, fun _ => ⟨(mem_filter.1 hc).2, fun e he => hmin e (mem_filter.2 ⟨mem_univ _, he⟩)⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose dec hdec using h
  exact ⟨dec, fun e => (hdec _ ⟨e, rfl⟩).1, fun e => (hdec _ ⟨e, rfl⟩).2 e rfl⟩

omit [Fintype V] [Fintype F] [DecidableEq E] in
/-- Error plus correction is a closed chain. -/
theorem d1_mulVec_add_decoder {dec : (V → ZMod 2) → E → ZMod 2} (h : IsDecoder C dec)
    (e : E → ZMod 2) : C.d1 *ᵥ (e + dec (C.d1 *ᵥ e)) = 0 := by
  rw [mulVec_add, h, add_self_binary]

omit [Fintype V] [Fintype F] in
/-- **At least half of a closed chain inside error plus correction carries errors**: otherwise
adding it to the correction would give a shorter chain with the same syndrome. -/
theorem half_le_card_errors {dec : (V → ZMod 2) → E → ZMod 2} (hdec : IsMinWeightDecoder C dec)
    (e : E → ZMod 2) {c : Finset E} (hc : C.d1 *ᵥ chainOf c = 0)
    (hsub : ∀ x ∈ c, (e + dec (C.d1 *ᵥ e)) x = 1) : #c ≤ 2 * #(c ∩ chainSupport e) := by
  set d := dec (C.d1 *ᵥ e) with hd
  have hsyn : C.d1 *ᵥ (d + chainOf c) = C.d1 *ᵥ e := by
    rw [mulVec_add, hc, add_zero]
    exact hdec.syndrome e
  have hmin : hammingNorm d ≤ hammingNorm (d + chainOf c) := by
    have h := hdec.minimal (d + chainOf c)
    rwa [hsyn] at h
  have hsupp : chainSupport (d + chainOf c) = (chainSupport d \ c) ∪ (c \ chainSupport d) := by
    ext x
    have key : ∀ y : ZMod 2, y + 1 ≠ 0 ↔ ¬ y ≠ 0 := by decide
    have hx0 : x ∈ chainSupport (d + chainOf c) ↔ (d x + if x ∈ c then 1 else 0) ≠ 0 := by
      simp only [chainSupport, mem_filter, mem_univ, true_and]
      rfl
    have hx1 : x ∈ chainSupport d ↔ d x ≠ 0 := by
      simp only [chainSupport, mem_filter, mem_univ, true_and]
    rw [hx0, mem_union, mem_sdiff, mem_sdiff, hx1]
    by_cases hx : x ∈ c
    · rw [ite_eq_left hx, key]
      simp only [hx, not_true_eq_false, and_false, false_or, true_and]
    · rw [ite_eq_right hx, add_zero]
      simp only [hx, not_false_eq_true, and_true, false_and, or_false]
  have herr : c \ chainSupport d = c ∩ chainSupport e := by
    ext x
    rw [mem_sdiff, mem_inter]
    refine and_congr_right fun hx => ?_
    have key : ∀ a b : ZMod 2, a + b = 1 → (¬ b ≠ 0 ↔ a ≠ 0) := by decide
    simpa only [chainSupport, mem_filter, mem_univ, true_and] using
      key (e x) (d x) (hsub x hx)
  change #(chainSupport d) ≤ #(chainSupport (d + chainOf c)) at hmin
  rw [hsupp, card_union_of_disjoint disjoint_sdiff_sdiff, herr] at hmin
  have h1 := card_sdiff_add_card_inter (chainSupport d) c
  have h2 := card_sdiff_add_card_inter c (chainSupport d)
  rw [herr, inter_comm c (chainSupport d)] at h2
  omega

/-! ### Failure -/

/-- The probability that the decoder fails: error plus correction is not a boundary. -/
noncomputable def failureProbability (dec : (V → ZMod 2) → E → ZMod 2) (p : ℝ) : ℝ := by
  classical
  exact ∑ e : E → ZMod 2 with e + dec (C.d1 *ᵥ e) ∉ C.boundaries, chainWeight p e

omit [Fintype V] in
theorem failureProbability_nonneg (dec : (V → ZMod 2) → E → ZMod 2) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) : 0 ≤ failureProbability C dec p :=
  sum_nonneg fun e _ => chainWeight_nonneg h0 h1 e

end PhysicsMath.CondensedMatter.ToricCode
