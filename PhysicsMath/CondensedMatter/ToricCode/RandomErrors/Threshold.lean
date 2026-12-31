module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.CondensedMatter.ToricCode.RandomErrors.Walks
public import PhysicsMath.Mathematics.CoinUnionBound

/-!
# The threshold of the toric code for random errors

Flip every qubit of the toric code on the `L₁ × L₂` torus independently with the probability `p`,
measure the syndrome and apply a chain of the smallest weight with this syndrome. The decoder fails
only if some closed walk that is not a boundary has errors on at least half of its edges. Counting
these walks, for `p < 1/36` the probability of failure on the `L × L` torus is at most
`C L² (6√p)^L` and tends to zero. At `p = 1/2` every decoder fails with the probability `3/4` on
every torus. So the largest `p` up to which the decoder of the smallest weight works lies between
`1/36` and `1/2`; its value is known only numerically.

## Physical assumptions
None beyond the postulates of quantum mechanics. The inputs of the model: the flips of different
qubits are independent and of the same probability, and measurement and correction are perfect.

## Main results
- `failureProbability_torus_le_sum`, `failureProbability_torus_le`
- `tendsto_failureProbability_torus`: **the threshold**
- `failureProbability_half`, `failureProbability_torus_half`: nothing is learnt at `p = 1/2`

## Not covered
Faulty syndromes and faulty gates (fault tolerance), other decoders, correlated errors, the code
at a positive temperature.

## References
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys.
  **43**, 4452 (2002), doi 10.1063/1.1499754
- A. G. Fowler, *Proof of Finite Surface Code Threshold for Matching*, Phys. Rev. Lett. **109**,
  180502 (2012), doi 10.1103/PhysRevLett.109.180502
-/

@[expose] public section

open Matrix Finset Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- **The union bound over closed walks**: the decoder fails at most with the probability
`∑_{ℓ ≥ min L₁ L₂} L₁ L₂ · 4 · 3^(ℓ-1) · 2^ℓ · p^(ℓ/2)`. -/
theorem failureProbability_torus_le_sum {dec : (TorusVertex L₁ L₂ → ZMod 2) →
    TorusEdge L₁ L₂ → ZMod 2} (hdec : IsMinWeightDecoder (torus L₁ L₂) dec) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    failureProbability (torus L₁ L₂) dec p
      ≤ ∑ ℓ ∈ Ico (min L₁ L₂) (Fintype.card (TorusEdge L₁ L₂) + 1),
          (L₁ * L₂ * (4 * 3 ^ (ℓ - 1)) : ℕ) * (2 ^ ℓ * √p ^ ℓ) := by
  classical
  set C := torus L₁ L₂ with hC
  set I := Ico (min L₁ L₂) (Fintype.card (TorusEdge L₁ L₂) + 1) with hI
  set w : Finset (TorusEdge L₁ L₂) → ℝ := coinWeight (fun _ => p) with hw
  have hwnn : ∀ S, 0 ≤ w S := coinWeight_nonneg (fun _ => h0) (fun _ => h1)
  -- a failure needs a closed walk with errors on half of its edges
  have hfail : ∀ e : TorusEdge L₁ L₂ → ZMod 2, e + dec (C.d1 *ᵥ e) ∉ C.boundaries →
      ∃ ℓ ∈ I, ∃ c ∈ cycleSets L₁ L₂ ℓ, (ℓ + 1) / 2 ≤ #(c ∩ chainSupport e) := by
    intro e he
    obtain ⟨ℓ, c, hc, h⟩ := exists_cycleSet (d1_mulVec_add_decoder C hdec.syndrome e) he
    have hcard := card_of_mem_cycleSets hc
    refine ⟨ℓ, mem_Ico.2 ⟨min_le_of_mem_cycleSets hc, ?_⟩, c, hc, ?_⟩
    · exact Nat.lt_succ_of_le (hcard ▸ c.card_le_univ)
    · have h2 := half_le_card_errors C hdec e (d1_mulVec_of_mem_cycleSets hc) h
      omega
  have hbound : failureProbability C dec p
      ≤ ∑ ℓ ∈ I, ∑ c ∈ cycleSets L₁ L₂ ℓ,
          ∑ S with (ℓ + 1) / 2 ≤ #(c ∩ S), w S := by
    have h2 : ∀ ℓ, ∀ c : Finset (TorusEdge L₁ L₂), ∑ S with (ℓ + 1) / 2 ≤ #(c ∩ S), w S
        = ∑ e : TorusEdge L₁ L₂ → ZMod 2,
          if (ℓ + 1) / 2 ≤ #(c ∩ chainSupport e) then chainWeight p e else 0 := by
      intro ℓ c
      have h := sum_chainWeight_mul (E := TorusEdge L₁ L₂) p
        fun S => if (ℓ + 1) / 2 ≤ #(c ∩ S) then 1 else 0
      simp only [mul_ite, mul_one, mul_zero] at h
      rw [sum_filter, h]
    have hnn : ∀ e : TorusEdge L₁ L₂ → ZMod 2, 0 ≤ chainWeight p e := chainWeight_nonneg h0 h1
    have hnn' : ∀ (e : TorusEdge L₁ L₂ → ZMod 2) (ℓ : ℕ) (c : Finset (TorusEdge L₁ L₂)),
        0 ≤ if (ℓ + 1) / 2 ≤ #(c ∩ chainSupport e) then chainWeight p e else 0 := fun e ℓ c => by
      split_ifs
      exacts [hnn e, le_rfl]
    simp only [h2]
    rw [sum_congr rfl fun ℓ _ => sum_comm, sum_comm, failureProbability, sum_filter]
    refine sum_le_sum fun e _ => ?_
    split_ifs with he
    · exact sum_nonneg fun ℓ _ => sum_nonneg fun c _ => hnn' e ℓ c
    · obtain ⟨ℓ, hℓ, c, hc, h⟩ := hfail e he
      refine le_trans ?_ (single_le_sum (fun ℓ _ => sum_nonneg fun c _ => hnn' e ℓ c) hℓ)
      refine le_trans ?_ (single_le_sum (fun c _ => hnn' e ℓ c) hc)
      rw [ite_eq_left h]
  refine hbound.trans (sum_le_sum fun ℓ _ => ?_)
  have hsqrt1 : √p ≤ 1 := Real.sqrt_le_one.2 h1
  have hterm : ∀ c ∈ cycleSets L₁ L₂ ℓ,
      ∑ S with (ℓ + 1) / 2 ≤ #(c ∩ S), w S ≤ 2 ^ ℓ * √p ^ ℓ := by
    intro c hc
    refine (sum_coinWeight_card_inter_le h0 h1 c _).trans ?_
    rw [card_of_mem_cycleSets hc]
    refine mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow ℓ _) ?_ (pow_nonneg h0 _)
      (by positivity)
    conv_lhs => rw [← Real.sq_sqrt h0]
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt1 (by omega)
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cycleSets_le ℓ) (by positivity)

/-- **Below `p = 1/36`** the probability of failure is exponentially small in the width of the
torus. -/
theorem failureProbability_torus_le {dec : (TorusVertex L₁ L₂ → ZMod 2) →
    TorusEdge L₁ L₂ → ZMod 2} (hdec : IsMinWeightDecoder (torus L₁ L₂) dec) {p : ℝ}
    (h0 : 0 ≤ p) (hp : p < 1 / 36) :
    failureProbability (torus L₁ L₂) dec p
      ≤ 4 / (3 * (1 - 6 * √p)) * (L₁ * L₂) * (6 * √p) ^ min L₁ L₂ := by
  have h1 : p ≤ 1 := hp.le.trans (by norm_num)
  set x := 6 * √p with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have h : √p < 1 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hp.trans_eq (by norm_num)
    rw [hx]
    linarith
  have hm : 0 < min L₁ L₂ := lt_min (Nat.pos_of_neZero _) (Nat.pos_of_neZero _)
  refine (failureProbability_torus_le_sum hdec h0 h1).trans ?_
  have hterm : ∀ ℓ ∈ Ico (min L₁ L₂) (Fintype.card (TorusEdge L₁ L₂) + 1),
      ((L₁ * L₂ * (4 * 3 ^ (ℓ - 1)) : ℕ) : ℝ) * (2 ^ ℓ * √p ^ ℓ)
        = 4 / 3 * (L₁ * L₂) * x ^ ℓ := by
    intro ℓ hℓ
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := (mem_Ico.1 hℓ).1; omega⟩
    have h6 : x = 3 * 2 * √p := by
      rw [hx]
      ring
    rw [h6, Nat.add_sub_cancel, mul_pow, mul_pow, pow_succ (3 : ℝ)]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hx0 hx1) (by positivity)).trans
    (le_of_eq ?_)
  have h2 : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  field_simp

/-- **The threshold**: for `p < 1/36` the decoder of the smallest weight fails on the
`(L+1) × (L+1)` torus with a probability that tends to zero as `L → ∞`. -/
theorem tendsto_failureProbability_torus
    (dec : ∀ L : ℕ, (TorusVertex (L + 1) (L + 1) → ZMod 2) → TorusEdge (L + 1) (L + 1) → ZMod 2)
    (hdec : ∀ L, IsMinWeightDecoder (torus (L + 1) (L + 1)) (dec L)) {p : ℝ} (h0 : 0 ≤ p)
    (hp : p < 1 / 36) :
    Tendsto (fun L => failureProbability (torus (L + 1) (L + 1)) (dec L) p) atTop (𝓝 0) := by
  have h1 : p ≤ 1 := hp.le.trans (by norm_num)
  set x := 6 * √p with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have h : √p < 1 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hp.trans_eq (by norm_num)
    rw [hx]
    linarith
  have hlim : Tendsto (fun L : ℕ => 4 / (3 * (1 - x)) * (((L + 1 : ℕ) : ℝ) ^ 2 * x ^ (L + 1)))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hx0 hx1).comp
      (tendsto_add_atTop_nat 1)
    simpa using h.const_mul (4 / (3 * (1 - x)))
  refine squeeze_zero (fun L => failureProbability_nonneg _ _ h0 h1) (fun L => ?_) hlim
  refine (failureProbability_torus_le (hdec L) h0 hp).trans (le_of_eq ?_)
  rw [min_self, ← hx, sq, mul_assoc]

/-! ### Errors with probability one half -/

/-- **At `p = 1/2`** every decoder fails with the probability `1 - 1/|H₁|`: all chains are equally
probable, and the syndrome says nothing about the class of the error. -/
theorem failureProbability_half {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq E] (C : Complex2 V E F) {dec : (V → ZMod 2) → E → ZMod 2}
    (hdec : IsDecoder C dec) :
    failureProbability C dec (1 / 2) = 1 - (Nat.card C.Homology : ℝ)⁻¹ := by
  classical
  have hweight : ∀ e : E → ZMod 2, chainWeight (1 / 2) e = (1 / 2) ^ Fintype.card E := fun e => by
    have h : hammingNorm e ≤ Fintype.card E := card_le_univ _
    rw [chainWeight, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      Nat.add_sub_cancel' h]
  set R := LinearMap.range C.d1.mulVecLin with hR
  -- an error is the same as its syndrome together with the closed chain left after correction
  have hsyn : ∀ s ∈ R, C.d1 *ᵥ dec s = s := by
    rintro s ⟨e, rfl⟩
    exact hdec e
  let Φ : (E → ZMod 2) ≃ C.cycles × R :=
    { toFun := fun e => (⟨e + dec (C.d1 *ᵥ e), d1_mulVec_add_decoder C hdec e⟩, ⟨_, e, rfl⟩)
      invFun := fun x => x.1.1 + dec x.2.1
      left_inv := fun e => by
        change e + dec (C.d1 *ᵥ e) + dec (C.d1 *ᵥ e) = e
        rw [add_assoc, add_self_binary, add_zero]
      right_inv := by
        rintro ⟨⟨z, hz⟩, ⟨s, hs⟩⟩
        have h : C.d1 *ᵥ (z + dec s) = s := by
          have hz' : C.d1 *ᵥ z = 0 := hz
          rw [mulVec_add, hz', zero_add, hsyn s hs]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
        change z + dec s + dec (C.d1 *ᵥ (z + dec s)) = z
        rw [h, add_assoc, add_self_binary, add_zero] }
  have hcount : ∀ Q : (E → ZMod 2) → Prop, [DecidablePred Q] →
      #(univ.filter fun e => Q (e + dec (C.d1 *ᵥ e)))
        = #(univ.filter fun z : C.cycles => Q z) * Fintype.card R := by
    intro Q _
    have h : #(univ.filter fun e => Q (e + dec (C.d1 *ᵥ e)))
        = #((univ.filter fun z : C.cycles => Q z) ×ˢ (univ : Finset R)) := by
      refine card_equiv Φ fun e => ?_
      rw [mem_filter, mem_product, mem_filter]
      simp only [mem_univ, true_and, and_true]
      exact Iff.rfl
    rw [h, card_product, card_univ]
  have hB : #(univ.filter fun z : C.cycles => (z : E → ZMod 2) ∈ C.boundaries)
      = Nat.card C.boundaries := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      (Submodule.comapSubtypeEquivOfLe C.boundaries_le_cycles).toEquiv
  have hZ := C.natCard_homology_mul_boundaries
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset C.cycles))
    fun z : C.cycles => (z : E → ZMod 2) ∈ C.boundaries
  rw [hB, card_univ, ← Nat.card_eq_fintype_card, ← hZ] at hsplit
  have htotal : Nat.card C.Homology * Nat.card C.boundaries * Fintype.card R
      = 2 ^ Fintype.card E := by
    have h := hcount fun _ => True
    rw [filter_true, filter_true, card_univ, card_univ, Fintype.card_fun, ZMod.card,
      ← Nat.card_eq_fintype_card (α := C.cycles), ← hZ] at h
    exact h.symm
  have hfail := hcount fun z => z ∉ C.boundaries
  rw [failureProbability, sum_congr rfl fun e _ => hweight e, sum_const, hfail, nsmul_eq_mul]
  have hH : (Nat.card C.Homology : ℝ) ≠ 0 := by
    have : Finite C.Homology := Quotient.finite _
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have htot : (Nat.card C.Homology : ℝ) * Nat.card C.boundaries * Fintype.card R
      = 2 ^ Fintype.card E := by exact_mod_cast htotal
  have hsplit' : (Nat.card C.boundaries : ℝ)
      + #(univ.filter fun z : C.cycles => (z : E → ZMod 2) ∉ C.boundaries)
      = Nat.card C.Homology * Nat.card C.boundaries := by exact_mod_cast hsplit
  rw [Nat.cast_mul, eq_sub_of_add_eq' hsplit', _root_.one_div_pow, ← htot]
  have h3 : (Nat.card C.boundaries : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h4 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- On every torus, at `p = 1/2` every decoder fails with the probability `3/4`. -/
theorem failureProbability_torus_half {dec : (TorusVertex L₁ L₂ → ZMod 2) →
    TorusEdge L₁ L₂ → ZMod 2} (hdec : IsDecoder (torus L₁ L₂) dec) :
    failureProbability (torus L₁ L₂) dec (1 / 2) = 3 / 4 := by
  rw [failureProbability_half _ hdec, torus_natCard_homology]
  norm_num

end PhysicsMath.CondensedMatter.ToricCode
