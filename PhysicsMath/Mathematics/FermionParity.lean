module

public import PhysicsMath.Mathematics.FermionModes

/-!
# The parity of the vacuum of an operator with ladder operators

Let `V` and `a_q` be as in `FermionModes`: `V` positive definite of size `2ⁿ` with
`det V = c^(2ⁿ)`, the `a_q` fermion operators with `V a_q = e^(ε_q) a_q V` and `ε_q > 0`. Let `P`
be a Hermitian involution, the parity, that commutes with `V` and anticommutes with every `a_q`.
Then the vacuum has a definite parity `σ = ±1`, and

`tr (P V) = σ c ∏ (e^(ε_q/2) - e^(-ε_q/2))`,

so that the sign of this trace is the parity of the vacuum. If the vacuum is even, every odd
eigenvector of `V` lies at least one level below it. Pure mathematics; no physical assumption is
used.

## Main results
- `vacuum_parity_of_ladder`: the parity of the vacuum and the trace
- `le_of_odd_eigenvector_of_ladder`: the bound for the odd eigenvectors

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Real Complex
open scoped ComplexOrder

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
  {V P : Matrix m m ℂ} {a : ι → Matrix m m ℂ} {ε : ι → ℝ} {ψ : m → ℂ} {c : ℝ}

/-- An eigenvector that every `a_q` annihilates is a multiple of the vacuum, given that the
occupation states span. -/
private theorem eq_smul_of_annihilated (hψ : ∀ q, a q *ᵥ ψ = 0)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hψ0 : ψ ≠ 0) (hcard : Fintype.card m = 2 ^ Fintype.card ι)
    {φ : m → ℂ} (hφ : ∀ q, a q *ᵥ φ = 0) : ∃ z : ℂ, φ = z • ψ := by
  have : Nonempty m := Fintype.card_pos_iff.mp (hcard ▸ by positivity)
  have hli := linearIndependent_ladderState haa haa' hψ hψ0
  have hspan := hli.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_finset, Module.finrank_fintype_fun_eq_card, hcard])
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hspan ▸ Submodule.mem_top (x := φ))
  have hzero : ∀ S : Finset ι, S ≠ ∅ → f S = 0 := by
    intro S hS
    obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty hS
    have h : ((a q)ᴴ * a q) *ᵥ φ = 0 := by rw [← mulVec_mulVec, hφ, mulVec_zero]
    rw [← hf, mulVec_sum] at h
    have h' : ∑ T : Finset ι, (if q ∈ T then f T else 0) • ladderState a ψ T.toList = 0 := by
      rw [← h]
      refine sum_congr rfl fun T _ => ?_
      rw [mulVec_smul, number_ladderState haa haa' hψ q T.nodup_toList]
      simp only [mem_toList]
      split_ifs <;> simp
    have h0 := Fintype.linearIndependent_iff.mp hli _ h' S
    rwa [ite_eq_left hq] at h0
  refine ⟨f ∅, ?_⟩
  rw [← hf, sum_eq_single ∅ (fun S _ hS => by rw [hzero S hS, zero_smul])
    fun h => absurd (mem_univ _) h, toList_empty, ladderState]

/-- The vacuum of `exists_vacuum_of_ladder`, and every eigenvector that is not a multiple of it
lies at least one level below. -/
private theorem exists_vacuum_and_gap (hV : V.PosDef) (hε : ∀ q, 0 < ε q)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V))
    (hcard : Fintype.card m = 2 ^ Fintype.card ι) (hc : 0 < c)
    (hdet : V.det = (c : ℂ) ^ Fintype.card m) :
    ∃ ψ : m → ℂ, ψ ≠ 0 ∧ (∀ q, a q *ᵥ ψ = 0)
      ∧ V *ᵥ ψ = ((c * rexp ((∑ q, ε q) / 2) : ℝ) : ℂ) • ψ
      ∧ ∀ (r : ℝ) (φ : m → ℂ), φ ≠ 0 → V *ᵥ φ = (r : ℂ) • φ → (∀ z : ℂ, φ ≠ z • ψ) →
          ∃ q, r ≤ c * rexp ((∑ q, ε q) / 2) * rexp (-ε q) := by
  obtain ⟨⟨ψ, hψ0, hann, hVψ⟩, hmax⟩ := exists_vacuum_of_ladder hV hε haa haa' hVa hcard hc hdet
  refine ⟨ψ, hψ0, hann, hVψ, fun r φ _ hVφ hne => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, a q *ᵥ φ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨z, hz⟩ := eq_smul_of_annihilated hann haa haa' hψ0 hcard h
    exact hne z hz
  have h : V *ᵥ (a q *ᵥ φ) = ((r * rexp (ε q) : ℝ) : ℂ) • (a q *ᵥ φ) := by
    rw [mulVec_mulVec, hVa, smul_mulVec, ← mulVec_mulVec, hVφ, mulVec_smul, smul_smul,
      ← Complex.ofReal_mul, mul_comm r]
  refine ⟨q, ?_⟩
  rw [Real.exp_neg, le_mul_inv_iff₀ (exp_pos _)]
  exact hmax _ _ hq h

/-- **The parity of the vacuum.** The vacuum is an eigenvector of `P` with `σ = ±1`, and the trace
of `P V` is `σ` times a positive number. -/
theorem vacuum_parity_of_ladder (hV : V.PosDef) (hε : ∀ q, 0 < ε q)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V))
    (hcard : Fintype.card m = 2 ^ Fintype.card ι) (hc : 0 < c)
    (hdet : V.det = (c : ℂ) ^ Fintype.card m)
    (hP : P.IsHermitian) (hP2 : P * P = 1) (hPV : P * V = V * P)
    (hPa : ∀ q, a q * P = -(P * a q)) :
    ∃ (ψ : m → ℂ) (σ : ℝ), ψ ≠ 0 ∧ (σ = 1 ∨ σ = -1) ∧ P *ᵥ ψ = (σ : ℂ) • ψ
      ∧ V *ᵥ ψ = ((c * rexp ((∑ q, ε q) / 2) : ℝ) : ℂ) • ψ
      ∧ (P * V).trace
        = ((σ * (c * ∏ q, (rexp (ε q / 2) - rexp (-(ε q / 2)))) : ℝ) : ℂ) := by
  obtain ⟨ψ, hψ0, hann, hVψ, hgap⟩ := exists_vacuum_and_gap hV hε haa haa' hVa hcard hc hdet
  set μ := c * rexp ((∑ q, ε q) / 2) with hμ
  have hμpos : 0 < μ := mul_pos hc (exp_pos _)
  -- the vacuum is the only eigenvector with the largest eigenvalue, so `P` preserves it
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P *ᵥ ψ = z • ψ := by
    by_contra h
    simp only [not_exists] at h
    have hVPψ : V *ᵥ (P *ᵥ ψ) = (μ : ℂ) • (P *ᵥ ψ) := by
      rw [mulVec_mulVec, ← hPV, ← mulVec_mulVec, hVψ, mulVec_smul]
    have hPψ0 : P *ᵥ ψ ≠ 0 := fun h0 => hψ0 <| by
      rw [← one_mulVec ψ, ← hP2, ← mulVec_mulVec, h0, mulVec_zero]
    obtain ⟨q, hq⟩ := hgap μ _ hPψ0 hVPψ h
    exact (mul_lt_of_lt_one_right hμpos (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hε q)))).not_ge hq
  have hz2 : z * z = 1 := by
    have h : P *ᵥ (P *ᵥ ψ) = ψ := by rw [mulVec_mulVec, hP2, one_mulVec]
    rw [hz, mulVec_smul, hz, smul_smul] at h
    exact smul_left_injective ℂ hψ0 (h.trans (one_smul ℂ ψ).symm)
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ z = σ := by
    rcases mul_self_eq_one_iff.mp hz2 with h | h
    · exact ⟨1, .inl rfl, by rw [h, ofReal_one]⟩
    · exact ⟨-1, .inr rfl, by rw [h, ofReal_neg, ofReal_one]⟩
  refine ⟨ψ, σ, hψ0, hσ, hz, hVψ, ?_⟩
  -- the parity of the occupation states
  have hPa' : ∀ q, P * (a q)ᴴ = -((a q)ᴴ * P) := fun q => by
    have h := congrArg conjTranspose (hPa q)
    rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, hP.eq] at h
  have hPl : ∀ l : List ι, P *ᵥ ladderState a ψ l
      = ((σ * (-1) ^ l.length : ℝ) : ℂ) • ladderState a ψ l := by
    intro l
    induction l with
    | nil => simpa [ladderState] using hz
    | cons q l ih =>
      rw [ladderState, mulVec_mulVec, hPa', neg_mulVec, ← mulVec_mulVec, ih, mulVec_smul,
        ← neg_smul, List.length_cons, pow_succ, mul_neg_one, mul_neg, ofReal_neg]
  -- in the basis of the occupation states `P V` is diagonal
  obtain ⟨e⟩ : Nonempty (m ≃ Finset ι) :=
    ⟨Fintype.equivOfCardEq (by rw [hcard, Fintype.card_finset])⟩
  set d : m → ℂ := fun j => ((σ * μ * ∏ q ∈ e j, -rexp (-ε q) : ℝ) : ℂ) with hd
  set E : Matrix m m ℂ := Matrix.of fun k j => ladderState a ψ (e j).toList k with hE
  have hcol : E.col = (fun S : Finset ι => ladderState a ψ S.toList) ∘ e := by
    funext j k
    simp [hE]
  have hEunit : IsUnit E := by
    rw [← linearIndependent_col_iff_isUnit, hcol]
    exact (linearIndependent_ladderState haa haa' hann hψ0).comp _ e.injective
  have hEdet := E.isUnit_iff_isUnit_det.mp hEunit
  have heig : ∀ S : Finset ι, (P * V) *ᵥ ladderState a ψ S.toList
      = ((σ * μ * ∏ q ∈ S, -rexp (-ε q) : ℝ) : ℂ) • ladderState a ψ S.toList := by
    intro S
    rw [← mulVec_mulVec, mulVec_ladderState hV.isHermitian hVa hVψ, mulVec_smul, hPl, smul_smul,
      ← ofReal_mul, sum_map_toList, length_toList, prod_neg, ← Real.exp_sum, sum_neg_distrib]
    congr 2
    ring
  have hPVE : (P * V) * E = E * diagonal d := by
    ext k j
    have h := congrFun (heig (e j)) k
    rw [Pi.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [mulVec, dotProduct] at h
    simp only [hE, of_apply, hd]
    rw [h, mul_comm]
  have htr : (P * V).trace = ∑ j, d j := by
    have h : P * V = E * diagonal d * E⁻¹ := by
      rw [← hPVE, Matrix.mul_assoc, mul_nonsing_inv E hEdet, Matrix.mul_one]
    rw [h, trace_mul_cycle, nonsing_inv_mul E hEdet, Matrix.one_mul, trace_diagonal]
  have hsum : ∑ S : Finset ι, ∏ q ∈ S, -rexp (-ε q) = ∏ q, (1 - rexp (-ε q)) := by
    simp only [sub_eq_neg_add]
    rw [prod_add]
    simp
  have hfac : rexp ((∑ q, ε q) / 2) * ∏ q, (1 - rexp (-ε q))
      = ∏ q, (rexp (ε q / 2) - rexp (-(ε q / 2))) := by
    rw [sum_div, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [htr]
  simp only [hd]
  rw [← ofReal_sum, e.sum_comp fun S => σ * μ * ∏ q ∈ S, -rexp (-ε q), ← mul_sum, hsum, hμ,
    ← hfac]
  congr 1
  ring

/-- **The odd eigenvectors lie below an even vacuum**: if `P` fixes the vacuum, an eigenvector with
`P φ = -φ` has an eigenvalue of at most `c e^(∑ ε / 2 - δ)`, where `δ ≤ ε_q` for all `q`. -/
theorem le_of_odd_eigenvector_of_ladder (hV : V.PosDef) (hε : ∀ q, 0 < ε q)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V))
    (hcard : Fintype.card m = 2 ^ Fintype.card ι) (hc : 0 < c)
    (hdet : V.det = (c : ℂ) ^ Fintype.card m)
    (hP : P.IsHermitian) (hP2 : P * P = 1) (hPV : P * V = V * P)
    (hPa : ∀ q, a q * P = -(P * a q)) (htr : 0 < (P * V).trace.re)
    {δ : ℝ} (hδ : ∀ q, δ ≤ ε q) {r : ℝ} {φ : m → ℂ} (hφ : φ ≠ 0) (hPφ : P *ᵥ φ = -φ)
    (hVφ : V *ᵥ φ = (r : ℂ) • φ) :
    r ≤ c * rexp ((∑ q, ε q) / 2 - δ) := by
  obtain ⟨ψ, σ, hψ0, hσ, hPψ, hVψ, htrace⟩ :=
    vacuum_parity_of_ladder hV hε haa haa' hVa hcard hc hdet hP hP2 hPV hPa
  -- the sign of the trace is the parity of the vacuum
  have hσ1 : σ = 1 := by
    refine hσ.resolve_right fun h => ?_
    have hpos : 0 ≤ c * ∏ q, (rexp (ε q / 2) - rexp (-(ε q / 2))) :=
      mul_nonneg hc.le (prod_nonneg fun q _ => sub_nonneg.mpr
        (exp_le_exp.mpr (by linarith [hε q])))
    rw [htrace, ofReal_re, h, neg_one_mul] at htr
    linarith
  rw [hσ1, ofReal_one, one_smul] at hPψ
  obtain ⟨ψ', _, _, hVψ', hgap⟩ := exists_vacuum_and_gap hV hε haa haa' hVa hcard hc hdet
  -- every eigenvector with the largest eigenvalue is a multiple of the same vector
  have hψψ' : ∃ z : ℂ, ψ = z • ψ' := by
    by_contra h
    simp only [not_exists] at h
    obtain ⟨q, hq⟩ := hgap _ ψ hψ0 hVψ h
    exact (mul_lt_of_lt_one_right (mul_pos hc (exp_pos _))
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hε q)))).not_ge hq
  obtain ⟨w, hw⟩ := hψψ'
  have hw0 : w ≠ 0 := fun h => hψ0 (by rw [hw, h, zero_smul])
  obtain ⟨q, hq⟩ := hgap r φ hφ hVφ fun z h => hφ <| by
    have hPφ' : P *ᵥ φ = φ := by
      have h' : φ = (z * w⁻¹) • ψ := by
        rw [hw, smul_smul, inv_mul_cancel_right₀ hw0, h]
      rw [h', mulVec_smul, hPψ]
    have h2 : (2 : ℂ) • φ = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hPφ']
      rw [hPφ, neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine hq.trans ?_
  rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  gcongr
  exact hδ q

end PhysicsMath.Mathematics
