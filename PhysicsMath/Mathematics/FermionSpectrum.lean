module

public import PhysicsMath.Mathematics.FermionModes

/-!
# The full spectrum of an operator with ladder operators

Let `a_q`, `q = 1 … n`, be matrices of size `2ⁿ` that satisfy the canonical anticommutation
relations, `H` a Hermitian matrix with `[H, a_q] = -ε_q a_q` and `tr H = 0`, and `P` a Hermitian
involution that anticommutes with every `a_q`. Then there is a basis of states `a†_S ψ`, one for
each set `S` of modes, with `H a†_S ψ = (∑_(q ∈ S) ε_q - ∑_q ε_q / 2) a†_S ψ` and
`P a†_S ψ = σ (-1)^|S| a†_S ψ`. The energies `ε_q` may have any sign or vanish. The sign `σ`, the
parity of the vacuum `ψ`, is the trace of `P ∏ a_q a†_q`. Pure mathematics; no physical assumption
is used.

## Main definitions
- `vacuumProjector a`: `∏ a_q a†_q`

## Main results
- `exists_spectral_basis_of_ladder`

## References
- E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, Ann. Phys.
  **16**, 407 (1961)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

variable {m ι : Type*} [Fintype m] [DecidableEq m]

/-- The product `∏ a_q a†_q`, which projects on the state without particles. -/
noncomputable def vacuumProjector [Fintype ι] (a : ι → Matrix m m ℂ) : Matrix m m ℂ :=
  (univ.toList.map fun q => a q * (a q)ᴴ).prod

/-- Anticommuting annihilators have a common null vector. -/
private theorem exists_common_null [Nonempty m] {a : ι → Matrix m m ℂ}
    (haa : ∀ q r, a q * a r + a r * a q = 0) (s : Finset ι) :
    ∃ ψ : m → ℂ, ψ ≠ 0 ∧ ∀ q ∈ s, a q *ᵥ ψ = 0 := by
  classical
  have hsq : ∀ q, a q * a q = 0 := fun q => by
    have h := haa q q
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty m›
    exact ⟨Pi.single i 1, Pi.single_ne_zero_iff.mpr one_ne_zero, fun q hq => by simp at hq⟩
  | insert q s _ ih =>
    obtain ⟨ψ, hψ0, hψ⟩ := ih
    by_cases h : a q *ᵥ ψ = 0
    · exact ⟨ψ, hψ0, fun r hr => (mem_insert.mp hr).elim (fun e => e ▸ h) (hψ r)⟩
    · refine ⟨a q *ᵥ ψ, h, fun r hr => (mem_insert.mp hr).elim (fun e => ?_) fun hr => ?_⟩
      · rw [e, mulVec_mulVec, hsq, zero_mulVec]
      · rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left (haa r q), neg_mulVec, ← mulVec_mulVec,
          hψ r hr, mulVec_zero, neg_zero]

variable [DecidableEq ι] [Fintype ι]

section Basis

variable {a : ι → Matrix m m ℂ} {ψ : m → ℂ} (b : Module.Basis (Finset ι) ℂ (m → ℂ))

omit [Fintype ι] in
/-- The number operator of the mode `q` on a basis of states `a†_S ψ`. -/
private theorem number_mulVec_basis (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hψ : ∀ q, a q *ᵥ ψ = 0) (hb : ∀ S, b S = ladderState a ψ S.toList) (q : ι) (S : Finset ι) :
    ((a q)ᴴ * a q) *ᵥ b S = if q ∈ S then b S else 0 := by
  simp only [hb, number_ladderState haa haa' hψ q S.nodup_toList, mem_toList]

/-- The only states without particles are the multiples of `ψ`. -/
private theorem exists_smul_of_annihilated (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hψ : ∀ q, a q *ᵥ ψ = 0) (hb : ∀ S, b S = ladderState a ψ S.toList) {φ : m → ℂ}
    (hφ : ∀ q, a q *ᵥ φ = 0) : ∃ c : ℂ, φ = c • ψ := by
  have hzero : ∀ S, S ≠ ∅ → b.repr φ S = 0 := by
    intro S hS
    obtain ⟨q, hq⟩ := ne_empty_iff_nonempty.mp hS
    have h0 : ((a q)ᴴ * a q) *ᵥ φ = 0 := by rw [← mulVec_mulVec, hφ, mulVec_zero]
    have h1 : ((a q)ᴴ * a q) *ᵥ φ = ∑ T, (if q ∈ T then b.repr φ T else 0) • b T := by
      conv_lhs => rw [← b.sum_repr φ]
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine sum_congr rfl fun T _ => ?_
      rw [map_smul, Matrix.mulVecLin_apply, number_mulVec_basis b haa haa' hψ hb]
      split_ifs <;> simp
    have h2 := congrArg (fun x => b.repr x S) (h1.symm.trans h0)
    simpa only [b.repr_sum_self, ite_eq_left hq, map_zero, FunLike.coe_zero, Pi.zero_apply]
      using h2
  refine ⟨b.repr φ ∅, ?_⟩
  conv_lhs => rw [← b.sum_repr φ]
  rw [sum_eq_single ∅ (fun S _ hS => by rw [hzero S hS, zero_smul])
    (fun h => (h (mem_univ _)).elim), hb]
  simp [ladderState]

/-- The trace of the projector on the vacuum times `P` is the eigenvalue of `P` on the vacuum. -/
private theorem trace_mul_vacuumProjector (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hψ : ∀ q, a q *ᵥ ψ = 0) (hb : ∀ S, b S = ladderState a ψ S.toList) {P : Matrix m m ℂ}
    {σ : ℂ} (hP : P *ᵥ b ∅ = σ • b ∅) : (P * vacuumProjector a).trace = σ := by
  have hfac : ∀ q S, (a q * (a q)ᴴ) *ᵥ b S = if q ∈ S then 0 else b S := by
    intro q S
    have h := haa' q q
    rw [ite_eq_left rfl, ← eq_sub_iff_add_eq] at h
    rw [h, sub_mulVec, one_mulVec, number_mulVec_basis b haa haa' hψ hb]
    split_ifs <;> simp
  have hprod : ∀ (l : List ι) S, (l.map fun q => a q * (a q)ᴴ).prod *ᵥ b S
      = if ∀ q ∈ l, q ∉ S then b S else 0 := by
    intro l S
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
      simp only [List.forall_mem_cons]
      by_cases h2 : ∀ q ∈ l, q ∉ S
      · rw [ite_eq_left h2, hfac]
        by_cases h1 : q ∈ S
        · rw [ite_eq_left h1, ite_eq_right fun h => h.1 h1]
        · rw [ite_eq_right h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, mulVec_zero, ite_eq_right fun h => h2 h.2]
  have h1 : LinearMap.toMatrix b b (P * vacuumProjector a).mulVecLin
      = diagonal fun S => if S = ∅ then σ else 0 := by
    ext S T
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, vacuumProjector,
      hprod]
    have hiff : (∀ q ∈ (univ : Finset ι).toList, q ∉ T) ↔ T = ∅ := by
      simp [eq_empty_iff_forall_notMem]
    by_cases hT : T = ∅
    · subst hT
      rw [ite_eq_left (hiff.mpr rfl), hP, map_smul, b.repr_self, smul_apply, smul_eq_mul]
      by_cases h : S = ∅
      · subst h
        rw [Finsupp.single_eq_same, mul_one, diagonal_apply_eq, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne h, mul_zero, diagonal_apply_ne _ h]
    · rw [ite_eq_right (mt hiff.mp hT), mulVec_zero, map_zero, zero_apply]
      by_cases h : S = T
      · subst h
        rw [diagonal_apply_eq, ite_eq_right hT]
      · rw [diagonal_apply_ne _ h]
  rw [← Matrix.trace_mulVecLin_eq, LinearMap.trace_eq_matrix_trace ℂ b, h1,
    trace_diagonal, sum_ite_eq' univ ∅ fun _ => σ, ite_eq_left (mem_univ _)]

omit [DecidableEq m] in
/-- A traceless operator with the eigenvalues `μ + ∑_(q ∈ S) ε_q` has `μ = -∑ ε_q / 2`. -/
private theorem eq_neg_half_sum_of_trace_eq_zero {H : Matrix m m ℂ} {μ : ℂ} {ε : ι → ℝ}
    (hH : ∀ S, H *ᵥ b S = (μ + ((∑ q ∈ S, ε q : ℝ) : ℂ)) • b S) (htr : H.trace = 0) :
    μ = -((∑ q, ε q : ℝ) : ℂ) / 2 := by
  have h1 : LinearMap.toMatrix b b H.mulVecLin
      = diagonal fun S => μ + ((∑ q ∈ S, ε q : ℝ) : ℂ) := by
    ext S T
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hH, map_smul, b.repr_self,
      smul_apply, smul_eq_mul]
    by_cases h : S = T
    · subst h
      rw [Finsupp.single_eq_same, mul_one, diagonal_apply_eq]
    · rw [Finsupp.single_eq_of_ne h, mul_zero, diagonal_apply_ne _ h]
  have h2 : H.trace = ∑ S : Finset ι, (μ + ((∑ q ∈ S, ε q : ℝ) : ℂ)) := by
    rw [← trace_diagonal, ← h1, ← LinearMap.trace_eq_matrix_trace ℂ b,
      ← Matrix.trace_mulVecLin_eq]
  rw [htr, sum_add_distrib, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
    ← Complex.ofReal_sum] at h2
  have h3 := congrArg (fun x : ℝ => (x : ℂ)) (two_mul_sum_powerset_sum ε)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at h3
  have h4 : ((2 : ℂ) ^ Fintype.card ι) * (2 * μ + ((∑ q, ε q : ℝ) : ℂ)) = 0 := by
    push_cast at h2 h3 ⊢
    linear_combination -2 * h2 - h3
  have h5 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ two_ne_zero)
  linear_combination h5 / 2

end Basis

/-- **The spectrum of an operator with ladder operators of any energies.** -/
theorem exists_spectral_basis_of_ladder {a : ι → Matrix m m ℂ} {H P : Matrix m m ℂ} {ε : ι → ℝ}
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hH : H.IsHermitian) (hHa : ∀ q, H * a q - a q * H = -((ε q : ℂ) • a q))
    (htr : H.trace = 0) (hcard : Fintype.card m = 2 ^ Fintype.card ι)
    (hP : P.IsHermitian) (hP2 : P * P = 1) (hPa : ∀ q, a q * P = -(P * a q)) :
    ∃ (b : Module.Basis (Finset ι) ℂ (m → ℂ)) (σ : ℝ), (σ = 1 ∨ σ = -1)
      ∧ (∀ S, H *ᵥ b S = ((∑ q ∈ S, ε q - (∑ q, ε q) / 2 : ℝ) : ℂ) • b S)
      ∧ (∀ S, P *ᵥ b S = ((σ * (-1) ^ S.card : ℝ) : ℂ) • b S)
      ∧ (P * vacuumProjector a).trace = σ
      ∧ ∀ φ : m → ℂ, (∀ q, a q *ᵥ φ = 0) → P *ᵥ φ = (σ : ℂ) • φ := by
  have : Nonempty m := Fintype.card_pos_iff.mp (hcard ▸ by positivity)
  obtain ⟨ψ, hψ0, hψ'⟩ := exists_common_null haa univ
  have hψ : ∀ q, a q *ᵥ ψ = 0 := fun q => hψ' q (mem_univ q)
  have hli : LinearIndependent ℂ fun S : Finset ι => ladderState a ψ S.toList :=
    linearIndependent_ladderState haa haa' hψ hψ0
  have hfr : Fintype.card (Finset ι) = Module.finrank ℂ (m → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, hcard, Fintype.card_finset]
  set b := basisOfLinearIndependentOfCardEqFinrank hli hfr with hb
  have hbw : ∀ S, b S = ladderState a ψ S.toList := fun S => by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]
  have huniq : ∀ φ : m → ℂ, (∀ q, a q *ᵥ φ = 0) → ∃ c : ℂ, φ = c • ψ := fun φ hφ =>
    exists_smul_of_annihilated b haa haa' hψ hbw hφ
  -- the energies
  have hHa' : ∀ q, H * (a q)ᴴ = (a q)ᴴ * H + (ε q : ℂ) • (a q)ᴴ := fun q => by
    have h := congrArg conjTranspose (hHa q)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_neg,
      conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal] at h
    linear_combination (norm := module) -h
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, H *ᵥ ψ = μ • ψ := by
    refine huniq _ fun q => ?_
    have h : a q * H = H * a q + (ε q : ℂ) • a q := by
      linear_combination (norm := module) -(hHa q)
    rw [mulVec_mulVec, h, add_mulVec, smul_mulVec, ← mulVec_mulVec, hψ, mulVec_zero, smul_zero,
      add_zero]
  have hHl : ∀ l : List ι, H *ᵥ ladderState a ψ l
      = (μ + ((l.map ε).sum : ℝ)) • ladderState a ψ l := by
    intro l
    induction l with
    | nil => simpa [ladderState] using hμ
    | cons q l ih =>
      rw [ladderState, mulVec_mulVec, hHa', add_mulVec, smul_mulVec, ← mulVec_mulVec, ih,
        mulVec_smul, ← add_smul, List.map_cons, List.sum_cons]
      push_cast
      ring_nf
  have hHw : ∀ S, H *ᵥ b S = (μ + ((∑ q ∈ S, ε q : ℝ) : ℂ)) • b S := fun S => by
    rw [hbw, hHl, Finset.sum_map_toList]
  -- the trace fixes the energy of the vacuum
  have hμval := eq_neg_half_sum_of_trace_eq_zero b hHw htr
  -- the parity
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P *ᵥ ψ = z • ψ := by
    refine huniq _ fun q => ?_
    rw [mulVec_mulVec, hPa, neg_mulVec, ← mulVec_mulVec, hψ, mulVec_zero, neg_zero]
  have hz2 : z * z = 1 := by
    have h : P *ᵥ (P *ᵥ ψ) = ψ := by rw [mulVec_mulVec, hP2, one_mulVec]
    rw [hz, mulVec_smul, hz, smul_smul] at h
    exact smul_left_injective ℂ hψ0 (h.trans (one_smul ℂ ψ).symm)
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ z = σ := by
    rcases mul_self_eq_one_iff.mp hz2 with h | h
    · exact ⟨1, .inl rfl, by rw [h, Complex.ofReal_one]⟩
    · exact ⟨-1, .inr rfl, by rw [h, Complex.ofReal_neg, Complex.ofReal_one]⟩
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
        ← neg_smul, List.length_cons, pow_succ, mul_neg_one, mul_neg, Complex.ofReal_neg]
  have hPw : ∀ S, P *ᵥ b S = ((σ * (-1) ^ S.card : ℝ) : ℂ) • b S := fun S => by
    rw [hbw, hPl, length_toList]
  have hPvac : ∀ φ : m → ℂ, (∀ q, a q *ᵥ φ = 0) → P *ᵥ φ = (σ : ℂ) • φ := fun φ hφ => by
    obtain ⟨c, rfl⟩ := huniq φ hφ
    rw [mulVec_smul, hz, smul_comm]
  refine ⟨b, σ, hσ, fun S => ?_, hPw, ?_, hPvac⟩
  · rw [hHw, hμval]
    congr 1
    push_cast
    ring
  · exact trace_mul_vacuumProjector b haa haa' hψ hbw (by simpa using hPw ∅)

end PhysicsMath.Mathematics
