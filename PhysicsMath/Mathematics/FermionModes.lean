module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The spectrum of an operator with a full set of ladder operators

Let `V` be a positive definite matrix of size `2ⁿ` and `a_q`, `q = 1 … n`, matrices that satisfy
the canonical anticommutation relations and `V a_q = e^(ε_q) a_q V` with `ε_q > 0`. Then the
determinant of `V` determines its largest eigenvalue: if `det V = c^(2ⁿ)` with `c > 0`, it is
`c e^(∑ ε_q / 2)`, it has an eigenvector that all `a_q` annihilate, and all eigenvalues are
`c e^(∑ ε_q / 2 - ∑_{q ∈ S} ε_q)`. Pure mathematics; no physical assumption is used.

## Main results
- `exists_vacuum_of_ladder`: the vacuum, its eigenvalue, and the bound on all eigenvalues
- `exists_even_eigenvector_of_ladder`: with an operator `P` that commutes with `V` and
  anticommutes with the `a_q`, there is an eigenvector with `P φ = φ` whose eigenvalue is at most
  one level `ε_q` below the largest one

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Real
open scoped ComplexOrder

variable {m ι : Type*} [Fintype m]

/-- The state `a†_{q₁} ⋯ a†_{q_k} ψ` for the list `[q₁, …, q_k]`. -/
def ladderState (a : ι → Matrix m m ℂ) (ψ : m → ℂ) : List ι → (m → ℂ)
  | [] => ψ
  | q :: l => (a q)ᴴ *ᵥ ladderState a ψ l

/-- A real eigenvalue of a Hermitian matrix is one of its `eigenvalues`. -/
theorem exists_eigenvalues_eq [DecidableEq m] {V : Matrix m m ℂ} (hV : V.IsHermitian) {r : ℝ}
    {φ : m → ℂ} (hφ : φ ≠ 0) (h : V *ᵥ φ = (r : ℂ) • φ) : ∃ i, hV.eigenvalues i = r := by
  have hmem : r ∈ spectrum ℝ V := by
    rw [spectrum.mem_iff]
    intro hu
    have h0 : (algebraMap ℝ (Matrix m m ℂ) r - V) *ᵥ φ = 0 := by
      rw [sub_mulVec, h, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix m m ℂ),
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Complex.coe_algebraMap,
        sub_self]
    exact hφ (mulVec_injective_iff_isUnit.mpr hu (h0.trans (mulVec_zero _).symm))
  rwa [hV.spectrum_real_eq_range_eigenvalues] at hmem

section

variable [DecidableEq ι] {a : ι → Matrix m m ℂ} {ψ : m → ℂ}
  (haa : ∀ q r, a q * a r + a r * a q = 0)

variable [DecidableEq m]
  (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
  (hψ : ∀ q, a q *ᵥ ψ = 0)

include haa' hψ

/-- A mode that is not occupied is still empty. -/
theorem annihilate_ladderState {q : ι} : ∀ {l : List ι}, q ∉ l → a q *ᵥ ladderState a ψ l = 0
  | [], _ => hψ q
  | r :: l, h => by
    obtain ⟨hqr, hql⟩ : q ≠ r ∧ q ∉ l := by simpa only [List.mem_cons, not_or] using h
    have hc := haa' q r
    rw [ite_eq_right hqr, ← eq_neg_iff_add_eq_zero] at hc
    rw [ladderState, mulVec_mulVec, hc, neg_mulVec, ← mulVec_mulVec,
      annihilate_ladderState hql, mulVec_zero, neg_zero]

theorem annihilate_ladderState_cons {q : ι} {l : List ι} (h : q ∉ l) :
    a q *ᵥ ladderState a ψ (q :: l) = ladderState a ψ l := by
  have hc := haa' q q
  rw [ite_eq_left rfl, ← eq_sub_iff_add_eq] at hc
  rw [ladderState, mulVec_mulVec, hc, sub_mulVec, one_mulVec, ← mulVec_mulVec,
    annihilate_ladderState haa' hψ h, mulVec_zero, sub_zero]

theorem ladderState_ne_zero (h0 : ψ ≠ 0) : ∀ {l : List ι}, l.Nodup → ladderState a ψ l ≠ 0
  | [], _ => h0
  | q :: l, h => by
    obtain ⟨hql, hl⟩ := List.nodup_cons.mp h
    intro h'
    apply ladderState_ne_zero h0 hl
    rw [← annihilate_ladderState_cons haa' hψ hql, h', mulVec_zero]

include haa in
/-- The number operator `a†_q a_q` counts the occupation of the mode `q`. -/
theorem number_ladderState (q : ι) : ∀ {l : List ι}, l.Nodup →
    ((a q)ᴴ * a q) *ᵥ ladderState a ψ l = if q ∈ l then ladderState a ψ l else 0
  | [], _ => by rw [ladderState, ← mulVec_mulVec, hψ, mulVec_zero, ite_eq_right List.not_mem_nil]
  | r :: l, h => by
    obtain ⟨hrl, hl⟩ := List.nodup_cons.mp h
    by_cases hqr : q = r
    · subst hqr
      rw [ite_eq_left List.mem_cons_self, ← mulVec_mulVec,
        annihilate_ladderState_cons haa' hψ hrl, ladderState]
    · have h1 : a q * (a r)ᴴ = -((a r)ᴴ * a q) := by
        rw [eq_neg_iff_add_eq_zero, haa', ite_eq_right hqr]
      have h2 : (a q)ᴴ * (a r)ᴴ = -((a r)ᴴ * (a q)ᴴ) := by
        rw [eq_neg_iff_add_eq_zero, ← conjTranspose_mul, ← conjTranspose_mul,
          ← conjTranspose_add, haa, conjTranspose_zero]
      have hcomm : (a q)ᴴ * a q * (a r)ᴴ = (a r)ᴴ * ((a q)ᴴ * a q) := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_neg, ← Matrix.mul_assoc, h2, Matrix.neg_mul,
          neg_neg, Matrix.mul_assoc]
      rw [ladderState, mulVec_mulVec, hcomm, ← mulVec_mulVec, number_ladderState q hl]
      simp only [List.mem_cons, hqr, false_or]
      split_ifs <;> simp

include haa in
/-- The occupation states of different sets of modes are linearly independent. -/
theorem linearIndependent_ladderState (h0 : ψ ≠ 0) [Finite ι] :
    LinearIndependent ℂ fun S : Finset ι => ladderState a ψ S.toList := by
  have := Fintype.ofFinite ι
  set w := fun S : Finset ι => ladderState a ψ S.toList with hw
  have hn : ∀ q S, ((a q)ᴴ * a q) *ᵥ w S = if q ∈ S then w S else 0 := by
    intro q S
    rw [hw]
    simp only [number_ladderState haa haa' hψ q S.nodup_toList, mem_toList]
  have horth : ∀ S T : Finset ι, S ≠ T → star (w S) ⬝ᵥ w T = 0 := by
    intro S T hST
    obtain ⟨q, hq⟩ : ∃ q, ¬(q ∈ S ↔ q ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext h)
    have hsa : star (((a q)ᴴ * a q) *ᵥ w S) ⬝ᵥ w T = star (w S) ⬝ᵥ (((a q)ᴴ * a q) *ᵥ w T) := by
      rw [star_mulVec, ← dotProduct_mulVec, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hn, hn] at hsa
    by_cases hS : q ∈ S <;> by_cases hT : q ∈ T <;> simp_all
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h := congrArg (star (w T) ⬝ᵥ ·) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero] at h
  rw [sum_eq_single T (fun S _ hS => by rw [horth T S hS.symm, smul_zero])
    (fun h => (h (mem_univ T)).elim), smul_eq_zero] at h
  exact h.resolve_right fun hz =>
    ladderState_ne_zero haa' hψ h0 T.nodup_toList (dotProduct_star_self_eq_zero.mp hz)

end

section

variable [DecidableEq m] {V : Matrix m m ℂ} {a : ι → Matrix m m ℂ} {ε : ι → ℝ}

omit [DecidableEq m] in
/-- The adjoint ladder operator lowers the eigenvalue of `V` by the factor `e^(-ε_q)`. -/
theorem mul_conjTranspose_ladder (hV : V.IsHermitian)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V)) (q : ι) :
    V * (a q)ᴴ = (rexp (-ε q) : ℂ) • ((a q)ᴴ * V) := by
  have h := congrArg conjTranspose (hVa q)
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hV.eq, Complex.star_def,
    Complex.conj_ofReal] at h
  rw [h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_smul]

omit [DecidableEq m] in
/-- The occupation states are eigenvectors of `V`. -/
theorem mulVec_ladderState (hV : V.IsHermitian)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V)) {ψ : m → ℂ} {μ : ℝ}
    (hψ : V *ᵥ ψ = (μ : ℂ) • ψ) (l : List ι) :
    V *ᵥ ladderState a ψ l = ((μ * rexp (-(l.map ε).sum) : ℝ) : ℂ) • ladderState a ψ l := by
  induction l with
  | nil => simpa [ladderState] using hψ
  | cons q l ih =>
    rw [ladderState, mulVec_mulVec, mul_conjTranspose_ladder hV hVa, smul_mulVec,
      ← mulVec_mulVec, ih, mulVec_smul, smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [List.map_cons, List.sum_cons, neg_add, Real.exp_add]
    ring

end

/-- Summed over all sets of modes, every mode is counted in half of them. -/
theorem two_mul_sum_powerset_sum [Fintype ι] (ε : ι → ℝ) :
    2 * ∑ S : Finset ι, ∑ q ∈ S, ε q = 2 ^ Fintype.card ι * ∑ q, ε q := by
  classical
  have hcompl : ∑ S : Finset ι, ∑ q ∈ Sᶜ, ε q = ∑ S : Finset ι, ∑ q ∈ S, ε q :=
    Fintype.sum_bijective compl compl_bijective _ _ fun _ => rfl
  rw [two_mul]
  nth_rewrite 2 [← hcompl]
  rw [← sum_add_distrib]
  simp only [sum_add_sum_compl, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

variable [DecidableEq m] [Fintype ι] [DecidableEq ι] {V : Matrix m m ℂ} {a : ι → Matrix m m ℂ}
  {ε : ι → ℝ} {c : ℝ}

/-- **The spectrum of an operator with ladder operators**: the largest eigenvalue is
`c e^(∑ ε / 2)`, where `c ^ (size) = det V`, and it has an eigenvector that every `a_q`
annihilates. -/
theorem exists_vacuum_of_ladder (hV : V.PosDef) (hε : ∀ q, 0 < ε q)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V))
    (hcard : Fintype.card m = 2 ^ Fintype.card ι) (hc : 0 < c)
    (hdet : V.det = (c : ℂ) ^ Fintype.card m) :
    (∃ ψ : m → ℂ, ψ ≠ 0 ∧ (∀ q, a q *ᵥ ψ = 0)
        ∧ V *ᵥ ψ = ((c * rexp ((∑ q, ε q) / 2) : ℝ) : ℂ) • ψ)
      ∧ ∀ (r : ℝ) (φ : m → ℂ), φ ≠ 0 → V *ᵥ φ = (r : ℂ) • φ → r ≤ c * rexp ((∑ q, ε q) / 2) := by
  have : Nonempty m := Fintype.card_pos_iff.mp (hcard ▸ by positivity)
  have hH := hV.isHermitian
  obtain ⟨i, hi⟩ := Finite.exists_max hH.eigenvalues
  set μ := hH.eigenvalues i with hμ
  have hμpos : 0 < μ := hV.eigenvalues_pos i
  have hmax : ∀ (r : ℝ) (φ : m → ℂ), φ ≠ 0 → V *ᵥ φ = (r : ℂ) • φ → r ≤ μ := by
    intro r φ hφ h
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq hH hφ h
    exact hj ▸ hi j
  set ψ : m → ℂ := ⇑(hH.eigenvectorBasis i) with hψdef
  have hψ0 : ψ ≠ 0 := fun h => by
    refine hH.eigenvectorBasis.orthonormal.ne_zero i ?_
    exact (WithLp.ofLp_eq_zero 2).mp h
  have hVψ : V *ᵥ ψ = (μ : ℂ) • ψ := by
    rw [hψdef, hH.mulVec_eigenvectorBasis, ← hμ, Complex.coe_smul]
  have hann : ∀ q, a q *ᵥ ψ = 0 := by
    intro q
    by_contra hne
    have h : V *ᵥ (a q *ᵥ ψ) = ((μ * rexp (ε q) : ℝ) : ℂ) • (a q *ᵥ ψ) := by
      rw [mulVec_mulVec, hVa, smul_mulVec, ← mulVec_mulVec, hVψ, mulVec_smul, smul_smul,
        ← Complex.ofReal_mul, mul_comm μ]
    exact (lt_mul_of_one_lt_right hμpos (one_lt_exp_iff.mpr (hε q))).not_ge (hmax _ _ hne h)
  -- the occupation states form a basis, so the determinant is the product of the eigenvalues
  have hμval : μ = c * rexp ((∑ q, ε q) / 2) := by
    obtain ⟨e⟩ : Nonempty (m ≃ Finset ι) :=
      ⟨Fintype.equivOfCardEq (by rw [hcard, Fintype.card_finset])⟩
    set d : m → ℝ := fun j => μ * rexp (-∑ q ∈ e j, ε q) with hd
    set P : Matrix m m ℂ := Matrix.of fun k j => ladderState a ψ (e j).toList k with hP
    have hcol : P.col = (fun S : Finset ι => ladderState a ψ S.toList) ∘ e := by
      funext j k
      simp [hP]
    have hPunit : IsUnit P := by
      rw [← linearIndependent_col_iff_isUnit, hcol]
      exact (linearIndependent_ladderState haa haa' hann hψ0).comp _ e.injective
    have hPdet : P.det ≠ 0 := (P.isUnit_iff_isUnit_det.mp hPunit).ne_zero
    have hVP : V * P = P * diagonal fun j => (d j : ℂ) := by
      ext k j
      have h := congrFun (mulVec_ladderState hH hVa hVψ (e j).toList) k
      rw [Finset.sum_map_toList, Pi.smul_apply, smul_eq_mul] at h
      rw [mul_diagonal, Matrix.mul_apply]
      simp only [mulVec, dotProduct] at h
      simp only [hP, of_apply, hd]
      rw [h, mul_comm]
    have hdetprod : (c : ℂ) ^ Fintype.card m = ((∏ j, d j : ℝ) : ℂ) := by
      have h := congrArg Matrix.det hVP
      rw [det_mul, det_mul, det_diagonal, mul_comm P.det, hdet] at h
      rw [Complex.ofReal_prod]
      exact mul_right_cancel₀ hPdet h
    have hreal : c ^ Fintype.card m = ∏ j, d j := by exact_mod_cast hdetprod
    have hlog := congrArg log hreal
    have hdj : ∀ j, log (μ * rexp (-∑ q ∈ e j, ε q)) = log μ - ∑ q ∈ e j, ε q := fun j => by
      rw [log_mul hμpos.ne' (exp_ne_zero _), log_exp, ← sub_eq_add_neg]
    rw [log_pow, log_prod (fun j _ => (mul_pos hμpos (exp_pos _)).ne')] at hlog
    simp only [hdj, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hlog
    rw [e.sum_comp fun S => ∑ q ∈ S, ε q] at hlog
    have h2 := two_mul_sum_powerset_sum ε
    have hN : (Fintype.card m : ℝ) = 2 ^ Fintype.card ι := by exact_mod_cast hcard
    rw [hN] at hlog
    have hlogμ : log μ = log c + (∑ q, ε q) / 2 := by
      have h2pos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
      refine mul_left_cancel₀ h2pos.ne' ?_
      linear_combination -hlog + h2 / 2
    rw [← exp_log hμpos, hlogμ, exp_add, exp_log hc]
  rw [← hμval]
  exact ⟨⟨ψ, hψ0, hann, hVψ⟩, hmax⟩

/-- **An eigenvector in the even sector.** Let `P` be Hermitian, commute with `V` and anticommute
with the ladder operators. Then `V` has an eigenvector with `P φ = φ` whose eigenvalue is at least
`c e^(∑ ε / 2 - ε_q)`, for any chosen mode `q`: the vacuum or the state with the mode `q`
occupied is even. -/
theorem exists_even_eigenvector_of_ladder (hV : V.PosDef) (hε : ∀ q, 0 < ε q)
    (haa : ∀ q r, a q * a r + a r * a q = 0)
    (haa' : ∀ q r, a q * (a r)ᴴ + (a r)ᴴ * a q = if q = r then 1 else 0)
    (hVa : ∀ q, V * a q = (rexp (ε q) : ℂ) • (a q * V))
    (hcard : Fintype.card m = 2 ^ Fintype.card ι) (hc : 0 < c)
    (hdet : V.det = (c : ℂ) ^ Fintype.card m)
    {P : Matrix m m ℂ} (hP : P.IsHermitian) (hP2 : P * P = 1) (hPV : P * V = V * P)
    (hPa : ∀ q, a q * P = -(P * a q)) (q : ι) :
    ∃ (φ : m → ℂ) (ν : ℝ), φ ≠ 0 ∧ P *ᵥ φ = φ ∧ V *ᵥ φ = (ν : ℂ) • φ
      ∧ c * rexp ((∑ r, ε r) / 2 - ε q) ≤ ν := by
  obtain ⟨⟨ψ, hψ0, hann, hVψ⟩, -⟩ :=
    exists_vacuum_of_ladder hV hε haa haa' hVa hcard hc hdet
  set μ := c * rexp ((∑ r, ε r) / 2) with hμ
  by_cases h : ψ + P *ᵥ ψ = 0
  · have hPψ : P *ᵥ ψ = -ψ := eq_neg_of_add_eq_zero_right h
    have hPa' : P * (a q)ᴴ = -((a q)ᴴ * P) := by
      have h := congrArg conjTranspose (hPa q)
      rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, hP.eq] at h
    refine ⟨ladderState a ψ [q], μ * rexp (-ε q),
      ladderState_ne_zero haa' hann hψ0 (List.nodup_singleton q), ?_, ?_, ?_⟩
    · rw [ladderState, ladderState, mulVec_mulVec, hPa', neg_mulVec, ← mulVec_mulVec, hPψ,
        mulVec_neg, neg_neg]
    · have h := mulVec_ladderState hV.isHermitian hVa hVψ [q]
      rwa [List.map_singleton, List.sum_singleton] at h
    · rw [hμ, mul_assoc, ← exp_add, ← sub_eq_add_neg]
  · refine ⟨ψ + P *ᵥ ψ, μ, h, ?_, ?_, ?_⟩
    · rw [mulVec_add, mulVec_mulVec, hP2, one_mulVec, add_comm]
    · rw [mulVec_add, mulVec_mulVec, ← hPV, ← mulVec_mulVec, hVψ, mulVec_smul, smul_add]
    · rw [hμ]
      gcongr
      exact sub_le_self _ (hε q).le

end PhysicsMath.Mathematics
