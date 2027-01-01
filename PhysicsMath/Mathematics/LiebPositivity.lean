module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# Lieb's matrix positivity

For Hermitian matrices `K` and `V_x` the map `W ↦ K W + W K - ∑_x V_x W V_x` on matrices is
self-adjoint for the scalar product `tr (W† W')`. If only the trivial subspaces are invariant
under `K` and all `V_x`, its lowest eigenvalue is simple and has a positive definite eigenvector.

The argument is Lieb's: replacing a Hermitian `W` by `|W|` does not raise `tr (W† L W)`, and the
kernel of a positive semidefinite eigenvector is invariant under `K` and all `V_x`.

## Main results
- `exists_posDef_ground`

## References
- E. H. Lieb, *Two theorems on the Hubbard model*, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- The map `W ↦ K W + W K - ∑_x V_x W V_x`. -/
def liebMap (K : Matrix m m ℂ) (V : ι → Matrix m m ℂ) (W : Matrix m m ℂ) : Matrix m m ℂ :=
  K * W + W * K - ∑ x, V x * W * V x

theorem liebMap_add (K : Matrix m m ℂ) (V : ι → Matrix m m ℂ) (W W' : Matrix m m ℂ) :
    liebMap K V (W + W') = liebMap K V W + liebMap K V W' := by
  simp only [liebMap, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  abel

theorem liebMap_smul (K : Matrix m m ℂ) (V : ι → Matrix m m ℂ) (c : ℂ) (W : Matrix m m ℂ) :
    liebMap K V (c • W) = c • liebMap K V W := by
  simp only [liebMap, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_sum]

theorem liebMap_sub (K : Matrix m m ℂ) (V : ι → Matrix m m ℂ) (W W' : Matrix m m ℂ) :
    liebMap K V (W - W') = liebMap K V W - liebMap K V W' := by
  rw [sub_eq_add_neg, liebMap_add, ← neg_one_smul ℂ W', liebMap_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem conjTranspose_liebMap {K : Matrix m m ℂ} {V : ι → Matrix m m ℂ} (hK : K.IsHermitian)
    (hV : ∀ x, (V x).IsHermitian) (W : Matrix m m ℂ) : (liebMap K V W)ᴴ = liebMap K V Wᴴ := by
  simp only [liebMap, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
    conjTranspose_sum, hK.eq, fun x => (hV x).eq, Matrix.mul_assoc]
  rw [add_comm]

private theorem re_trace_mul_nonneg {P Q : Matrix m m ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.nonneg
  rw [star_eq_conjTranspose, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc]
  exact (Complex.le_def.1 (hQ.mul_mul_conjTranspose_same B).trace_nonneg).1

variable [DecidableEq m] {K : Matrix m m ℂ} {V : ι → Matrix m m ℂ}

/-- The map as a matrix on the entries of `W`. -/
private def liebMatrix (K : Matrix m m ℂ) (V : ι → Matrix m m ℂ) : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun p q => (K p.1 q.1 * if p.2 = q.2 then 1 else 0)
    + (if p.1 = q.1 then 1 else 0) * K q.2 p.2 - ∑ x, V x p.1 q.1 * V x q.2 p.2

private theorem liebMatrix_mulVec (W : Matrix m m ℂ) :
    liebMatrix K V *ᵥ (fun p => W p.1 p.2) = fun p => liebMap K V W p.1 p.2 := by
  funext p
  simp only [mulVec, dotProduct, liebMatrix, of_apply, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib, liebMap, Matrix.sub_apply, Matrix.add_apply]
  congr 1
  · congr 1
    · rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine sum_congr rfl fun c _ => ?_
      simp [mul_ite, ite_mul]
    · rw [Fintype.sum_prod_type, Matrix.mul_apply, sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp [mul_comm]
  · simp only [Matrix.sum_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, sum_comm, Matrix.mul_apply]
    refine sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun c _ => by ring

omit [Fintype m] in
private theorem isHermitian_liebMatrix (hK : K.IsHermitian) (hV : ∀ x, (V x).IsHermitian) :
    (liebMatrix K V).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, liebMatrix, of_apply, star_sub, star_add, star_mul', star_sum,
    apply_ite star, star_one, star_zero, hK.apply, fun x => (hV x).apply, eq_comm]

omit [DecidableEq m] in
private theorem star_dotProduct_entries (W W' : Matrix m m ℂ) :
    star (fun p : m × m => W p.1 p.2) ⬝ᵥ (fun p => W' p.1 p.2) = (Wᴴ * W').trace := by
  rw [dotProduct, Fintype.sum_prod_type, sum_comm, trace]
  rfl

omit [DecidableEq m] in
/-- **The kernel of a positive semidefinite eigenvector is invariant** under `K` and all `V_x`, so
such an eigenvector is positive definite if only the trivial subspaces are invariant. -/
private theorem posDef_of_liebMap_eq (hV : ∀ x, (V x).IsHermitian)
    (hirr : ∀ S : Submodule ℂ (m → ℂ), (∀ v ∈ S, K *ᵥ v ∈ S) → (∀ x, ∀ v ∈ S, V x *ᵥ v ∈ S) →
      S = ⊥ ∨ S = ⊤)
    {E : ℝ} {P : Matrix m m ℂ} (hP : P.PosSemidef) (hPE : liebMap K V P = (E : ℂ) • P)
    (hP0 : P ≠ 0) : P.PosDef := by
  have hker : ∀ v, P *ᵥ v = 0 → (∀ x, P *ᵥ (V x *ᵥ v) = 0) ∧ P *ᵥ (K *ᵥ v) = 0 := by
    intro v hv
    have hvP : star v ᵥ* P = 0 := by
      rw [← congrArg (star v ᵥ* ·) hP.isHermitian.eq, ← star_mulVec, hv, star_zero]
    have hLv : liebMap K V P *ᵥ v = 0 := by rw [hPE, smul_mulVec, hv, smul_zero]
    have h1 : star v ⬝ᵥ (liebMap K V P *ᵥ v)
        = -∑ x, star (V x *ᵥ v) ⬝ᵥ (P *ᵥ (V x *ᵥ v)) := by
      have hKP : star v ⬝ᵥ ((K * P) *ᵥ v) = 0 := by
        rw [← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]
      have hPK : star v ⬝ᵥ ((P * K) *ᵥ v) = 0 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, hvP, zero_dotProduct]
      rw [liebMap, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hKP, hPK, add_zero,
        zero_sub, sum_mulVec, dotProduct_sum]
      refine congrArg _ (sum_congr rfl fun x _ => ?_)
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (hV x).eq]
    rw [hLv, dotProduct_zero, eq_comm, neg_eq_zero,
      sum_eq_zero_iff_of_nonneg fun x _ => hP.dotProduct_mulVec_nonneg _] at h1
    have hPV : ∀ x, P *ᵥ (V x *ᵥ v) = 0 := fun x =>
      hP.dotProduct_mulVec_zero_iff.1 (h1 x (mem_univ x))
    refine ⟨hPV, ?_⟩
    have h2 : liebMap K V P *ᵥ v = P *ᵥ (K *ᵥ v) := by
      rw [liebMap, sub_mulVec, add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add,
        sum_mulVec, sum_eq_zero, sub_zero, ← mulVec_mulVec]
      intro x _
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPV, mulVec_zero]
    rw [← h2, hLv]
  have hS := hirr (LinearMap.ker P.mulVecLin)
    (fun v hv => (hker v hv).2) (fun x v hv => (hker v hv).1 x)
  refine PosDef.of_dotProduct_mulVec_pos hP.isHermitian fun v hv => ?_
  refine (hP.dotProduct_mulVec_nonneg v).lt_of_ne' fun h => ?_
  have hPv := hP.dotProduct_mulVec_zero_iff.1 h
  rcases hS with hS | hS
  · exact hv ((Submodule.eq_bot_iff _).1 hS v hPv)
  · refine hP0 (Matrix.ext_iff_mulVec.2 fun w => ?_)
    have : w ∈ LinearMap.ker P.mulVecLin := hS ▸ Submodule.mem_top
    rw [zero_mulVec]
    exact this

/-- **Replacing a Hermitian ground state `H` by its absolute value** `H⁺ + H⁻` gives a ground state
again; hence `H` is positive or negative definite. -/
private theorem posDef_of_ground (hV : ∀ x, (V x).IsHermitian)
    (hirr : ∀ S : Submodule ℂ (m → ℂ), (∀ v ∈ S, K *ᵥ v ∈ S) → (∀ x, ∀ v ∈ S, V x *ᵥ v ∈ S) →
      S = ⊥ ∨ S = ⊤)
    {E : ℝ} (hmin : ∀ W, (Wᴴ * liebMap K V W).trace.re ≤ E * (Wᴴ * W).trace.re →
      liebMap K V W = (E : ℂ) • W)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (hHE : liebMap K V H = (E : ℂ) • H) (hH0 : H ≠ 0) :
    (H.PosDef ∨ (-H).PosDef) ∧ (H⁺ + H⁻).PosDef
      ∧ liebMap K V (H⁺ + H⁻) = (E : ℂ) • (H⁺ + H⁻) := by
  set P := H⁺ with hPd
  set Q := H⁻ with hQd
  have hP : P.PosSemidef := nonneg_iff_posSemidef.1 (CFC.posPart_nonneg H)
  have hQ : Q.PosSemidef := nonneg_iff_posSemidef.1 (CFC.negPart_nonneg H)
  have hPQ : P * Q = 0 := CFC.posPart_mul_negPart H
  have hQP : Q * P = 0 := CFC.negPart_mul_posPart H
  have hsub : P - Q = H := CFC.posPart_sub_negPart H hH
  set A := P + Q with hA
  have hAh : Aᴴ = A := (hP.isHermitian.add hQ.isHermitian).eq
  have hsq : A * A = H * H := by
    rw [hA, ← hsub]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hPQ, hQP]
    abel
  have hexp : ∀ B : Matrix m m ℂ, (B * liebMap K V B).trace
      = (B * B * K).trace + (B * B * K).trace - ∑ x, (B * V x * B * V x).trace := by
    intro B
    rw [liebMap, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Matrix.mul_sum,
      trace_sum, ← Matrix.mul_assoc B K, trace_mul_cycle B K B, ← Matrix.mul_assoc B B]
    simp only [Matrix.mul_assoc]
  have hcross : ∀ x, (A * V x * A * V x).trace.re
      = (H * V x * H * V x).trace.re + 4 * (P * (V x * Q * V x)).trace.re := by
    intro x
    have hcyc : (Q * V x * P * V x).trace = (P * V x * Q * V x).trace := by
      rw [Matrix.mul_assoc (Q * V x), trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h : (A * V x * A * V x).trace
        = (H * V x * H * V x).trace + 4 * (P * V x * Q * V x).trace := by
      rw [hA, ← hsub]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add,
        trace_sub]
      rw [hcyc]
      ring
    rw [h, Complex.add_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) from by norm_num,
      Complex.re_ofReal_mul]
    simp only [Matrix.mul_assoc]
  have hpos : ∀ x, 0 ≤ (P * (V x * Q * V x)).trace.re := fun x => by
    have h := hQ.mul_mul_conjTranspose_same (V x)
    rw [(hV x).eq] at h
    exact re_trace_mul_nonneg hP h
  have hAE : liebMap K V A = (E : ℂ) • A := by
    refine hmin A ?_
    have hn' : (Aᴴ * A).trace.re = (Hᴴ * H).trace.re := by rw [hAh, hH.eq, hsq]
    have hH' : (Hᴴ * liebMap K V H).trace.re = E * (Hᴴ * H).trace.re := by
      rw [hHE, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hn', ← hH', hAh, hH.eq, hexp, hexp, hsq, Complex.sub_re, Complex.sub_re,
      Complex.re_sum, Complex.re_sum]
    refine sub_le_sub_left (sum_le_sum fun x _ => ?_) _
    rw [hcross]
    linarith [hpos x]
  have hPE : liebMap K V P = (E : ℂ) • P := by
    have h : P = (2⁻¹ : ℂ) • (A + H) := by
      rw [hA, ← hsub]
      module
    rw [h, liebMap_smul, liebMap_add, hAE, hHE, ← smul_add, smul_comm]
  have hQE : liebMap K V Q = (E : ℂ) • Q := by
    have h : Q = A - P := by rw [hA, add_sub_cancel_left]
    rw [h, liebMap_sub, hAE, hPE, smul_sub]
  have hone : P = 0 ∨ Q = 0 := by
    refine or_iff_not_imp_left.2 fun hP0 => ?_
    have hPd := posDef_of_liebMap_eq hV hirr hP hPE hP0
    exact hPd.isUnit.mul_right_eq_zero.1 hPQ
  have hdefH : H.PosDef ∨ (-H).PosDef := by
    rcases hone with h | h
    · have e : -H = Q := by rw [← hsub, h, zero_sub, neg_neg]
      refine Or.inr (e ▸ posDef_of_liebMap_eq hV hirr hQ hQE fun hq => hH0 ?_)
      rw [← hsub, h, hq, sub_zero]
    · have e : H = P := by rw [← hsub, h, sub_zero]
      exact Or.inl (e ▸ posDef_of_liebMap_eq hV hirr hP hPE (e ▸ hH0))
  refine ⟨hdefH, ?_, hAE⟩
  rcases hone with h | h
  · rw [hA, h, zero_add]
    refine posDef_of_liebMap_eq hV hirr hQ hQE fun hq => hH0 ?_
    rw [← hsub, h, hq, sub_zero]
  · rw [hA, h, add_zero]
    exact posDef_of_liebMap_eq hV hirr hP hPE fun hp => hH0 (by rw [← hsub, h, hp, sub_zero])

omit [DecidableEq m] in
/-- The Hermitian and anti-Hermitian parts of an eigenvector are eigenvectors. -/
private theorem exists_hermitian_parts (hK : K.IsHermitian) (hV : ∀ x, (V x).IsHermitian) {E : ℝ}
    {W : Matrix m m ℂ} (hW : liebMap K V W = (E : ℂ) • W) :
    ∃ H₁ H₂ : Matrix m m ℂ, H₁.IsHermitian ∧ H₂.IsHermitian
      ∧ liebMap K V H₁ = (E : ℂ) • H₁ ∧ liebMap K V H₂ = (E : ℂ) • H₂
      ∧ W = H₁ + Complex.I • H₂ := by
  have hW' : liebMap K V Wᴴ = (E : ℂ) • Wᴴ := by
    rw [← conjTranspose_liebMap hK hV, hW, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  refine ⟨(2⁻¹ : ℂ) • (W + Wᴴ), (2⁻¹ * Complex.I : ℂ) • (Wᴴ - W), ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm, star_inv₀, star_ofNat]
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      star_mul', star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]
    module
  · rw [liebMap_smul, liebMap_add, hW, hW', ← smul_add, smul_comm]
  · rw [liebMap_smul, liebMap_sub, hW, hW', ← smul_sub, smul_comm]
  · rw [smul_smul, ← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
    module

/-- **Lieb's theorem on matrix positivity**: if only the trivial subspaces are invariant under
`K` and all `V_x`, the lowest eigenvalue of `W ↦ K W + W K - ∑_x V_x W V_x` has a positive
definite eigenvector, and every other eigenvector for it is a multiple of this one. -/
theorem exists_posDef_ground (hK : K.IsHermitian) (hV : ∀ x, (V x).IsHermitian)
    (hirr : ∀ S : Submodule ℂ (m → ℂ), (∀ v ∈ S, K *ᵥ v ∈ S) → (∀ x, ∀ v ∈ S, V x *ᵥ v ∈ S) →
      S = ⊥ ∨ S = ⊤) :
    ∃ (E : ℝ) (W₀ : Matrix m m ℂ), W₀.PosDef ∧ liebMap K V W₀ = (E : ℂ) • W₀
      ∧ (∀ W, E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebMap K V W).trace.re)
      ∧ ∀ W, liebMap K V W = (E : ℂ) • W → ∃ c : ℂ, W = c • W₀ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 : ∀ W : Matrix m m ℂ, W = 0 := fun W => Subsingleton.elim _ _
    refine ⟨0, 0, PosDef.of_dotProduct_mulVec_pos isHermitian_zero fun v hv =>
      absurd (Subsingleton.elim v 0) hv, ?_, fun W => ?_, fun W _ => ⟨0, ?_⟩⟩
    · rw [h0 (liebMap K V 0), smul_zero]
    · simp [h0 W]
    · rw [h0 W, smul_zero]
  obtain ⟨E, hE⟩ := exists_isLeastEnergy (M := liebMatrix K V) (p := fun _ => True)
    (isHermitian_liebMatrix hK hV) (fun _ _ _ h => absurd trivial h)
    ⟨(Classical.arbitrary m, Classical.arbitrary m), trivial⟩
  have hq : ∀ W : Matrix m m ℂ, quadForm (liebMatrix K V) (fun p => W p.1 p.2)
      = (Wᴴ * liebMap K V W).trace.re := fun W => by
    rw [quadForm, liebMatrix_mulVec, star_dotProduct_entries]
  have hn : ∀ W : Matrix m m ℂ, sqNorm (fun p : m × m => W p.1 p.2) = (Wᴴ * W).trace.re :=
    fun W => by rw [sqNorm, star_dotProduct_entries]
  have hlow : ∀ W, E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebMap K V W).trace.re := fun W => by
    rw [← hq, ← hn]
    exact hE.le_quadForm _ fun _ h => absurd trivial h
  have hmin : ∀ W, (Wᴴ * liebMap K V W).trace.re ≤ E * (Wᴴ * W).trace.re →
      liebMap K V W = (E : ℂ) • W := by
    intro W h
    rw [← hq, ← hn] at h
    have := hE.mulVec_eq_of_quadForm_le (isHermitian_liebMatrix hK hV)
      (fun _ _ _ h => absurd trivial h) (fun _ h => absurd trivial h) h
    rw [liebMatrix_mulVec] at this
    ext a b
    exact congrFun this (a, b)
  -- a positive definite ground state
  have hex : ∃ H : Matrix m m ℂ, H.IsHermitian ∧ liebMap K V H = (E : ℂ) • H ∧ H ≠ 0 := by
    obtain ⟨v, hv, -, hvE⟩ := hE.exists_eigenvector
    set W : Matrix m m ℂ := Matrix.of fun a b => v (a, b) with hW
    have hWE : liebMap K V W = (E : ℂ) • W := by
      have h := liebMatrix_mulVec (K := K) (V := V) W
      have e : (fun p : m × m => W p.1 p.2) = v := rfl
      rw [e, hvE] at h
      ext a b
      exact (congrFun h (a, b)).symm
    have hW0 : W ≠ 0 := fun h => hv (funext fun p => congrFun (congrFun h p.1) p.2)
    obtain ⟨H₁, H₂, h1, h2, h3, h4, h5⟩ := exists_hermitian_parts hK hV hWE
    by_cases h : H₁ = 0
    · exact ⟨H₂, h2, h4, fun h' => hW0 (by rw [h5, h, h', smul_zero, add_zero])⟩
    · exact ⟨H₁, h1, h3, h⟩
  obtain ⟨H, hH, hHE, hH0⟩ := hex
  obtain ⟨-, hW₀, hW₀E⟩ := posDef_of_ground hV hirr hmin hH hHE hH0
  set W₀ := H⁺ + H⁻
  have htr : W₀.trace ≠ 0 := hW₀.trace_pos.ne'
  have huniq : ∀ G : Matrix m m ℂ, G.IsHermitian → liebMap K V G = (E : ℂ) • G →
      ∃ c : ℂ, G = c • W₀ := by
    intro G hG hGE
    set r : ℝ := G.trace.re / W₀.trace.re with hr
    have htrre : ∀ B : Matrix m m ℂ, B.IsHermitian → (B.trace.re : ℂ) = B.trace := by
      intro B hB
      refine Complex.conj_eq_iff_re.1 ?_
      rw [← Complex.star_def, ← trace_conjTranspose, hB.eq]
    have hrW : (r : ℂ) * W₀.trace = G.trace := by
      rw [hr, Complex.ofReal_div, htrre _ hG, htrre _ hW₀.isHermitian, div_mul_cancel₀ _ htr]
    refine ⟨r, sub_eq_zero.1 (by_contra fun hne => ?_)⟩
    have hD : (G - (r : ℂ) • W₀).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hG.eq, hW₀.isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    have hDE : liebMap K V (G - (r : ℂ) • W₀) = (E : ℂ) • (G - (r : ℂ) • W₀) := by
      rw [liebMap_sub, liebMap_smul, hGE, hW₀E, smul_sub, smul_comm]
    have h0 : (G - (r : ℂ) • W₀).trace = 0 := by
      rw [trace_sub, trace_smul, smul_eq_mul, hrW, sub_self]
    rcases (posDef_of_ground hV hirr hmin hD hDE hne).1 with h | h
    · exact h.trace_pos.ne' h0
    · exact h.trace_pos.ne' (by rw [trace_neg, h0, neg_zero])
  refine ⟨E, W₀, hW₀, hW₀E, hlow, fun W hW => ?_⟩
  obtain ⟨H₁, H₂, h1, h2, h3, h4, h5⟩ := exists_hermitian_parts hK hV hW
  obtain ⟨c₁, hc₁⟩ := huniq H₁ h1 h3
  obtain ⟨c₂, hc₂⟩ := huniq H₂ h2 h4
  exact ⟨c₁ + Complex.I * c₂, by rw [h5, hc₁, hc₂, smul_smul, ← add_smul]⟩

end PhysicsMath.Mathematics
