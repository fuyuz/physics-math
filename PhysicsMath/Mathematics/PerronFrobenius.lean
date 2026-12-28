module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed

/-!
# Perron–Frobenius for matrices with nonnegative off-diagonal entries

Let `T` be a finite real matrix whose off-diagonal entries are nonnegative and which is
irreducible: from every index every other one is reached through positive off-diagonal entries.
Then the largest number `μ` with `μ v ≤ T v` for some `v ≥ 0`, `v ≠ 0` is an eigenvalue of `T` with
a positive eigenvector, and no eigenvalue of `T`, real or complex, has a larger real part.
Pure mathematics; no physical assumption is used.

## Main definitions
- `IsIrreducibleMetzler T`, `perronRoot T`

## Main results
- `exists_pos_eigenvector`: a positive eigenvector with the eigenvalue `perronRoot T`
- `eq_perronRoot`: the only eigenvalue with a positive eigenvector
- `re_le_perronRoot`: it has the largest real part of all eigenvalues
- `le_perronRoot`, `perronRoot_le`: bounds from test vectors
- `perronRoot_transpose`

## References
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed. (1981), Ch. 2
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.Mathematics.PerronFrobenius

variable {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}

/-- The off-diagonal entries are nonnegative, and every index is reached from every other one
through positive off-diagonal entries. -/
structure IsIrreducibleMetzler (T : Matrix ι ι ℝ) : Prop where
  /-- The off-diagonal entries are nonnegative. -/
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ T i j
  /-- The matrix is irreducible. -/
  connected : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i j

omit [Fintype ι] in
/-- The transpose is irreducible too. -/
theorem IsIrreducibleMetzler.transpose (hT : IsIrreducibleMetzler T) :
    IsIrreducibleMetzler Tᵀ where
  offDiag_nonneg i j h := hT.offDiag_nonneg j i h.symm
  connected i j := by
    have h := Relation.reflTransGen_swap.2 (hT.connected j i)
    exact h.lift id fun a b h => ⟨h.1.symm, h.2⟩

/-- The **Perron root**: the largest `μ` with `μ v ≤ T v` for some `v ≥ 0`, `v ≠ 0`. -/
noncomputable def perronRoot (T : Matrix ι ι ℝ) : ℝ :=
  sSup {μ | ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ ∀ i, μ * v i ≤ (T *ᵥ v) i}

section Construction

variable {M : Matrix ι ι ℝ}

/-- The vectors with nonnegative components that add up to `1`. -/
private def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

private theorem isCompact_simplex : IsCompact (simplex ι) := by
  have h : simplex ι ⊆ Set.univ.pi (fun _ => Set.Icc 0 1) := fun v hv i _ =>
    ⟨hv.1 i, hv.2 ▸ single_le_sum (fun k _ => hv.1 k) (mem_univ i)⟩
  have hcl : IsClosed (simplex ι) := by
    have h1 : IsClosed {v : ι → ℝ | ∀ i, 0 ≤ v i} := by
      rw [show {v : ι → ℝ | ∀ i, 0 ≤ v i} = ⋂ i, {v | 0 ≤ v i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl h

variable [DecidableEq ι]

/-- A matrix with nonnegative entries and diagonal entries at least `1`. -/
private structure IsSpreading (M : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  one_le : ∀ i, 1 ≤ M i i
  connected : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i j

omit [DecidableEq ι] in
private theorem IsSpreading.le_mulVec (hM : IsSpreading M) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : ι) : w i ≤ (M *ᵥ w) i := by
  refine le_trans ?_ (single_le_sum (f := fun j => M i j * w j)
    (fun j _ => mul_nonneg (hM.nonneg i j) (hw j)) (mem_univ i))
  exact le_mul_of_one_le_left (hw i) (hM.one_le i)

private theorem IsSpreading.pow_succ_mulVec (n : ℕ) (w : ι → ℝ) :
    M ^ (n + 1) *ᵥ w = M *ᵥ (M ^ n *ᵥ w) := by
  rw [pow_succ', mulVec_mulVec]

private theorem IsSpreading.pow_nonneg (hM : IsSpreading M) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (n : ℕ) : ∀ i, 0 ≤ (M ^ n *ᵥ w) i := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    intro i
    rw [IsSpreading.pow_succ_mulVec]
    exact (ih i).trans (hM.le_mulVec ih i)

private theorem IsSpreading.monotone_pow (hM : IsSpreading M) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : ι) : Monotone fun n => (M ^ n *ᵥ w) i := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [IsSpreading.pow_succ_mulVec]
  exact hM.le_mulVec (hM.pow_nonneg hw n) i

/-- A high power makes every nonzero vector with nonnegative components positive. -/
private theorem IsSpreading.exists_pow_pos (hM : IsSpreading M) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hne : w ≠ 0) : ∃ n, ∀ i, 0 < (M ^ n *ᵥ w) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hj' : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
  have each : ∀ i, ∃ n, 0 < (M ^ n *ᵥ w) i := by
    intro i
    induction hM.connected i j using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by simpa using hj'⟩
    | @head a b hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [IsSpreading.pow_succ_mulVec]
      refine lt_of_lt_of_le (mul_pos hab.2 hn) ?_
      exact single_le_sum (f := fun k => M a k * (M ^ n *ᵥ w) k)
        (fun k _ => mul_nonneg (hM.nonneg a k) (hM.pow_nonneg hw n k)) (mem_univ b)
  choose n hn using each
  exact ⟨univ.sup n, fun i => lt_of_lt_of_le (hn i) (hM.monotone_pow hw i (le_sup (mem_univ i)))⟩

omit [DecidableEq ι] in
/-- `μ ≤ ∑ M i j` if `μ v ≤ M v` for a vector `v` of the simplex. -/
private theorem IsSpreading.le_sum {μ : ℝ} (hM : IsSpreading M) {v : ι → ℝ}
    (hv : v ∈ simplex ι) (hle : ∀ i, μ * v i ≤ (M *ᵥ v) i) : μ ≤ ∑ i, ∑ j, M i j := by
  have h1 : ∀ j, v j ≤ 1 := fun j =>
    hv.2 ▸ single_le_sum (fun k _ => hv.1 k) (mem_univ j)
  calc μ = ∑ i, μ * v i := by rw [← mul_sum, hv.2, mul_one]
    _ ≤ ∑ i, (M *ᵥ v) i := sum_le_sum fun i _ => hle i
    _ ≤ ∑ i, ∑ j, M i j := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hM.nonneg i j) (h1 j)

/-- If `μ v ≤ M v` is not an equality, `μ` can be increased. -/
private theorem IsSpreading.exists_gt [Nonempty ι] (hM : IsSpreading M) {μ : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (hle : ∀ i, μ * v i ≤ (M *ᵥ v) i)
    (hne : M *ᵥ v ≠ μ • v) :
    ∃ ν, μ < ν ∧ ∃ u ∈ simplex ι, ∀ i, ν * u i ≤ (M *ᵥ u) i := by
  set w := M *ᵥ v - μ • v with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    exact hle i
  have mono : ∀ {a : ι → ℝ}, (∀ i, 0 ≤ a i) → ∀ i {k l : ℕ}, k ≤ l →
      (M ^ k *ᵥ a) i ≤ (M ^ l *ᵥ a) i := fun ha i _ _ h => hM.monotone_pow ha i h
  obtain ⟨n, hn⟩ := hM.exists_pow_pos hw0 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := hM.exists_pow_pos hv hv0
  set u := M ^ max n m *ᵥ v with hu
  have hupos : ∀ i, 0 < u i := fun i =>
    (hm i).trans_le (mono hv i (le_max_right n m))
  have hgap : ∀ i, 0 < (M *ᵥ u) i - μ * u i := fun i => by
    have hcomm : M *ᵥ u - μ • u = M ^ max n m *ᵥ w := by
      rw [hw, mulVec_sub, mulVec_smul, hu, mulVec_mulVec, mulVec_mulVec, ← pow_succ, ← pow_succ']
    have h := (hn i).trans_le (mono hw0 i (le_max_left n m))
    rwa [← hcomm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  obtain ⟨i₀, -, hmin⟩ := exists_min_image univ (fun i => ((M *ᵥ u) i - μ * u i) / u i)
    univ_nonempty
  set δ := ((M *ᵥ u) i₀ - μ * u i₀) / u i₀ with hδ
  have hδ0 : 0 < δ := div_pos (hgap i₀) (hupos i₀)
  have hS : 0 < ∑ i, u i := sum_pos (fun i _ => hupos i) univ_nonempty
  refine ⟨μ + δ, by linarith, (∑ i, u i)⁻¹ • u, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hS.le) (hupos i).le
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum, inv_mul_cancel₀ hS.ne']
  · have h := (le_div_iff₀ (hupos i)).1 (hmin i (mem_univ i))
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hS.le)
    linarith

/-- **Perron's theorem** for a spreading matrix. -/
private theorem IsSpreading.exists_eigen [Nonempty ι] (hM : IsSpreading M) :
    ∃ (μ : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ M *ᵥ v = μ • v := by
  set B := ∑ i, ∑ j, M i j with hB
  set K : Set ((ι → ℝ) × ℝ) := (simplex ι ×ˢ Set.Icc 0 B) ∩
    {x | ∀ i, x.2 * x.1 i ≤ (M *ᵥ x.1) i} with hK
  have hcl : IsClosed {x : (ι → ℝ) × ℝ | ∀ i, x.2 * x.1 i ≤ (M *ᵥ x.1) i} := by
    rw [show {x : (ι → ℝ) × ℝ | ∀ i, x.2 * x.1 i ≤ (M *ᵥ x.1) i}
      = ⋂ i, {x | x.2 * x.1 i ≤ (M *ᵥ x.1) i} by ext; simp]
    refine isClosed_iInter fun i => isClosed_le (by fun_prop) ?_
    simp only [mulVec, dotProduct]
    fun_prop
  have hcomp : IsCompact K := (isCompact_simplex.prod isCompact_Icc).inter_right hcl
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => hM.nonneg i j
  have hne : K.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hsingle : Pi.single i 1 ∈ simplex ι :=
      ⟨fun k => (Pi.single_nonneg.2 zero_le_one : (0 : ι → ℝ) ≤ Pi.single i 1) k,
        by rw [univ.sum_pi_single' i 1, ite_eq_left (mem_univ i)]⟩
    refine ⟨(Pi.single i 1, 0), ⟨hsingle, le_rfl, hB0⟩, fun j => ?_⟩
    rw [zero_mul]
    exact sum_nonneg fun k _ =>
      mul_nonneg (hM.nonneg j k) (hsingle.1 k)
  obtain ⟨⟨v, μ⟩, ⟨⟨hv, hμ⟩, hle⟩, hmax⟩ :=
    hcomp.exists_isMaxOn hne continuous_snd.continuousOn
  have hv0 : v ≠ 0 := by
    intro h
    have h1 : ∑ i, v i = 1 := hv.2
    simp [h] at h1
  have heq : M *ᵥ v = μ • v := by
    by_contra hcon
    obtain ⟨ν, hν, u, hu, hule⟩ := hM.exists_gt hv.1 hv0 hle hcon
    have hmem : (u, ν) ∈ K := ⟨⟨hu, hμ.1.trans hν.le, hM.le_sum hu hule⟩, hule⟩
    exact absurd (hmax hmem) (not_le.2 hν)
  refine ⟨μ, v, fun i => ?_, heq⟩
  obtain ⟨m, hm⟩ := hM.exists_pow_pos hv.1 hv0
  have hpow : ∀ n, M ^ n *ᵥ v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [IsSpreading.pow_succ_mulVec, ih, mulVec_smul, heq, smul_smul, pow_succ]
  refine lt_of_le_of_ne (hv.1 i) fun h => ?_
  have := hm i
  rw [hpow, Pi.smul_apply, ← h, smul_zero] at this
  exact lt_irrefl _ this

end Construction

/-- An irreducible matrix with nonnegative off-diagonal entries has a positive eigenvector. -/
private theorem exists_pos_eigen [Nonempty ι] (hT : IsIrreducibleMetzler T) :
    ∃ (μ : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ T *ᵥ v = μ • v := by
  classical
  set c := 1 + ∑ i, |T i i| with hc
  have hdiag : ∀ i, 1 ≤ (T + c • (1 : Matrix ι ι ℝ)) i i := fun i => by
    have h1 : |T i i| ≤ ∑ j, |T j j| :=
      single_le_sum (f := fun j => |T j j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 := neg_abs_le (T i i)
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  have hoff : ∀ i j, i ≠ j → (T + c • (1 : Matrix ι ι ℝ)) i j = T i j := fun i j h => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, add_zero]
  have hM : IsSpreading (T + c • (1 : Matrix ι ι ℝ)) := by
    refine ⟨fun i j => ?_, hdiag, fun i j => ?_⟩
    · rcases eq_or_ne i j with rfl | h
      · exact zero_le_one.trans (hdiag i)
      · rw [hoff i j h]
        exact hT.offDiag_nonneg i j h
    · refine (hT.connected i j).lift id fun a b h => ⟨h.1, ?_⟩
      exact (hoff a b h.1).symm ▸ h.2
  obtain ⟨μ, v, hv, h⟩ := hM.exists_eigen
  refine ⟨μ - c, v, hv, ?_⟩
  rw [add_mulVec, smul_mulVec, one_mulVec] at h
  rw [sub_smul, ← h, add_sub_cancel_right]

/-- Pairing a subinvariant vector with a positive left eigenvector bounds its factor. -/
private theorem le_of_left_eigen {μ e : ℝ} {u w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwT : Tᵀ *ᵥ w = e • w) (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0)
    (hle : ∀ i, μ * u i ≤ (T *ᵥ u) i) : μ ≤ e := by
  have hpos : 0 < w ⬝ᵥ u := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu0
    exact sum_pos' (fun i _ => mul_nonneg (hw i).le (hu i))
      ⟨j, mem_univ j, mul_pos (hw j) (lt_of_le_of_ne (hu j) (Ne.symm hj))⟩
  have h : μ * (w ⬝ᵥ u) ≤ e * (w ⬝ᵥ u) := by
    calc μ * (w ⬝ᵥ u) = w ⬝ᵥ (μ • u) := by rw [dotProduct_smul, smul_eq_mul]
      _ ≤ w ⬝ᵥ (T *ᵥ u) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le
      _ = e * (w ⬝ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hwT, smul_dotProduct, smul_eq_mul]
  exact le_of_mul_le_mul_right h hpos

/-- **A positive eigenvector belongs to the Perron root.** -/
theorem eq_perronRoot [Nonempty ι] (hT : IsIrreducibleMetzler T) {μ : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (h : T *ᵥ v = μ • v) : μ = perronRoot T := by
  obtain ⟨e, w, hw, hwT⟩ := exists_pos_eigen hT.transpose
  have hv0 : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun h0 => (hv i).ne' (congrFun h0 i)
  have hμe : μ = e := by
    have hpos : 0 < w ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hw i) (hv i)) univ_nonempty
    refine mul_right_cancel₀ hpos.ne' ?_
    calc μ * (w ⬝ᵥ v) = w ⬝ᵥ (T *ᵥ v) := by rw [h, dotProduct_smul, smul_eq_mul]
      _ = e * (w ⬝ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hwT, smul_dotProduct, smul_eq_mul]
  have hmem : μ ∈ {μ | ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ ∀ i, μ * u i ≤ (T *ᵥ u) i} :=
    ⟨v, fun i => (hv i).le, hv0, fun i => (by rw [h, Pi.smul_apply, smul_eq_mul])⟩
  refine (IsGreatest.csSup_eq ⟨hmem, ?_⟩).symm
  rintro ν ⟨u, hu, hu0, hle⟩
  exact hμe ▸ le_of_left_eigen hw hwT hu hu0 hle

/-- **Perron–Frobenius**: the Perron root is an eigenvalue with a positive eigenvector. -/
theorem exists_pos_eigenvector [Nonempty ι] (hT : IsIrreducibleMetzler T) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ T *ᵥ v = perronRoot T • v := by
  obtain ⟨μ, v, hv, h⟩ := exists_pos_eigen hT
  exact ⟨v, hv, eq_perronRoot hT hv h ▸ h⟩

/-- The transposed matrix has the same Perron root. -/
theorem perronRoot_transpose [Nonempty ι] (hT : IsIrreducibleMetzler T) :
    perronRoot Tᵀ = perronRoot T := by
  obtain ⟨w, hw, hwT⟩ := exists_pos_eigenvector hT.transpose
  obtain ⟨v, hv, h⟩ := exists_pos_eigenvector hT
  refine mul_right_cancel₀ (b := w ⬝ᵥ v)
    (sum_pos (fun i _ => mul_pos (hw i) (hv i)) univ_nonempty).ne' ?_
  calc perronRoot Tᵀ * (w ⬝ᵥ v) = (Tᵀ *ᵥ w) ⬝ᵥ v := by
        rw [hwT, smul_dotProduct, smul_eq_mul]
    _ = w ⬝ᵥ (T *ᵥ v) := by rw [mulVec_transpose, dotProduct_mulVec]
    _ = perronRoot T * (w ⬝ᵥ v) := by rw [h, dotProduct_smul, smul_eq_mul]

/-- A vector `v ≥ 0`, `v ≠ 0` with `μ v ≤ T v` shows `μ ≤ perronRoot T`. -/
theorem le_perronRoot [Nonempty ι] (hT : IsIrreducibleMetzler T) {μ : ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0) (hle : ∀ i, μ * u i ≤ (T *ᵥ u) i) : μ ≤ perronRoot T := by
  obtain ⟨w, hw, hwT⟩ := exists_pos_eigenvector hT.transpose
  rw [perronRoot_transpose hT] at hwT
  exact le_of_left_eigen hw hwT hu hu0 hle

/-- A positive vector `v` with `T v ≤ c v` shows `perronRoot T ≤ c`. -/
theorem perronRoot_le [Nonempty ι] (hT : IsIrreducibleMetzler T) {c : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hle : ∀ i, (T *ᵥ v) i ≤ c * v i) : perronRoot T ≤ c := by
  obtain ⟨w, hw, hwT⟩ := exists_pos_eigenvector hT.transpose
  rw [perronRoot_transpose hT] at hwT
  have hpos : 0 < w ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hw i) (hv i)) univ_nonempty
  refine le_of_mul_le_mul_right ?_ hpos
  calc perronRoot T * (w ⬝ᵥ v) = w ⬝ᵥ (T *ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hwT, smul_dotProduct, smul_eq_mul]
    _ ≤ w ⬝ᵥ (c • v) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le
    _ = c * (w ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]

/-- **The Perron root has the largest real part of all eigenvalues**, real or complex. -/
theorem re_le_perronRoot [Nonempty ι] (hT : IsIrreducibleMetzler T) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (h : ∀ i, ∑ j, (T i j : ℂ) * z j = μ * z i) : μ.re ≤ perronRoot T := by
  classical
  refine le_perronRoot hT (u := fun i => ‖z i‖) (fun i => norm_nonneg _) ?_ fun i => ?_
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    exact fun h0 => hj (norm_eq_zero.1 (congrFun h0 j))
  have hsplit : (μ - (T i i : ℂ)) * z i = ∑ j ∈ univ.erase i, (T i j : ℂ) * z j := by
    rw [sub_mul, ← h i, ← add_sum_erase univ _ (mem_univ i), add_sub_cancel_left]
  have hnorm : ‖μ - (T i i : ℂ)‖ * ‖z i‖ ≤ ∑ j ∈ univ.erase i, T i j * ‖z j‖ := by
    rw [← norm_mul, hsplit]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (hT.offDiag_nonneg i j (ne_of_mem_erase hj).symm)]
  have hre : μ.re - T i i ≤ ‖μ - (T i i : ℂ)‖ := by
    have := Complex.re_le_norm (μ - (T i i : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have := (mul_le_mul_of_nonneg_right hre (norm_nonneg (z i))).trans hnorm
  simp only [mulVec, dotProduct]
  rw [← add_sum_erase univ _ (mem_univ i)]
  linarith

end PhysicsMath.Mathematics.PerronFrobenius
