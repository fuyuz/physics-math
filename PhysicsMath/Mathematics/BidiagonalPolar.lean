module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The corner of the orthogonal polar factor of a bidiagonal matrix

Let `M` be the `N × N` matrix with `h` on the diagonal and `-J` above it, `h, J > 0`, and
`U = M (Mᵀ M)^(-1/2) = ∑ u_n v_nᵀ` its orthogonal polar factor, where `M v_n = λ_n u_n` is the
singular value decomposition. The corner element of `U` is
`U_(N-1, 0) = (2/π) h^N J^(N-1) ∫₀^∞ ds / D_N(s)` with `D_N(s) = det (Mᵀ M + s²)`, which obeys a
linear recurrence, and it tends to `max (1 - (h/J)², 0)` as `N → ∞`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `bidiagonal h J N`, `bidiagonalDet h J s N`: `D_N(s)`
- `polarCorner h J N`

## Main results
- `exists_singular_pairs_bidiagonal`: the singular value decomposition and the corner of `U`
- `polarCorner_pos`, `tendsto_polarCorner`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset MeasureTheory Set Filter Real
open scoped Topology

/-- The matrix with `h` on the diagonal and `-J` above it. -/
def bidiagonal (h J : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k => (if k = j then h else 0) - if (k : ℕ) = j + 1 then J else 0

/-- `D_n(s)`: `D_0 = 1`, `D_1 = h² + s²`, `D_(n+2) = (h² + J² + s²) D_(n+1) - (h J)² D_n`. -/
def bidiagonalDet (h J s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => h ^ 2 + s ^ 2
  | n + 2 => (h ^ 2 + J ^ 2 + s ^ 2) * bidiagonalDet h J s (n + 1)
      - (h * J) ^ 2 * bidiagonalDet h J s n

/-- The same recurrence with `P_1 = h² + J² + s²`: the determinants of the trailing blocks. -/
def bidiagonalTail (h J s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => h ^ 2 + J ^ 2 + s ^ 2
  | n + 2 => (h ^ 2 + J ^ 2 + s ^ 2) * bidiagonalTail h J s (n + 1)
      - (h * J) ^ 2 * bidiagonalTail h J s n

/-- The corner element of the polar factor, `(2/π) h^N J^(N-1) ∫₀^∞ ds / D_N(s)`. -/
noncomputable def polarCorner (h J : ℝ) (N : ℕ) : ℝ :=
  2 / π * h ^ N * J ^ (N - 1) * ∫ s in Ioi (0 : ℝ), (bidiagonalDet h J s N)⁻¹

variable {h J s : ℝ}

theorem bidiagonalDet_succ_eq (h J s : ℝ) : ∀ n : ℕ,
    bidiagonalDet h J s (n + 2)
      = (h ^ 2 + s ^ 2) * bidiagonalTail h J s (n + 1)
        - (h * J) ^ 2 * bidiagonalTail h J s n
  | 0 => by
    simp only [bidiagonalDet, bidiagonalTail]
    ring
  | 1 => by
    simp only [bidiagonalDet, bidiagonalTail]
    ring
  | n + 2 => by
    have h0 := bidiagonalDet_succ_eq h J s n
    have h1 := bidiagonalDet_succ_eq h J s (n + 1)
    rw [bidiagonalDet, show n + 2 + 1 = n + 3 from rfl, h1, h0,
      show bidiagonalTail h J s (n + 3)
        = (h ^ 2 + J ^ 2 + s ^ 2) * bidiagonalTail h J s (n + 2)
          - (h * J) ^ 2 * bidiagonalTail h J s (n + 1) from bidiagonalTail.eq_3 h J s (n + 1),
      bidiagonalTail.eq_3 h J s n]
    ring

private theorem le_bidiagonalDet_succ (h J s : ℝ) : ∀ n : ℕ,
    0 ≤ bidiagonalDet h J s n
      ∧ (h ^ 2 + s ^ 2) * bidiagonalDet h J s n ≤ bidiagonalDet h J s (n + 1)
  | 0 => by simp [bidiagonalDet]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := le_bidiagonalDet_succ h J s n
    have h2 : 0 ≤ bidiagonalDet h J s (n + 1) :=
      le_trans (mul_nonneg (by positivity) h0) h1
    refine ⟨h2, ?_⟩
    have h3 : h ^ 2 * bidiagonalDet h J s n ≤ bidiagonalDet h J s (n + 1) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg s)) h0).trans h1
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg J)
    rw [bidiagonalDet]
    linear_combination h4

/-- `D_N(s) ≥ (h² + s²)^N`. -/
theorem pow_le_bidiagonalDet (h J s : ℝ) : ∀ n : ℕ,
    (h ^ 2 + s ^ 2) ^ n ≤ bidiagonalDet h J s n
  | 0 => by simp [bidiagonalDet]
  | n + 1 => by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (pow_le_bidiagonalDet h J s n) (by positivity)).trans
      (le_bidiagonalDet_succ h J s n).2

private theorem bidiagonalDet_pos (hh : h ≠ 0) (J s : ℝ) (n : ℕ) : 0 < bidiagonalDet h J s n :=
  lt_of_lt_of_le (pow_pos (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg s)) n)
    (pow_le_bidiagonalDet h J s n)

private theorem continuous_bidiagonalDet (h J : ℝ) : ∀ n : ℕ,
    Continuous fun s => bidiagonalDet h J s n
  | 0 => by
    simp only [bidiagonalDet]
    exact continuous_const
  | 1 => by
    simp only [bidiagonalDet]
    fun_prop
  | n + 2 => by
    have h0 := continuous_bidiagonalDet h J n
    have h1 := continuous_bidiagonalDet h J (n + 1)
    simp only [bidiagonalDet]
    fun_prop

private theorem integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (a ^ 2 + s ^ 2)⁻¹) (Ioi 0) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a ^ 2)⁻¹
  refine (h.congr (Eventually.of_forall fun s => ?_)).integrableOn
  have : a ^ 2 + s ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg s)).ne'
  field_simp

private theorem integral_Ioi_inv_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), (a ^ 2 + s ^ 2)⁻¹ = π / (2 * a) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 (inv_pos.mpr ha)
  rw [mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero, inv_inv, smul_eq_mul] at h
  have e : ∀ s : ℝ, (a ^ 2 + s ^ 2)⁻¹ = (a ^ 2)⁻¹ * (1 + (a⁻¹ * s) ^ 2)⁻¹ := fun s => by
    have : a ^ 2 + s ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg s)).ne'
    field_simp
  simp only [e, integral_const_mul, h]
  field_simp

private theorem integrable_inv_bidiagonalDet (hh : 0 < h) (J : ℝ) {N : ℕ} (hN : N ≠ 0) :
    IntegrableOn (fun s => (bidiagonalDet h J s N)⁻¹) (Ioi 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  refine Integrable.mono' ((integrable_inv_add_sq hh).const_mul ((h ^ 2) ^ n)⁻¹)
    ((continuous_bidiagonalDet h J _).inv₀ fun s =>
      (bidiagonalDet_pos hh.ne' J s _).ne').aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (bidiagonalDet_pos hh.ne' J s _).le), ← mul_inv]
  refine inv_anti₀ (mul_pos (pow_pos (pow_pos hh 2) n)
    (add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s))) ?_
  refine le_trans ?_ (pow_le_bidiagonalDet h J s (n + 1))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg h) (le_add_of_nonneg_right (sq_nonneg s)) n) (by positivity)

theorem polarCorner_pos (hh : 0 < h) (hJ : 0 < J) {N : ℕ} (hN : N ≠ 0) :
    0 < polarCorner h J N := by
  refine mul_pos (mul_pos (mul_pos (div_pos two_pos pi_pos) (pow_pos hh _)) (pow_pos hJ _)) ?_
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun s =>
    inv_nonneg.mpr (bidiagonalDet_pos hh.ne' J s N).le)
    (integrable_inv_bidiagonalDet hh J hN)).mpr ?_
  have hsupp : Function.support (fun s => (bidiagonalDet h J s N)⁻¹) = univ :=
    Function.support_eq_univ fun s => inv_ne_zero (bidiagonalDet_pos hh.ne' J s N).ne'
  rw [hsupp, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ### The singular value decomposition -/

/-- The solution of `(Mᵀ M + s²) x = e_0`, where `M` is the bidiagonal matrix. -/
private theorem gram_mulVec_solution (hh : h ≠ 0) (J s : ℝ) (n : ℕ) :
    ((bidiagonal h J (n + 1))ᵀ * bidiagonal h J (n + 1) + (s ^ 2) • 1) *ᵥ
        (fun j : Fin (n + 1) => (h * J) ^ (j : ℕ) * bidiagonalTail h J s (n - j)
          / bidiagonalDet h J s (n + 1))
      = Pi.single 0 1 := by
  set D := bidiagonalDet h J s (n + 1) with hD
  have hD0 : D ≠ 0 := (bidiagonalDet_pos hh J s _).ne'
  -- the solution, extended by zero beyond the last site
  set y : ℕ → ℝ := fun j => if j < n + 1
    then (h * J) ^ j * bidiagonalTail h J s (n - j) / D else 0 with hy
  have hx : (fun j : Fin (n + 1) => (h * J) ^ (j : ℕ) * bidiagonalTail h J s (n - j) / D)
      = fun j : Fin (n + 1) => y j := by
    funext j
    simp only [hy, ite_eq_left j.isLt]
  have hMy : bidiagonal h J (n + 1) *ᵥ (fun j : Fin (n + 1) => y j)
      = fun j : Fin (n + 1) => h * y j - J * y (j + 1) := by
    funext j
    simp only [mulVec, dotProduct, bidiagonal, of_apply, sub_mul, sum_sub_distrib, ite_mul,
      zero_mul, sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    by_cases hj : (j : ℕ) + 1 < n + 1
    · rw [sum_eq_single (⟨j + 1, hj⟩ : Fin (n + 1))]
      · rw [ite_eq_left rfl]
      · intro b _ hb
        exact ite_eq_right fun e => hb (Fin.ext e)
      · simp
    · have h0 : y (j + 1) = 0 := ite_eq_right hj
      rw [h0, mul_zero]
      refine sum_eq_zero fun b _ => ite_eq_right fun e => hj ?_
      have := b.isLt
      omega
  have hMt : ∀ (g : ℕ → ℝ) (k : Fin (n + 1)),
      ((bidiagonal h J (n + 1))ᵀ *ᵥ fun j : Fin (n + 1) => g j) k
        = h * g k - if (k : ℕ) = 0 then 0 else J * g (k - 1) := by
    intro g k
    simp only [mulVec, dotProduct, transpose_apply, bidiagonal, of_apply, sub_mul,
      sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    split_ifs with hk
    · refine sum_eq_zero fun b _ => ite_eq_right ?_
      omega
    · have hlt : (k : ℕ) - 1 < n + 1 := by omega
      rw [sum_eq_single (⟨k - 1, hlt⟩ : Fin (n + 1))]
      · rw [ite_eq_left (by dsimp only; omega)]
      · intro b _ hb
        exact ite_eq_right fun e => hb (Fin.ext (by dsimp only; omega))
      · simp
  rw [hx, add_mulVec, ← mulVec_mulVec, hMy, smul_mulVec, one_mulVec]
  funext k
  rw [Pi.add_apply, hMt (fun j => h * y j - J * y (j + 1)), Pi.smul_apply, smul_eq_mul]
  have hk := k.isLt
  by_cases hk0 : (k : ℕ) = 0
  · have hk' : k = 0 := Fin.ext hk0
    rw [ite_eq_left hk0, sub_zero, hk', Pi.single_eq_same, Fin.val_zero]
    rcases n with - | n
    · have h0 : y 0 = D⁻¹ := by
        simp [hy, bidiagonalTail]
      have h1 : y 1 = 0 := ite_eq_right (lt_irrefl 1)
      rw [zero_add, h0, h1]
      have : D = h ^ 2 + s ^ 2 := by rw [hD, zero_add, bidiagonalDet]
      field_simp
      rw [this]
      ring
    · have h0 : y 0 = bidiagonalTail h J s (n + 1) / D := by
        simp [hy]
      have h1 : y 1 = h * J * bidiagonalTail h J s n / D := by
        simp [hy]
      have : D = (h ^ 2 + s ^ 2) * bidiagonalTail h J s (n + 1)
          - (h * J) ^ 2 * bidiagonalTail h J s n := bidiagonalDet_succ_eq h J s n
      rw [zero_add, h0, h1]
      field_simp
      rw [this]
      ring
  · have hk' : k ≠ 0 := fun e => hk0 (by rw [e, Fin.val_zero])
    rw [ite_eq_right hk0, Pi.single_eq_of_ne hk', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
    obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    have hym : y m = (h * J) ^ m * bidiagonalTail h J s (n - m) / D := ite_eq_left (by omega)
    have hyk : y (m + 1) = (h * J) ^ (m + 1) * bidiagonalTail h J s (n - (m + 1)) / D :=
      ite_eq_left (by omega)
    rw [hm, Nat.add_sub_cancel, hym, hyk]
    rcases Nat.lt_or_ge (m + 1) n with hlt | hge
    · obtain ⟨p, hp⟩ : ∃ p, n = m + p + 2 := ⟨n - m - 2, by omega⟩
      have hyk2 : y (m + 1 + 1) = (h * J) ^ (m + 2) * bidiagonalTail h J s p / D := by
        simp only [hy]
        rw [ite_eq_left (by omega : m + 1 + 1 < n + 1), show n - (m + 1 + 1) = p by omega]
      rw [hyk2, show n - m = p + 2 by omega, show n - (m + 1) = p + 1 by omega,
        bidiagonalTail.eq_3]
      ring
    · have hn : n = m + 1 := by omega
      have hyk2 : y (m + 1 + 1) = 0 := ite_eq_right (by omega)
      rw [hyk2, show n - m = 1 by omega, show n - (m + 1) = 0 by omega]
      simp only [bidiagonalTail]
      ring

/-- **The singular value decomposition of the bidiagonal matrix and the corner of its polar
factor**: orthonormal bases with `M v_n = λ_n u_n` and `Mᵀ u_n = λ_n v_n`, `λ_n > 0`, and
`∑_n (u_n)_(N-1) (v_n)_0 = polarCorner h J N`. -/
theorem exists_singular_pairs_bidiagonal (hh : 0 < h) (J : ℝ) (n : ℕ) :
    ∃ (u v : Fin (n + 1) → Fin (n + 1) → ℝ) (l : Fin (n + 1) → ℝ),
      (∀ a, 0 < l a) ∧ (∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0)
        ∧ (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0)
        ∧ (∀ a, bidiagonal h J (n + 1) *ᵥ v a = l a • u a)
        ∧ (∀ a, (bidiagonal h J (n + 1))ᵀ *ᵥ u a = l a • v a)
        ∧ (∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0)
        ∧ ∑ a, u a (Fin.last n) * v a 0 = polarCorner h J (n + 1) := by
  set M := bidiagonal h J (n + 1) with hM
  have hdet : M.det = h ^ (n + 1) := by
    have htri : M.BlockTriangular id := by
      intro i j hij
      have hij' : (j : ℕ) < i := hij
      simp only [hM, bidiagonal, of_apply]
      rw [ite_eq_right (fun e => by rw [e] at hij'; omega), ite_eq_right (by omega), sub_zero]
    rw [det_of_isUpperTriangular htri]
    have : ∀ i : Fin (n + 1), M i i = h := fun i => by
      simp [hM, bidiagonal]
    simp only [this, prod_const, card_univ, Fintype.card_fin]
  set G := Mᵀ * M with hG
  have hGh : G.IsHermitian := by
    rw [hG, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self M
  set v : Fin (n + 1) → Fin (n + 1) → ℝ := fun a => ⇑(hGh.eigenvectorBasis a) with hv
  set μ := hGh.eigenvalues with hμ
  have hvv : ∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0 := by
    intro a b
    have h1 := orthonormal_iff_ite.mp hGh.eigenvectorBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    exact h1
  have hGv : ∀ a, G *ᵥ v a = μ a • v a := fun a => hGh.mulVec_eigenvectorBasis a
  have hMv : ∀ a b, (M *ᵥ v a) ⬝ᵥ (M *ᵥ v b) = μ b * if a = b then 1 else 0 := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hG, hGv, smul_dotProduct,
      smul_eq_mul]
    rw [hvv]
    by_cases hab : a = b
    · rw [hab]
    · rw [ite_eq_right hab, mul_zero, mul_zero]
  have hμ0 : ∀ a, 0 < μ a := by
    intro a
    have h1 := hMv a a
    rw [ite_eq_left rfl, mul_one] at h1
    have hv0 : v a ≠ 0 := fun e => by
      have := hvv a a
      rw [e, zero_dotProduct, ite_eq_left rfl] at this
      exact zero_ne_one this
    have hMv0 : M *ᵥ v a ≠ 0 := fun e =>
      (hdet ▸ pow_ne_zero _ hh.ne' : M.det ≠ 0) (exists_mulVec_eq_zero_iff.mp ⟨v a, hv0, e⟩)
    have := dotProduct_star_self_pos_iff.mpr hMv0
    rwa [star_trivial, h1] at this
  set l : Fin (n + 1) → ℝ := fun a => √(μ a) with hl
  have hl0 : ∀ a, 0 < l a := fun a => sqrt_pos.mpr (hμ0 a)
  have hll : ∀ a, l a * l a = μ a := fun a => mul_self_sqrt (hμ0 a).le
  set u : Fin (n + 1) → Fin (n + 1) → ℝ := fun a => (l a)⁻¹ • (M *ᵥ v a) with hu
  have huu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0 := by
    intro a b
    simp only [hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, hMv]
    split_ifs with hab
    · subst hab
      rw [mul_one, ← hll]
      have := (hl0 a).ne'
      field_simp
    · simp
  have hMvu : ∀ a, M *ᵥ v a = l a • u a := fun a => by
    simp only [hu]
    rw [smul_inv_smul₀ (hl0 a).ne']
  have hMu : ∀ a, Mᵀ *ᵥ u a = l a • v a := fun a => by
    simp only [hu]
    rw [mulVec_smul, mulVec_mulVec, ← hG, hGv, smul_smul, ← hll]
    congr 1
    have := (hl0 a).ne'
    field_simp
  have hcomplete : ∀ (w : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0)
        → ∀ i j, ∑ a, w a i * w a j = if i = j then 1 else 0 := by
    intro w hw i j
    have h1 : (Matrix.of w) * (Matrix.of w)ᵀ = 1 := by
      ext a b
      change w a ⬝ᵥ w b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a b
      rw [Matrix.one_apply]
      exact hw a b
    have h3 : (Matrix.of w)ᵀ * (Matrix.of w) = 1 := mul_eq_one_comm.mp h1
    have h2 := congrFun (congrFun h3 i) j
    change ∑ a, w a i * w a j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j at h2
    rwa [Matrix.one_apply] at h2
  refine ⟨u, v, l, hl0, huu, hvv, hMvu, hMu, hcomplete u huu, ?_⟩
  -- the corner of the resolvent `(Mᵀ M + s²)⁻¹`
  have hres : ∀ s : ℝ, ∑ a, v a 0 * v a (Fin.last n) / (μ a + s ^ 2)
      = (h * J) ^ n / bidiagonalDet h J s (n + 1) := by
    intro s
    set x : Fin (n + 1) → ℝ := fun j => (h * J) ^ (j : ℕ) * bidiagonalTail h J s (n - j)
      / bidiagonalDet h J s (n + 1) with hx
    have hGx : (G + (s ^ 2) • 1) *ᵥ x = Pi.single 0 1 := gram_mulVec_solution hh.ne' J s n
    have hcoef : ∀ a, v a ⬝ᵥ x = v a 0 / (μ a + s ^ 2) := by
      intro a
      have hpos : 0 < μ a + s ^ 2 := add_pos_of_pos_of_nonneg (hμ0 a) (sq_nonneg s)
      rw [eq_div_iff hpos.ne']
      have h1 : v a ⬝ᵥ ((G + (s ^ 2) • 1) *ᵥ x) = v a 0 := by
        rw [hGx, dotProduct_single, mul_one]
      have hsym : ((G + (s ^ 2) • 1)ᵀ) = G + (s ^ 2) • 1 := by
        rw [transpose_add, transpose_smul, transpose_one, hG, transpose_mul, transpose_transpose]
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, add_mulVec, smul_mulVec, one_mulVec,
        hGv, ← add_smul, smul_dotProduct, smul_eq_mul, mul_comm] at h1
      exact h1
    have hexp : x (Fin.last n) = ∑ a, (v a ⬝ᵥ x) * v a (Fin.last n) := by
      have h1 : ∀ j, ∑ a, v a (Fin.last n) * v a j = if Fin.last n = j then 1 else 0 :=
        hcomplete v hvv (Fin.last n)
      simp only [dotProduct, sum_mul]
      rw [sum_comm]
      have h2 : ∀ j, ∑ a, v a j * x j * v a (Fin.last n)
          = (if Fin.last n = j then 1 else 0) * x j := fun j => by
        rw [← h1, sum_mul]
        exact sum_congr rfl fun a _ => by ring
      simp only [h2, ite_mul, one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    have hlast : x (Fin.last n) = (h * J) ^ n / bidiagonalDet h J s (n + 1) := by
      simp only [hx, Fin.val_last, Nat.sub_self, bidiagonalTail, mul_one]
    rw [← hlast, hexp]
    refine sum_congr rfl fun a _ => ?_
    rw [hcoef]
    ring
  have hua : ∀ a, u a (Fin.last n) = h * v a (Fin.last n) / l a := by
    intro a
    have h1 : (M *ᵥ v a) (Fin.last n) = h * v a (Fin.last n) := by
      simp only [mulVec, dotProduct, hM, bidiagonal, of_apply, sub_mul, sum_sub_distrib, ite_mul,
        zero_mul, sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_last]
      rw [sum_eq_zero fun b _ => ite_eq_right b.isLt.ne, sub_zero]
    simp only [hu, Pi.smul_apply, smul_eq_mul, h1]
    ring
  have hint : ∀ a, ∫ s in Ioi (0 : ℝ), (μ a + s ^ 2)⁻¹ = π / (2 * l a) := fun a => by
    rw [← integral_Ioi_inv_add_sq (hl0 a), sq, hll]
  have hintg : ∀ a, IntegrableOn (fun s : ℝ => (μ a + s ^ 2)⁻¹) (Ioi 0) := fun a => by
    have := integrable_inv_add_sq (hl0 a)
    rwa [sq, hll] at this
  have hI : (h * J) ^ n * ∫ s in Ioi (0 : ℝ), (bidiagonalDet h J s (n + 1))⁻¹
      = ∑ a, v a 0 * v a (Fin.last n) * (π / (2 * l a)) := by
    rw [← integral_const_mul]
    simp only [← div_eq_mul_inv ((h * J) ^ n), ← hres, ← hint, ← integral_const_mul]
    rw [integral_finsetSum _ fun a _ => ?_]
    · exact sum_congr rfl fun a _ => integral_congr_ae
        (Eventually.of_forall fun s => div_eq_mul_inv _ _)
    · simp only [div_eq_mul_inv]
      exact (hintg a).const_mul _
  have hcorner : polarCorner h J (n + 1)
      = 2 * h / π * ((h * J) ^ n * ∫ s in Ioi (0 : ℝ), (bidiagonalDet h J s (n + 1))⁻¹) := by
    rw [polarCorner, Nat.add_sub_cancel]
    ring
  rw [hcorner, hI, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hua]
  have := (hl0 a).ne'
  field_simp

/-! ### The limit -/

/-- For `h ≥ J` the corner tends to zero. -/
private theorem tendsto_polarCorner_of_le (hJ : 0 < J) (hle : J ≤ h) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 0) := by
  have hh : 0 < h := hJ.trans_le hle
  set F : ℕ → ℝ → ℝ := fun N s => h ^ (N + 1) * J ^ N * (bidiagonalDet h J s (N + 1))⁻¹ with hF
  have hF0 : ∀ N s, 0 ≤ F N s := fun N s => mul_nonneg
    (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg hJ.le _))
    (inv_nonneg.mpr (bidiagonalDet_pos hh.ne' J s _).le)
  have hFle : ∀ N s, F N s ≤ J⁻¹ * (h * J / (h ^ 2 + s ^ 2)) ^ (N + 1) := by
    intro N s
    have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
    have h1 : J⁻¹ * (h * J / (h ^ 2 + s ^ 2)) ^ (N + 1)
        = h ^ (N + 1) * J ^ N * ((h ^ 2 + s ^ 2) ^ (N + 1))⁻¹ := by
      rw [div_pow, mul_pow, pow_succ J]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hpos _) (pow_le_bidiagonalDet h J s _))
      (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg hJ.le _))
  have hq : ∀ s : ℝ, 0 ≤ h * J / (h ^ 2 + s ^ 2) ∧ h * J / (h ^ 2 + s ^ 2) ≤ 1 := by
    intro s
    have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
    refine ⟨div_nonneg (mul_nonneg hh.le hJ.le) hpos.le, (div_le_one hpos).mpr ?_⟩
    have := mul_le_mul_of_nonneg_left hle hh.le
    linear_combination this + sq_nonneg s
  have hlim : Tendsto (fun N => ∫ s in Ioi (0 : ℝ), F N s) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => h * (h ^ 2 + s ^ 2)⁻¹)
      (fun N => ?_) ((integrable_inv_add_sq hh).const_mul h) (fun N => ?_) ?_
    · exact (continuous_const.mul ((continuous_bidiagonalDet h J _).inv₀ fun s =>
        (bidiagonalDet_pos hh.ne' J s _).ne')).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (hF0 N s)]
      refine (hFle N s).trans ?_
      have h1 := pow_le_of_le_one (hq s).1 (hq s).2 (Nat.succ_ne_zero N)
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hJ.le)).trans_eq ?_
      rw [div_eq_mul_inv]
      field_simp
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      have hs0 : (0 : ℝ) < s := hs
      have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
      have hlt : h * J / (h ^ 2 + s ^ 2) < 1 := by
        refine (div_lt_one hpos).mpr ?_
        have := mul_le_mul_of_nonneg_left hle hh.le
        have := pow_pos hs0 2
        linarith
      refine squeeze_zero (fun N => hF0 N s) (fun N => hFle N s) ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hq s).1 hlt).comp
        (tendsto_add_atTop_nat 1)).const_mul J⁻¹
      rwa [mul_zero] at this
  rw [integral_zero] at hlim
  have h2 := hlim.const_mul (2 / π)
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [hF, integral_const_mul, polarCorner, Nat.add_sub_cancel]
  ring

/-- For `h < J` the corner tends to `1 - (h/J)²`. -/
private theorem tendsto_polarCorner_of_lt (hh : 0 < h) (hlt : h < J) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 (1 - (h / J) ^ 2)) := by
  have hJ : 0 < J := hh.trans hlt
  have hJh : 0 < J ^ 2 - h ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt hh.le two_ne_zero)
  -- the roots of the characteristic polynomial of the recurrence
  set r : ℝ → ℝ := fun s => √(((h - J) ^ 2 + s ^ 2) * ((h + J) ^ 2 + s ^ 2)) with hr
  set xp : ℝ → ℝ := fun s => (h ^ 2 + J ^ 2 + s ^ 2 + r s) / 2 with hxp
  set xm : ℝ → ℝ := fun s => (h ^ 2 + J ^ 2 + s ^ 2 - r s) / 2 with hxm
  have hrr : ∀ s, r s ^ 2 = (h ^ 2 + J ^ 2 + s ^ 2) ^ 2 - 4 * (h * J) ^ 2 := by
    intro s
    rw [hr]
    dsimp only
    rw [sq_sqrt (by positivity)]
    ring
  have hrpos : ∀ s, 0 < r s := fun s => by
    have : 0 < (h - J) ^ 2 := by
      have := sub_ne_zero.mpr hlt.ne
      positivity
    refine sqrt_pos.mpr (mul_pos (add_pos_of_pos_of_nonneg this (sq_nonneg s))
      (add_pos_of_pos_of_nonneg (pow_pos (add_pos hh hJ) 2) (sq_nonneg s)))
  have hsum : ∀ s, xp s + xm s = h ^ 2 + J ^ 2 + s ^ 2 := fun s => by
    simp only [hxp, hxm]
    ring
  have hprod : ∀ s, xp s * xm s = (h * J) ^ 2 := fun s => by
    have := hrr s
    simp only [hxp, hxm]
    linear_combination -this / 4
  have hdiff : ∀ s, xp s - xm s = r s := fun s => by
    simp only [hxp, hxm]
    ring
  have hbin : ∀ s n, r s * bidiagonalDet h J s n
      = (xp s - J ^ 2) * xp s ^ n + (J ^ 2 - xm s) * xm s ^ n := by
    intro s
    have hroot : ∀ x : ℝ, x = xp s ∨ x = xm s →
        x ^ 2 = (h ^ 2 + J ^ 2 + s ^ 2) * x - (h * J) ^ 2 := by
      rintro x (rfl | rfl)
      · linear_combination xp s * hsum s - hprod s
      · linear_combination xm s * hsum s - hprod s
    have key : ∀ n, r s * bidiagonalDet h J s n
          = (xp s - J ^ 2) * xp s ^ n + (J ^ 2 - xm s) * xm s ^ n
        ∧ r s * bidiagonalDet h J s (n + 1)
          = (xp s - J ^ 2) * xp s ^ (n + 1) + (J ^ 2 - xm s) * xm s ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp only [bidiagonalDet, zero_add, pow_zero, pow_one, mul_one]
        refine ⟨by linear_combination -(hdiff s), ?_⟩
        linear_combination -(h ^ 2 + s ^ 2) * hdiff s - (xp s - xm s) * hsum s
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [bidiagonalDet]
        have h1 := hroot _ (Or.inl rfl)
        have h2 := hroot _ (Or.inr rfl)
        linear_combination (h ^ 2 + J ^ 2 + s ^ 2) * ih.2 - (h * J) ^ 2 * ih.1
          - (xp s - J ^ 2) * xp s ^ n * h1 - (J ^ 2 - xm s) * xm s ^ n * h2
    exact fun n => (key n).1
  have hr0 : r 0 = J ^ 2 - h ^ 2 := by
    have h1 : ((h - J) ^ 2 + (0 : ℝ) ^ 2) * ((h + J) ^ 2 + 0 ^ 2) = (J ^ 2 - h ^ 2) ^ 2 := by
      ring
    simp only [hr, h1, sqrt_sq hJh.le]
  have hxp0 : xp 0 = J ^ 2 := by
    simp only [hxp, hr0]
    ring
  have hxm0 : xm 0 = h ^ 2 := by
    simp only [hxm, hr0]
    ring
  have hrmono : ∀ s, J ^ 2 - h ^ 2 + s ^ 2 ≤ r s := by
    intro s
    refine (sq_le_sq₀ (add_nonneg hJh.le (sq_nonneg s)) (hrpos s).le).mp ?_
    rw [hrr]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg h)) (sq_nonneg s)
    linear_combination this
  have hxpJ : ∀ s, J ^ 2 + s ^ 2 ≤ xp s := fun s => by
    have := hrmono s
    simp only [hxp]
    linarith
  have hxpJ' : ∀ s, J ^ 2 ≤ xp s := fun s => (le_add_of_nonneg_right (sq_nonneg s)).trans (hxpJ s)
  have hxmh : ∀ s, xm s ≤ h ^ 2 := fun s => by
    have := hrmono s
    simp only [hxm]
    linarith
  have hxp_pos : ∀ s, 0 < xp s := fun s => (pow_pos hJ 2).trans_le (hxpJ' s)
  have hxm_pos : ∀ s, 0 < xm s := fun s => by
    have h1 : 0 < xp s * xm s := by
      rw [hprod]
      exact pow_pos (mul_pos hh hJ) 2
    exact pos_of_mul_pos_right h1 (hxp_pos s).le
  have hxph : ∀ s, 0 < xp s - h ^ 2 := fun s => by
    have := hxpJ' s
    linarith
  -- `x₊ - J² = s² x₊ / (x₊ - h²)`
  have hgap : ∀ s, (xp s - J ^ 2) * (xp s - h ^ 2) = s ^ 2 * xp s := fun s => by
    linear_combination xp s * hsum s - hprod s
  set κ : ℕ → ℝ := fun N => h ^ (N + 1) / J ^ N with hκ
  have hκ0 : ∀ N, 0 < κ N := fun N => div_pos (pow_pos hh _) (pow_pos hJ _)
  set F : ℕ → ℝ → ℝ := fun N t => h ^ (2 * (N + 1)) / bidiagonalDet h J (κ N * t) (N + 1) with hF
  have hchange : ∀ N, polarCorner h J (N + 1) = 2 / π * ∫ t in Ioi (0 : ℝ), F N t := by
    intro N
    have h1 := integral_comp_mul_left_Ioi (fun s => (bidiagonalDet h J s (N + 1))⁻¹) 0 (hκ0 N)
    rw [mul_zero, smul_eq_mul] at h1
    simp only [hF, div_eq_mul_inv (h ^ (2 * (N + 1))), integral_const_mul, h1, polarCorner,
      Nat.add_sub_cancel]
    have e : h ^ (2 * (N + 1)) * (κ N)⁻¹ = h ^ (N + 1) * J ^ N := by
      rw [hκ, two_mul, pow_add]
      have := (pow_pos hh (N + 1)).ne'
      field_simp
    linear_combination -(2 / π * ∫ s in Ioi (0 : ℝ), (bidiagonalDet h J s (N + 1))⁻¹) * e
  have hDpos : ∀ N s, 0 < bidiagonalDet h J s N := fun N s => bidiagonalDet_pos hh.ne' J s N
  have hDge : ∀ N s, h ^ (2 * (N + 1)) ≤ bidiagonalDet h J s (N + 1) := fun N s => by
    refine le_trans ?_ (pow_le_bidiagonalDet h J s (N + 1))
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg h) (le_add_of_nonneg_right (sq_nonneg s)) _
  have hDge' : ∀ N t, t ^ 2 * h ^ (2 * (N + 1)) ≤ bidiagonalDet h J (κ N * t) (N + 1) := by
    intro N t
    set s := κ N * t with hs
    have h1 : s ^ 2 * xp s ^ N ≤ bidiagonalDet h J s (N + 1) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos (hrpos s) (hxph s))
      have h2 : 0 ≤ (J ^ 2 - xm s) * xm s ^ (N + 1) * (xp s - h ^ 2) := by
        refine mul_nonneg (mul_nonneg (sub_nonneg.mpr ?_) (pow_nonneg (hxm_pos s).le _))
          (hxph s).le
        exact (hxmh s).trans (pow_le_pow_left₀ hh.le hlt.le 2)
      have h3 : r s * (xp s - h ^ 2) ≤ xp s * xp s := by
        refine mul_le_mul ?_ (sub_le_self _ (sq_nonneg h)) (hxph s).le (hxp_pos s).le
        rw [← hdiff]
        exact sub_le_self _ (hxm_pos s).le
      have h4 := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (sq_nonneg s) (pow_nonneg (hxp_pos s).le N))
      have h5 : r s * (xp s - h ^ 2) * bidiagonalDet h J s (N + 1)
          = s ^ 2 * xp s * xp s ^ (N + 1)
            + (J ^ 2 - xm s) * xm s ^ (N + 1) * (xp s - h ^ 2) := by
        linear_combination (xp s - h ^ 2) * hbin s (N + 1) + xp s ^ (N + 1) * hgap s
      rw [h5, pow_succ (xp s) N]
      rw [pow_succ (xp s) N] at h5
      linear_combination h4 + h2
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg J) (hxpJ' s) N) (sq_nonneg s)).trans h1)
    rw [hs, hκ, ← pow_mul, two_mul, pow_add, two_mul, pow_add]
    have := (pow_pos hJ N).ne'
    field_simp
    ring
  have hlim : Tendsto (fun N => ∫ t in Ioi (0 : ℝ), F N t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (1 - (h / J) ^ 2) ^ 2
        * ((1 - (h / J) ^ 2) ^ 2 + t ^ 2)⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => 2 * (1 ^ 2 + t ^ 2)⁻¹)
      (fun N => ?_) ((integrable_inv_add_sq one_pos).const_mul 2) (fun N => ?_) ?_
    · exact (continuous_const.div ((continuous_bidiagonalDet h J _).comp
        (continuous_const.mul continuous_id)) fun t => (hDpos _ _).ne').aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have hD := hDpos (N + 1) (κ N * t)
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hh.le _) hD.le), one_pow,
        ← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
      have h1 := hDge N (κ N * t)
      have h2 := hDge' N t
      linear_combination h1 + h2
    · refine Eventually.of_forall fun t => ?_
      have hκlim : Tendsto κ atTop (𝓝 0) := by
        have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hh.le hJ.le)
          ((div_lt_one hJ).mpr hlt)).const_mul h)
        rw [mul_zero] at h1
        refine h1.congr fun N => ?_
        simp only [hκ]
        rw [div_pow, pow_succ']
        ring
      set s : ℕ → ℝ := fun N => κ N * t with hs
      have hslim : Tendsto s atTop (𝓝 0) := by
        have := hκlim.mul_const t
        rwa [zero_mul] at this
      have hrc : Continuous r := by
        rw [hr]
        fun_prop
      have hxpc : Continuous xp := by
        rw [hxp]
        fun_prop
      have hxmc : Continuous xm := by
        rw [hxm]
        fun_prop
      have hxplim : Tendsto (fun N => xp (s N)) atTop (𝓝 (J ^ 2)) :=
        hxp0 ▸ (hxpc.tendsto 0).comp hslim
      have hxmlim : Tendsto (fun N => xm (s N)) atTop (𝓝 (h ^ 2)) :=
        hxm0 ▸ (hxmc.tendsto 0).comp hslim
      have hrlim : Tendsto (fun N => r (s N)) atTop (𝓝 (J ^ 2 - h ^ 2)) :=
        hr0 ▸ (hrc.tendsto 0).comp hslim
      -- `(x₊ / J²)^N → 1` because `N s_N² → 0`
      have hNs : Tendsto (fun N : ℕ => (N + 1 : ℕ) * s N ^ 2) atTop (𝓝 0) := by
        have h1 := ((tendsto_self_mul_const_pow_of_lt_one (r := (h / J) ^ 2) (sq_nonneg _)
          (pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt)
            two_ne_zero)).comp (tendsto_add_atTop_nat 1)).const_mul (J ^ 2 * t ^ 2)
        rw [mul_zero] at h1
        refine h1.congr fun N => ?_
        have e : s N ^ 2 = J ^ 2 * t ^ 2 * ((h / J) ^ 2) ^ (N + 1) := by
          have e' : s N = J * t * (h / J) ^ (N + 1) := by
            simp only [hs, hκ]
            rw [div_pow, pow_succ J]
            have := (pow_pos hJ N).ne'
            field_simp
          rw [e', ← pow_mul, mul_comm 2, pow_mul]
          ring
        rw [Function.comp_apply, e]
        ring
      have hpow : Tendsto (fun N => (xp (s N) / J ^ 2) ^ (N + 1)) atTop (𝓝 1) := by
        have hy : Tendsto (fun N : ℕ => (N + 1 : ℕ) * ((xp (s N) - J ^ 2) / J ^ 2))
            atTop (𝓝 0) := by
          have h1 := hNs.mul (hxplim.div ((hxplim.sub_const (h ^ 2)).mul_const (J ^ 2))
            (mul_ne_zero hJh.ne' (pow_ne_zero 2 hJ.ne')))
          rw [zero_mul] at h1
          refine h1.congr fun N => ?_
          have e : xp (s N) - J ^ 2 = s N ^ 2 * xp (s N) / (xp (s N) - h ^ 2) := by
            rw [eq_div_iff (hxph _).ne']
            exact hgap _
          rw [Pi.div_apply, e, div_mul_eq_div_div]
          ring
        have hexp := (Real.continuous_exp.tendsto 0).comp hy
        rw [exp_zero] at hexp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
          (fun N => ?_) fun N => ?_
        · exact one_le_pow₀ ((one_le_div (pow_pos hJ 2)).mpr (hxpJ' _))
        · rw [Function.comp_apply, exp_natCast_mul]
          refine pow_le_pow_left₀ (div_nonneg (hxp_pos _).le (sq_nonneg J)) ?_ _
          have e : xp (s N) / J ^ 2 = (xp (s N) - J ^ 2) / J ^ 2 + 1 := by
            have := (pow_pos hJ 2).ne'
            field_simp
            ring
          rw [e]
          exact add_one_le_exp _
      have hD : ∀ N, bidiagonalDet h J (s N) (N + 1) / h ^ (2 * (N + 1))
          = (t ^ 2 * J ^ 2 * xp (s N) / ((xp (s N) - h ^ 2) * r (s N)))
              * (xp (s N) / J ^ 2) ^ (N + 1)
            + (J ^ 2 - xm (s N)) / r (s N) * ((xp (s N) / J ^ 2) ^ (N + 1))⁻¹ := by
        intro N
        have h1 := hbin (s N) (N + 1)
        have hg : xp (s N) - J ^ 2 = s N ^ 2 * xp (s N) / (xp (s N) - h ^ 2) := by
          rw [eq_div_iff (hxph _).ne']
          exact hgap _
        have hxm' : xm (s N) = (h * J) ^ 2 / xp (s N) := by
          rw [eq_div_iff (hxp_pos _).ne', mul_comm]
          exact hprod _
        have h2 : bidiagonalDet h J (s N) (N + 1)
            = ((xp (s N) - J ^ 2) * xp (s N) ^ (N + 1)
              + (J ^ 2 - xm (s N)) * xm (s N) ^ (N + 1)) / r (s N) := by
          rw [← h1, mul_div_cancel_left₀ _ (hrpos _).ne']
        have h3 : xm (s N) ^ (N + 1)
            = h ^ (2 * (N + 1)) * ((xp (s N) / J ^ 2) ^ (N + 1))⁻¹ := by
          rw [pow_mul, ← inv_pow, ← mul_pow, inv_div, hxm']
          congr 1
          ring
        have h4 : s N ^ 2 = h ^ (2 * (N + 1)) * (t ^ 2 * J ^ 2 / (J ^ 2) ^ (N + 1)) := by
          simp only [hs, hκ]
          have := (pow_pos hJ N).ne'
          rw [show (h ^ (2 * (N + 1))) = (h ^ (N + 1)) ^ 2 by rw [← pow_mul, mul_comm],
            pow_succ (J ^ 2), ← pow_mul J 2 N, mul_comm 2 N, pow_mul J N 2]
          field_simp
        have h5 : h ^ (2 * (N + 1)) ≠ 0 := (pow_pos hh _).ne'
        rw [h2, hg, h3, h4, div_pow (xp (s N))]
        have := (hrpos (s N)).ne'
        have := (hxph (s N)).ne'
        have := (pow_pos (hxp_pos (s N)) (N + 1)).ne'
        have := (pow_pos (pow_pos hJ 2) (N + 1)).ne'
        field_simp
      have h1 : Tendsto (fun N => bidiagonalDet h J (s N) (N + 1) / h ^ (2 * (N + 1))) atTop
          (𝓝 ((t ^ 2 * J ^ 2 * J ^ 2 / ((J ^ 2 - h ^ 2) * (J ^ 2 - h ^ 2))) * 1
            + (J ^ 2 - h ^ 2) / (J ^ 2 - h ^ 2) * (1 : ℝ)⁻¹)) := by
        simp only [hD]
        refine (((hxplim.const_mul (t ^ 2 * J ^ 2)).div
          ((hxplim.sub_const (h ^ 2)).mul hrlim) (mul_ne_zero hJh.ne' hJh.ne')).mul hpow).add
          ?_
        exact ((hxmlim.const_sub (J ^ 2)).div hrlim hJh.ne').mul (hpow.inv₀ one_ne_zero)
      have hρ : 0 < 1 - (h / J) ^ 2 := by
        rw [sub_pos]
        exact pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
      have hval : (t ^ 2 * J ^ 2 * J ^ 2 / ((J ^ 2 - h ^ 2) * (J ^ 2 - h ^ 2))) * 1
            + (J ^ 2 - h ^ 2) / (J ^ 2 - h ^ 2) * (1 : ℝ)⁻¹
          = ((1 - (h / J) ^ 2) ^ 2 * ((1 - (h / J) ^ 2) ^ 2 + t ^ 2)⁻¹)⁻¹ := by
        rw [inv_one, mul_one, mul_one, div_self hJh.ne', mul_inv, inv_inv]
        have := hρ.ne'
        have e : J ^ 2 - h ^ 2 = J ^ 2 * (1 - (h / J) ^ 2) := by
          have := hJ.ne'
          field_simp
        rw [e]
        have := hJ.ne'
        field_simp
        ring
      rw [hval] at h1
      have h2 := h1.inv₀ (inv_ne_zero (mul_pos (pow_pos hρ 2)
        (inv_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hρ 2) (sq_nonneg t)))).ne')
      rw [inv_inv] at h2
      refine h2.congr fun N => ?_
      rw [inv_div]
  have hρ : 0 < 1 - (h / J) ^ 2 := by
    rw [sub_pos]
    exact pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
  rw [integral_const_mul, integral_Ioi_inv_add_sq hρ] at hlim
  have h2 := hlim.const_mul (2 / π)
  have e : 2 / π * ((1 - (h / J) ^ 2) ^ 2 * (π / (2 * (1 - (h / J) ^ 2)))) = 1 - (h / J) ^ 2 := by
    have := hρ.ne'
    have := pi_ne_zero
    field_simp
  rw [e] at h2
  exact h2.congr fun N => (hchange N).symm

/-- **The corner of the polar factor** tends to `max (1 - (h/J)²) 0`. -/
theorem tendsto_polarCorner (hh : 0 < h) (hJ : 0 < J) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 (max (1 - (h / J) ^ 2) 0)) := by
  rcases lt_or_ge h J with hlt | hle
  · have h1 : (h / J) ^ 2 < 1 :=
      pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
    rw [max_eq_left (sub_nonneg.mpr h1.le)]
    exact tendsto_polarCorner_of_lt hh hlt
  · have h1 : 1 ≤ (h / J) ^ 2 := one_le_pow₀ ((one_le_div hJ).mpr hle)
    rw [max_eq_right (sub_nonpos.mpr h1)]
    exact tendsto_polarCorner_of_le hJ hle

end PhysicsMath.Mathematics
