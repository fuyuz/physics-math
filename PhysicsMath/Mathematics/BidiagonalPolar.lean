module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The orthogonal polar factor of a bidiagonal matrix

Let `M` be the `N × N` matrix with `h` on the diagonal and `-J` above it, `h > 0`, and
`U = M (Mᵀ M)^(-1/2) = ∑ u_n v_nᵀ` its orthogonal polar factor, where `M v_n = λ_n u_n` is the
singular value decomposition. The corner element of `U` is
`U_(N-1, 0) = (2/π) h^N J^(N-1) ∫₀^∞ ds / D_N(s)` with `D_N(s) = det (Mᵀ M + s²)`, which obeys a
linear recurrence. Pure mathematics; no physical assumption is used.

## Main definitions
- `bidiagonal h J N`, `bidiagonalDet h J s N`: `D_N(s)`
- `polarCorner h J N`

## Main results
- `exists_singular_pairs_bidiagonal`: the singular value decomposition and the corner of `U`
- `pow_le_bidiagonalDet`, `polarCorner_pos`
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

theorem bidiagonalDet_pos (hh : h ≠ 0) (J s : ℝ) (n : ℕ) : 0 < bidiagonalDet h J s n :=
  lt_of_lt_of_le (pow_pos (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg s)) n)
    (pow_le_bidiagonalDet h J s n)

theorem continuous_bidiagonalDet (h J : ℝ) : ∀ n : ℕ,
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

theorem integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (a ^ 2 + s ^ 2)⁻¹) (Ioi 0) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a ^ 2)⁻¹
  refine (h.congr (Eventually.of_forall fun s => ?_)).integrableOn
  have : a ^ 2 + s ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg s)).ne'
  field_simp

theorem integral_Ioi_inv_add_sq {a : ℝ} (ha : 0 < a) :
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
    rw [ite_eq_right hk0, Pi.single_eq_of_ne hk',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
    obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    have hym : y m = (h * J) ^ m * bidiagonalTail h J s (n - m) / D :=
      ite_eq_left (by omega)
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

end PhysicsMath.Mathematics
