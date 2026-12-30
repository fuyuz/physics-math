module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.RealSymmetricSpectrum
public import PhysicsMath.Mathematics.TracePower

/-!
# Weighted traces of powers of a positive symmetric matrix

For a symmetric matrix `A` with positive entries and positive eigenvector `v` the weighted trace
`tr (diag f A^(2m)) / tr A^(2m)` tends to `∑ f v² / ∑ v²`. Pure mathematics; no physical
assumption is used.

## Main results
- `sum_cycles_weighted`: `∑_c f(c₀) ∏_t A(c_t, c_(t+1)) = ∑_x f x (A^M) x x`
- `pow_apply_eq_sum_eigenvectorBasis`: powers of a symmetric matrix in its eigenvectors
- `abs_le_of_mulVec_eq_smul_of_pos`, `exists_smul_of_mulVec_eq_smul_of_pos`: the eigenvalue of a
  positive eigenvector is the largest one, and simple
- `tendsto_weighted_trace_pow`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Filter
open scoped Topology

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A cycle sum with a weight at time zero is a weighted trace of a power. -/
theorem sum_cycles_weighted {R : Type*} [CommSemiring R] (A : Matrix m m R) (f : m → R) (M : ℕ)
    [NeZero M] :
    ∑ c : Fin M → m, f (c 0) * ∏ t : Fin M, A (c t) (c (t + 1))
      = ∑ x, f x * (A ^ M) x x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ_apply_eq_sum_paths, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Fin.consEquiv_apply, Fin.cons_zero]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  congr 1
  induction t using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
  | cast s => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

/-- The entries of a power of a real symmetric matrix in an orthonormal basis of eigenvectors. -/
theorem pow_apply_eq_sum_eigenvectorBasis {A : Matrix m m ℝ} (hH : A.IsHermitian) (k : ℕ)
    (x y : m) :
    (A ^ k) x y
      = ∑ i, hH.eigenvalues i ^ k * (hH.eigenvectorBasis i x * hH.eigenvectorBasis i y) := by
  conv_lhs => rw [hH.spectral_theorem, ← map_pow, diagonal_pow]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, IsHermitian.eigenvectorUnitary_apply,
    IsHermitian.eigenvectorUnitary_apply]
  simp only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_trivial]
  ring

omit [DecidableEq m] in
/-- A symmetric matrix with nonnegative entries and a positive eigenvector has no eigenvalue of
larger absolute value than that of the positive eigenvector. -/
theorem abs_le_of_mulVec_eq_smul_of_pos {B : Matrix m m ℝ} (hB : B.IsSymm)
    (hpos : ∀ x y, 0 ≤ B x y) {β ν : ℝ} {v u : m → ℝ} (hv : ∀ x, 0 < v x) (hBv : B *ᵥ v = β • v)
    (hu : u ≠ 0) (hBu : B *ᵥ u = ν • u) : |ν| ≤ β := by
  have h1 : ∀ x, |ν| * |u x| ≤ (B *ᵥ fun y => |u y|) x := fun x => by
    rw [← abs_mul, ← smul_eq_mul ν, ← Pi.smul_apply, ← hBu]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hpos x y)]
  have h2 : v ⬝ᵥ (B *ᵥ fun y => |u y|) = β * (v ⬝ᵥ fun y => |u y|) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, hBv, smul_dotProduct, smul_eq_mul]
  have h3 : 0 < v ⬝ᵥ fun y => |u y| := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
    exact sum_pos' (fun y _ => mul_nonneg (hv y).le (abs_nonneg _))
      ⟨x, Finset.mem_univ x, mul_pos (hv x) (abs_pos.2 hx)⟩
  have h4 : |ν| * (v ⬝ᵥ fun y => |u y|) ≤ v ⬝ᵥ (B *ᵥ fun y => |u y|) := by
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hv x).le
  exact le_of_mul_le_mul_right (h4.trans_eq h2) h3

omit [DecidableEq m] in
/-- The eigenvalue of a positive eigenvector of a matrix with positive entries is simple. -/
theorem exists_smul_of_mulVec_eq_smul_of_pos {B : Matrix m m ℝ} (hpos : ∀ x y, 0 < B x y)
    {β : ℝ} {v u : m → ℝ} (hv : ∀ x, 0 < v x) (hBv : B *ᵥ v = β • v) (hBu : B *ᵥ u = β • u) :
    ∃ c : ℝ, u = c • v := by
  cases isEmpty_or_nonempty m
  · exact ⟨0, Subsingleton.elim _ _⟩
  -- subtract the largest multiple of `v` that leaves a nonnegative vector
  obtain ⟨x₀, _, h⟩ := univ.exists_min_image (fun x => u x / v x) univ_nonempty
  set t := u x₀ / v x₀ with ht
  set w := u - t • v with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y =>
    sub_nonneg.2 ((le_div_iff₀ (hv y)).1 (h y (Finset.mem_univ y)))
  have hwx : w x₀ = 0 := by
    rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht, div_mul_cancel₀ _ (hv x₀).ne',
      sub_self]
  have hBw : B *ᵥ w = β • w := by
    rw [hw, mulVec_sub, mulVec_smul, hBv, hBu, smul_sub, smul_comm]
  have h1 : ∑ y, B x₀ y * w y = 0 := by
    have := congrFun hBw x₀
    rwa [Pi.smul_apply, hwx, smul_zero] at this
  refine ⟨t, sub_eq_zero.1 (funext fun y => ?_)⟩
  have := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hpos x₀ y).le (hw0 y)).1 h1 y
    (Finset.mem_univ y)
  exact (mul_eq_zero.1 this).resolve_left (hpos x₀ y).ne'

/-- **The weighted traces of the even powers of a positive symmetric matrix** tend to the
expectation value in the positive eigenvector. -/
theorem tendsto_weighted_trace_pow [Nonempty m] {A : Matrix m m ℝ} (hA : A.IsSymm)
    (hpos : ∀ x y, 0 < A x y) {μ : ℝ} {v : m → ℝ} (hv : ∀ x, 0 < v x) (hAv : A *ᵥ v = μ • v)
    (f : m → ℝ) :
    Tendsto (fun n => (∑ x, f x * (A ^ (2 * n)) x x) / ∑ x, (A ^ (2 * n)) x x) atTop
      (𝓝 ((∑ x, f x * v x ^ 2) / ∑ x, v x ^ 2)) := by
  have hH : A.IsHermitian := isHermitian_of_isSymm hA
  set e : m → m → ℝ := fun i => ⇑(hH.eigenvectorBasis i) with he
  set l := hH.eigenvalues with hl
  have heig : ∀ i, A *ᵥ e i = l i • e i := fun i => hH.mulVec_eigenvectorBasis i
  have horth : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have h1 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    exact h1
  have hentry : ∀ (k : ℕ) (x), (A ^ k) x x = ∑ i, l i ^ k * e i x ^ 2 := by
    intro k x
    simp only [pow_apply_eq_sum_eigenvectorBasis hH, ← sq, he, hl]
  -- `v` is not orthogonal to every eigenvector
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, e i₀ ⬝ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨x⟩ := ‹Nonempty m›
    refine (hv x).ne' ?_
    have h1 : v x = ∑ i, (e i ⬝ᵥ v) * e i x := by
      have h2 := congrFun (one_mulVec v) x
      rw [← pow_zero A] at h2
      simp only [mulVec, dotProduct, pow_apply_eq_sum_eigenvectorBasis hH, pow_zero, one_mul,
        sum_mul] at h2 ⊢
      rw [← h2, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by
        simp only [he]
        ring
    rw [h1]
    exact sum_eq_zero fun i _ => by rw [h i, zero_mul]
  have hl₀ : l i₀ = μ := by
    have h : e i₀ ⬝ᵥ (A *ᵥ v) = (A *ᵥ e i₀) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
    rw [hAv, heig, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
    exact (mul_right_cancel₀ hi₀ h).symm
  have hμ : 0 < μ := by
    obtain ⟨x⟩ := ‹Nonempty m›
    have h1 : 0 < (A *ᵥ v) x := sum_pos (fun y _ => mul_pos (hpos x y) (hv y)) univ_nonempty
    rw [hAv, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hv x).le
  have hle : ∀ i, l i ^ 2 ≤ μ ^ 2 := by
    intro i
    have h0 : e i ≠ 0 := fun h => by
      have := horth i i
      rw [ite_eq_left rfl, h, zero_dotProduct] at this
      exact zero_ne_one this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le_of_mulVec_eq_smul_of_pos hA (fun x y => (hpos x y).le) hv hAv h0 (heig i)) 2
  -- the eigenvectors with `λ² = μ²` are multiples of `v`, by positivity of `A²`
  have hmul : ∀ i, l i ^ 2 = μ ^ 2 → ∃ c : ℝ, e i = c • v := fun i hi => by
    refine exists_smul_of_mulVec_eq_smul_of_pos (B := A * A) (β := μ ^ 2)
      (fun x y => sum_pos (fun z _ => mul_pos (hpos x z) (hpos z y)) univ_nonempty) hv ?_ ?_
    · rw [← mulVec_mulVec, hAv, mulVec_smul, hAv, smul_smul, sq]
    · rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, ← sq, hi]
  obtain ⟨c, hc⟩ := hmul i₀ (by rw [hl₀])
  have hcv : c ^ 2 * (v ⬝ᵥ v) = 1 := by
    have := horth i₀ i₀
    rwa [ite_eq_left rfl, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq] at this
  have honly : ∀ i, l i ^ 2 = μ ^ 2 → i = i₀ := by
    intro i hi
    obtain ⟨d, hd⟩ := hmul i hi
    by_contra hne
    have h1 := horth i i₀
    rw [ite_eq_right hne, hd, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 := horth i i
    rw [ite_eq_left rfl, hd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    have h3 : (1 : ℝ) = 0 := by
      linear_combination -(c ^ 2 * (v ⬝ᵥ v)) * h2 - hcv + d * c * (v ⬝ᵥ v) * h1
    exact one_ne_zero h3
  have hratio : ∀ i, Tendsto (fun n => ((l i ^ 2) / μ ^ 2) ^ n) atTop
      (𝓝 (if i = i₀ then 1 else 0)) := by
    intro i
    split_ifs with hi
    · rw [hi, hl₀, div_self (pow_pos hμ 2).ne']
      simp only [one_pow]
      exact tendsto_const_nhds
    · refine tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
      exact (div_lt_one (pow_pos hμ 2)).mpr (lt_of_le_of_ne (hle i) fun h => hi (honly i h))
  have hlim : ∀ g : m → ℝ, Tendsto (fun n => (∑ x, g x * (A ^ (2 * n)) x x) / (μ ^ 2) ^ n) atTop
      (𝓝 (∑ x, g x * e i₀ x ^ 2)) := by
    intro g
    have h1 : Tendsto (fun n => ∑ x, g x * ∑ i, ((l i ^ 2) / μ ^ 2) ^ n * e i x ^ 2) atTop
        (𝓝 (∑ x, g x * ∑ i, (if i = i₀ then 1 else 0) * e i x ^ 2)) :=
      tendsto_finsetSum _ fun x _ => (tendsto_finsetSum _ fun i _ =>
        (hratio i).mul_const _).const_mul _
    have h2 : ∑ x, g x * ∑ i, (if i = i₀ then (1 : ℝ) else 0) * e i x ^ 2
        = ∑ x, g x * e i₀ x ^ 2 := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h2] at h1
    refine h1.congr fun n => ?_
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hentry, mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, ← pow_mul (l i), div_mul_eq_mul_div]
  have hnorm : ∑ x, e i₀ x ^ 2 = 1 := by
    have := horth i₀ i₀
    rw [ite_eq_left rfl] at this
    simpa only [dotProduct, ← sq] using this
  have h1 := hlim fun _ => 1
  simp only [one_mul, hnorm] at h1
  have h2 := (hlim f).div h1 one_ne_zero
  rw [div_one] at h2
  have hval : (∑ x, f x * v x ^ 2) / ∑ x, v x ^ 2 = ∑ x, f x * e i₀ x ^ 2 := by
    have hvv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp only [dotProduct, sq]
    have h0 : (∑ x, v x ^ 2) ≠ 0 := fun h => by
      rw [hvv, h, mul_zero] at hcv
      exact zero_ne_one hcv
    simp only [hc, Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (f _), ← mul_sum]
    rw [div_eq_iff h0, mul_right_comm, ← hvv, hcv, one_mul]
  rw [hval]
  refine h2.congr fun n => ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero n (pow_ne_zero 2 hμ.ne'))]

end PhysicsMath.Mathematics
