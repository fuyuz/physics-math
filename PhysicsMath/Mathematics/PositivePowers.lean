module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.PerronGroundState
public import PhysicsMath.Mathematics.RealSymmetricSpectrum
public import PhysicsMath.Mathematics.TracePower

/-!
# Weighted traces of powers of a positive symmetric matrix

For a symmetric matrix `A` with positive entries and positive eigenvector `v` the weighted trace
`tr (diag f A^(2m)) / tr A^(2m)` tends to `∑ f v² / ∑ v²`. Pure mathematics; no physical
assumption is used.

## Main results
- `sum_cycles_weighted`: `∑_c f(c₀) ∏_t A(c_t, c_(t+1)) = ∑_x f x (A^M) x x`
- `tendsto_weighted_trace_pow`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Filter PerronFrobenius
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
  have hcomp : ∀ x y, ∑ i, e i x * e i y = if x = y then 1 else 0 := by
    intro x y
    have h1 : (Matrix.of e) * (Matrix.of e)ᵀ = 1 := by
      ext a b
      change e a ⬝ᵥ e b = (1 : Matrix m m ℝ) a b
      rw [Matrix.one_apply]
      exact horth a b
    have h3 : (Matrix.of e)ᵀ * (Matrix.of e) = 1 := mul_eq_one_comm.mp h1
    have h2 := congrFun (congrFun h3 x) y
    change ∑ i, e i x * e i y = (1 : Matrix m m ℝ) x y at h2
    rwa [Matrix.one_apply] at h2
  have hpow : ∀ (k : ℕ) (i), (A ^ k) *ᵥ e i = l i ^ k • e i := by
    intro k i
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, heig, mulVec_smul, ih, smul_smul, pow_succ']
  have hentry : ∀ (k : ℕ) (x), (A ^ k) x x = ∑ i, l i ^ k * e i x ^ 2 := by
    intro k x
    have h1 : (Pi.single x 1 : m → ℝ) = ∑ i, e i x • e i := by
      funext y
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hcomp, Pi.single_apply, eq_comm]
    have h2 := congrFun (congrArg ((A ^ k) *ᵥ ·) h1) x
    rw [mulVec_single_one, mulVec_sum, Finset.sum_apply] at h2
    refine h2.trans (sum_congr rfl fun i _ => ?_)
    rw [mulVec_smul, hpow, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  -- the square of `A` has a simple largest eigenvalue
  set B := A * A with hB
  have hBs : B.IsSymm := by
    rw [hB, IsSymm, transpose_mul, hA.eq]
  have hBpos : ∀ x y, 0 < B x y := fun x y =>
    sum_pos (fun z _ => mul_pos (hpos x z) (hpos z y)) univ_nonempty
  have hIrr : IsIrreducibleMetzler (-(-B)) := by
    rw [neg_neg]
    refine ⟨fun x y _ => (hBpos x y).le, fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact .refl
    · exact .single ⟨hxy, hBpos x y⟩
  obtain ⟨E, w, hw, hBw, hsemi, huniq⟩ := exists_pos_eigenvector_smallest hBs.neg hIrr
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨x⟩ := ‹Nonempty m›
    exact (hv x).ne' (congrFun h x)
  have hBv : B *ᵥ v = μ ^ 2 • v := by
    rw [hB, ← mulVec_mulVec, hAv, mulVec_smul, hAv, smul_smul, sq]
  have hE : E = -μ ^ 2 := by
    have h1 : w ⬝ᵥ ((-B) *ᵥ v) = ((-B) *ᵥ w) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hBs.neg.eq]
    rw [hBw, neg_mulVec, hBv, dotProduct_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← neg_mul] at h1
    have hwv : 0 < w ⬝ᵥ v := sum_pos (fun x _ => mul_pos (hw x) (hv x)) univ_nonempty
    exact (mul_right_cancel₀ hwv.ne' h1).symm
  have hBe : ∀ i, B *ᵥ e i = l i ^ 2 • e i := fun i => by
    rw [hB, ← sq, hpow]
  have hreal : ∀ u : m → ℝ, B *ᵥ u = μ ^ 2 • u → ∃ c : ℝ, u = c • w := by
    intro u hu
    obtain ⟨c, hc⟩ := huniq (fun x => (u x : ℂ)) (by
      funext x
      have h1 := (RingHom.map_mulVec Complex.ofRealHom (-B) u x).symm
      rw [neg_mulVec, hu, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul] at h1
      refine h1.trans ?_
      rw [hE, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, neg_mul]
      rfl)
    refine ⟨c.re, funext fun x => ?_⟩
    have := congrArg Complex.re (congrFun hc x)
    rwa [Complex.ofReal_re, Pi.smul_apply, smul_eq_mul, Complex.re_mul_ofReal] at this
  have hle : ∀ i, l i ^ 2 ≤ μ ^ 2 := by
    intro i
    have h1 := (RingHom.map_mulVec Complex.ofRealHom (-B) (e i))
    have h2 := hsemi.re_dotProduct_nonneg (fun x => (e i x : ℂ))
    have h3 : (-B).map Complex.ofReal *ᵥ (fun x => (e i x : ℂ))
        = fun x => ((-(l i ^ 2) * e i x : ℝ) : ℂ) := by
      funext x
      refine (h1 x).symm.trans ?_
      rw [neg_mulVec, hBe, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
      rfl
    have h4 : star (fun x => (e i x : ℂ)) ⬝ᵥ (fun x => ((-(l i ^ 2) * e i x : ℝ) : ℂ))
        - (E : ℂ) * (star (fun x => (e i x : ℂ)) ⬝ᵥ fun x => (e i x : ℂ))
        = ((μ ^ 2 - l i ^ 2 : ℝ) : ℂ) := by
      have h5 : ∀ c : ℝ, star (fun x => (e i x : ℂ)) ⬝ᵥ (fun x => ((c * e i x : ℝ) : ℂ))
          = (c : ℂ) := by
        intro c
        have h6 : ∑ x, e i x * (c * e i x) = c := by
          simp only [mul_left_comm (e i _) c, ← mul_sum]
          rw [show ∑ x, e i x * e i x = e i ⬝ᵥ e i from rfl, horth, ite_eq_left rfl, mul_one]
        conv_rhs => rw [← h6]
        rw [dotProduct, Complex.ofReal_sum]
        exact sum_congr rfl fun x _ => by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have h7 := h5 1
      simp only [one_mul] at h7
      rw [h5, h7, hE]
      push_cast
      ring
    rw [sub_mulVec, smul_mulVec, one_mulVec, h3, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      h4] at h2
    have h8 : 0 ≤ μ ^ 2 - l i ^ 2 := h2
    linarith
  have hμ : 0 < μ := by
    obtain ⟨x⟩ := ‹Nonempty m›
    have h1 : 0 < (A *ᵥ v) x := sum_pos (fun y _ => mul_pos (hpos x y) (hv y)) univ_nonempty
    rw [hAv, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hv x).le
  -- exactly one eigenvector of the basis belongs to it
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, l i₀ ^ 2 = μ ^ 2 := by
    by_contra hne
    rw [not_exists] at hne
    have h1 : ∀ i, e i ⬝ᵥ v = 0 := by
      intro i
      have h2 : e i ⬝ᵥ (B *ᵥ v) = (B *ᵥ e i) ⬝ᵥ v := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hBs.eq]
      rw [hBv, hBe, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
      by_contra h0
      exact hne i (mul_right_cancel₀ h0 h2).symm
    refine hv0 (funext fun x => ?_)
    have h3 : v x = ∑ i, (e i ⬝ᵥ v) * e i x := by
      simp only [dotProduct, sum_mul]
      rw [sum_comm]
      have h4 : ∀ y, ∑ i, e i y * v y * e i x = (if x = y then 1 else 0) * v y := fun y => by
        rw [← hcomp, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      simp only [h4, ite_mul, one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [h3, h1, zero_mul, sum_const_zero, Pi.zero_apply]
  obtain ⟨c, hc⟩ := hreal (e i₀) (by rw [hBe, hi₀])
  have hc0 : c ≠ 0 := by
    intro h
    have := horth i₀ i₀
    rw [ite_eq_left rfl, hc, h, zero_smul, zero_dotProduct] at this
    exact zero_ne_one this
  have honly : ∀ i, l i ^ 2 = μ ^ 2 → i = i₀ := by
    intro i hi
    obtain ⟨d, hd⟩ := hreal (e i) (by rw [hBe, hi])
    by_contra hne
    have h1 := horth i i₀
    have h2 := horth i i
    have h3 := horth i₀ i₀
    rw [ite_eq_right hne, hd, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h1
    rw [ite_eq_left rfl, hd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    rw [ite_eq_left rfl, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h3
    have h4 : (1 : ℝ) = 0 := by
      linear_combination -(c * (c * (w ⬝ᵥ w))) * h2 - h3 + d * (c * (w ⬝ᵥ w)) * h1
    exact one_ne_zero h4
  have hratio : ∀ i, Tendsto (fun n => ((l i ^ 2) / μ ^ 2) ^ n) atTop
      (𝓝 (if i = i₀ then 1 else 0)) := by
    intro i
    split_ifs with hi
    · rw [hi, hi₀, div_self (pow_pos hμ 2).ne']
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
  -- `v` is a multiple of the same eigenvector
  obtain ⟨d, hd⟩ := hreal v hBv
  have hd0 : d ≠ 0 := fun h => hv0 (by rw [hd, h, zero_smul])
  have hval : (∑ x, f x * v x ^ 2) / ∑ x, v x ^ 2 = ∑ x, f x * e i₀ x ^ 2 := by
    have hve : ∀ x, v x = d / c * e i₀ x := fun x => by
      rw [hd, hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    simp only [hve, mul_pow, mul_left_comm (f _), ← mul_sum, hnorm, mul_one]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 (div_ne_zero hd0 hc0))]
  rw [hval]
  refine h2.congr fun n => ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero n (pow_ne_zero 2 hμ.ne'))]

end PhysicsMath.Mathematics
