module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A gap from the purity of the Boltzmann weights

Let `E_b` be the eigenvalues of a Hermitian matrix, with multiplicities, and
`Z β = ∑_b exp (-β E_b)`. The quotient `Z (2β) / (Z β)²` is the sum of the squares of the weights
`exp (-β E_b) / Z β`. If it is larger than `1/2`, one weight is larger than all the others
together, which gives a unique ground state and a gap above it. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsGroundStateWithGap H E γ ψ`: `ψ` is a ground state of energy `E`, and every orthogonal
  vector has a mean energy of at least `E + γ`

## Main results
- `exists_isolated_of_purity`: from the purity to a gap of the eigenvalues
- `exists_isGroundStateWithGap`: from an isolated eigenvalue to a ground state with a gap
- `card_eigenvalues_lt_of_isolated`: only one level lies below `E + γ`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Real
open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}

/-- `ψ` is a normalized eigenvector of `H` with the eigenvalue `E`, and every vector orthogonal to
`ψ` has a mean value of at least `E + γ`. For `γ > 0` this says that `ψ` is the only ground state
and that there is a gap of at least `γ` above it. -/
structure IsGroundStateWithGap (H : Matrix m m ℂ) (E γ : ℝ) (ψ : m → ℂ) : Prop where
  /-- The vector is normalized. -/
  normalized : star ψ ⬝ᵥ ψ = 1
  /-- The vector has the eigenvalue `E`. -/
  eigen : H *ᵥ ψ = (E : ℂ) • ψ
  /-- On the orthogonal complement, the mean value is at least `E + γ`. -/
  above : ∀ v, star ψ ⬝ᵥ v = 0 →
    (E + γ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re

/-- Numbers whose purity `∑ w² / (∑ w)²` is larger than `1 - y > 1/2`: one of them exceeds every
other one by the factor `(1 - y) / y`. -/
private theorem exists_dominant {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {w : κ → ℝ}
    (hw : ∀ i, 0 < w i) {y : ℝ} (hy : y < 1 / 2)
    (h : (1 - y) * (∑ i, w i) ^ 2 ≤ ∑ i, w i ^ 2) :
    ∃ i₀, ∀ i ≠ i₀, (1 - y) * w i ≤ y * w i₀ := by
  obtain ⟨i₀, -, hmax⟩ := exists_max_image univ w univ_nonempty
  refine ⟨i₀, fun i hi => ?_⟩
  set Z := ∑ i, w i with hZ
  have hZ0 : 0 < Z := sum_pos (fun i _ => hw i) univ_nonempty
  have hsq : ∑ i, w i ^ 2 ≤ w i₀ * Z := by
    rw [hZ, mul_sum]
    exact sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmax i hi) (hw i).le
  have h₀ : (1 - y) * Z ≤ w i₀ := le_of_mul_le_mul_right (by linear_combination h + hsq) hZ0
  have hpair : w i₀ + w i ≤ Z := by
    rw [← sum_pair (f := w) hi.symm]
    exact sum_le_univ_sum_of_nonneg fun i => (hw i).le
  have hy0 : 0 ≤ y := by
    have h1 : w i₀ ≤ Z := single_le_sum (fun i _ => (hw i).le) (mem_univ i₀)
    exact le_of_mul_le_mul_right (by linear_combination h₀ + h1) hZ0
  have h1 : w i ≤ y * Z := by linear_combination hpair + h₀
  calc (1 - y) * w i ≤ (1 - y) * (y * Z) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = y * ((1 - y) * Z) := by ring
    _ ≤ y * w i₀ := mul_le_mul_of_nonneg_left h₀ hy0

/-- **A gap from the purity**: if `Z (2 N β) ≥ (1 - x^N) (Z (N β))²` with `0 < x < 1/2`, one level
lies at least `β⁻¹ log ((1-x)/x)` below all others. The bound does not depend on `N`. -/
theorem exists_isolated_of_purity {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {E : κ → ℝ} {β x : ℝ} (hβ : 0 < β) (hx0 : 0 < x) (hx : x < 1 / 2) {N : ℕ} (hN : N ≠ 0)
    (h : (1 - x ^ N) * (∑ i, exp (-(N * β) * E i)) ^ 2 ≤ ∑ i, exp (-(N * β) * E i) ^ 2) :
    ∃ i₀, ∀ i ≠ i₀, E i₀ + β⁻¹ * log ((1 - x) / x) ≤ E i := by
  have hxN : x ^ N ≤ x := pow_le_of_le_one hx0.le (by linarith) hN
  obtain ⟨i₀, hi₀⟩ := exists_dominant (fun i => exp_pos _) (hxN.trans_lt hx) h
  refine ⟨i₀, fun i hi => ?_⟩
  -- `((1 - x) / x)^N ≤ (1 - x^N) / x^N`
  have hpow : (1 - x) ^ N ≤ 1 - x ^ N := by
    have h1 := pow_le_of_le_one (show (0 : ℝ) ≤ 1 - x by linarith) (by linarith) hN
    linarith
  have hq : 0 < (1 - x) / x := div_pos (by linarith) hx0
  have h1 : ((1 - x) / x) ^ N * exp (-(N * β) * E i) ≤ exp (-(N * β) * E i₀) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hx0 N), mul_comm (exp _)]
    exact (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans (hi₀ i hi)
  have h2 := log_le_log (mul_pos (pow_pos hq N) (exp_pos _)) h1
  rw [log_mul (pow_pos hq N).ne' (exp_pos _).ne', log_pow, log_exp, log_exp] at h2
  have h3 : log ((1 - x) / x) ≤ β * (E i - E i₀) :=
    le_of_mul_le_mul_left (by linear_combination h2)
      (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hβ.le)
  rw [inv_mul_cancel_left₀ hβ.ne'] at h4
  linarith

/-- The mean value of `H - c` in a vector is the sum over the eigenvalues. -/
private theorem re_form_eq_sum (hH : H.IsHermitian) (v : m → ℂ) (c : ℝ) :
    (star v ⬝ᵥ (H *ᵥ v)).re - c * (star v ⬝ᵥ v).re
      = ∑ i, (hH.eigenvalues i - c)
          * Complex.normSq (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ v) := by
  set e : m → m → ℂ := fun i => (hH.eigenvectorBasis i).ofLp with he
  have hparseval : ∀ y : m → ℂ, ∑ i, (star v ⬝ᵥ e i) * (star (e i) ⬝ᵥ y) = star v ⬝ᵥ y := by
    intro y
    have h := hH.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 y)
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm _ (star _)] using h
  have hconj : ∀ i, star v ⬝ᵥ e i = star (star (e i) ⬝ᵥ v) := fun i => star_dotProduct _ _
  have hH' : ∀ i, star (e i) ⬝ᵥ (H *ᵥ v) = (hH.eigenvalues i : ℂ) * (star (e i) ⬝ᵥ v) := by
    intro i
    have h1 : star (e i) ᵥ* H = star (H *ᵥ e i) := by rw [star_mulVec, hH.eq]
    rw [dotProduct_mulVec, h1, he, hH.mulVec_eigenvectorBasis, ← Complex.coe_smul, star_smul,
      smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  have hterm : ∀ i, (star v ⬝ᵥ e i) * (star (e i) ⬝ᵥ v)
      = (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := fun i => by
    rw [hconj, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have h1 : star v ⬝ᵥ (H *ᵥ v)
      = ∑ i, (hH.eigenvalues i : ℂ) * (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := by
    rw [← hparseval]
    exact sum_congr rfl fun i _ => by rw [hH', ← hterm]; ring
  have h2 : star v ⬝ᵥ v = ∑ i, (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := by
    rw [← hparseval]
    exact sum_congr rfl fun i _ => hterm i
  rw [h1, h2]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, sub_mul,
    sum_sub_distrib, mul_sum, he]

/-- If one eigenvalue lies at least `γ` below all others, its eigenvector is a ground state with
the gap `γ`. -/
theorem exists_isGroundStateWithGap (hH : H.IsHermitian) {γ : ℝ} {i₀ : m}
    (h : ∀ i ≠ i₀, hH.eigenvalues i₀ + γ ≤ hH.eigenvalues i) :
    ∃ ψ, IsGroundStateWithGap H (hH.eigenvalues i₀) γ ψ := by
  refine ⟨(hH.eigenvectorBasis i₀).ofLp, ?_, ?_, fun v hv => ?_⟩
  · have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hH.eigenvectorBasis i₀)
    rw [hH.eigenvectorBasis.orthonormal.norm_eq_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using h1
  · rw [hH.mulVec_eigenvectorBasis, Complex.coe_smul]
  · rw [← sub_nonneg, re_form_eq_sum hH]
    refine sum_nonneg fun i _ => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hv, map_zero, mul_zero]
    · exact mul_nonneg (sub_nonneg.2 (h i hi)) (Complex.normSq_nonneg _)

/-- If one eigenvalue lies at least `γ > 0` below all others, exactly one eigenvalue, counted with
its multiplicity, is smaller than it plus `γ`. -/
theorem card_eigenvalues_lt_of_isolated (hH : H.IsHermitian) {γ : ℝ} (hγ : 0 < γ) {i₀ : m}
    (h : ∀ i ≠ i₀, hH.eigenvalues i₀ + γ ≤ hH.eigenvalues i) :
    #{i | hH.eigenvalues i < hH.eigenvalues i₀ + γ} = 1 := by
  refine card_eq_one.2 ⟨i₀, ?_⟩
  ext i
  rw [mem_filter_univ, mem_singleton]
  refine ⟨fun hi => by_contra fun hne => (h i hne).not_gt hi, fun hi => ?_⟩
  rw [hi]
  linarith

/-- A ground state with a gap `γ > 0` isolates one eigenvalue. -/
theorem IsGroundStateWithGap.exists_isolated (hH : H.IsHermitian) {E γ : ℝ} {ψ : m → ℂ}
    (h : IsGroundStateWithGap H E γ ψ) (hγ : 0 < γ) :
    ∃ i₀, hH.eigenvalues i₀ = E ∧ ∀ i ≠ i₀, E + γ ≤ hH.eigenvalues i := by
  set e : m → m → ℂ := fun i => (hH.eigenvectorBasis i).ofLp with he
  have hnorm : ∀ i, star (e i) ⬝ᵥ e i = 1 := fun i => by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hH.eigenvectorBasis i)
    rw [hH.eigenvectorBasis.orthonormal.norm_eq_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using h1
  have horth : ∀ i j, i ≠ j → star (e i) ⬝ᵥ e j = 0 := fun i j hij => by
    have h1 := hH.eigenvectorBasis.orthonormal.inner_eq_zero hij
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  have heig : ∀ i, H *ᵥ e i = (hH.eigenvalues i : ℂ) • e i := fun i => by
    rw [he, hH.mulVec_eigenvectorBasis, Complex.coe_smul]
  have hψ : ψ ≠ 0 := fun h0 => by
    have h1 := h.normalized
    rw [h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  -- two eigenvectors below `E + γ` cannot both be orthogonal to `ψ`
  have hlow : ∀ i j, i ≠ j → hH.eigenvalues i < E + γ → hH.eigenvalues j < E + γ → False := by
    intro i j hij hi hj
    set a := star ψ ⬝ᵥ e i with ha
    set b := star ψ ⬝ᵥ e j with hb
    have key : ∀ k, star ψ ⬝ᵥ e k = 0 → E + γ ≤ hH.eigenvalues k := fun k hk => by
      have h1 := h.above (e k) hk
      rwa [heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one, Complex.one_re, mul_one,
        Complex.ofReal_re] at h1
    have ha0 : a ≠ 0 := fun h0 => (key i h0).not_gt hi
    set v := b • e i - a • e j with hv
    have hvψ : star ψ ⬝ᵥ v = 0 := by
      rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, ← ha, ← hb, smul_eq_mul,
        smul_eq_mul, mul_comm, sub_self]
    have h1 := h.above v hvψ
    have h2 := re_form_eq_sum hH v (E + γ)
    have hcoef : ∀ k, star (e k) ⬝ᵥ v
        = b * (star (e k) ⬝ᵥ e i) - a * (star (e k) ⬝ᵥ e j) := fun k => by
      rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h3 : ∑ k, (hH.eigenvalues k - (E + γ)) * Complex.normSq (star (e k) ⬝ᵥ v)
        = (hH.eigenvalues i - (E + γ)) * Complex.normSq b
          + (hH.eigenvalues j - (E + γ)) * Complex.normSq a := by
      rw [Fintype.sum_eq_add i j hij fun k hk => by
        rw [hcoef, horth k i hk.1, horth k j hk.2, mul_zero, mul_zero, sub_zero, map_zero,
          mul_zero]]
      rw [hcoef, hcoef, hnorm, hnorm, horth i j hij, horth j i hij.symm, mul_one, mul_one,
        mul_zero, mul_zero, sub_zero, zero_sub, Complex.normSq_neg]
    have h4 : (hH.eigenvalues j - (E + γ)) * Complex.normSq a < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.2 hj) (Complex.normSq_pos.2 ha0)
    have h5 : (hH.eigenvalues i - (E + γ)) * Complex.normSq b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 hi).le (Complex.normSq_nonneg _)
    linarith
  -- `E` is an eigenvalue
  obtain ⟨i₀, hi₀⟩ : ∃ i, hH.eigenvalues i = E := by
    by_contra hne
    push Not at hne
    have h0 : ∀ i, star (e i) ⬝ᵥ ψ = 0 := fun i => by
      have h1 : star (e i) ⬝ᵥ (H *ᵥ ψ) = (hH.eigenvalues i : ℂ) * (star (e i) ⬝ᵥ ψ) := by
        have h2 : star (e i) ᵥ* H = star (H *ᵥ e i) := by rw [star_mulVec, hH.eq]
        rw [dotProduct_mulVec, h2, heig, star_smul, smul_dotProduct, Complex.star_def,
          Complex.conj_ofReal, smul_eq_mul]
      rw [h.eigen, dotProduct_smul, smul_eq_mul] at h1
      by_contra h3
      exact hne i (Complex.ofReal_injective (mul_right_cancel₀ h3 h1)).symm
    refine hψ ?_
    have h1 : WithLp.toLp 2 ψ = 0 := by
      rw [← hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 ψ)]
      refine sum_eq_zero fun i _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact smul_eq_zero_of_left (h0 i) _
    exact congrArg WithLp.ofLp h1
  refine ⟨i₀, hi₀, fun i hi => not_lt.1 fun hlt => ?_⟩
  exact hlow i i₀ hi hlt (by rw [hi₀]; linarith)

end PhysicsMath.Mathematics
