module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.Mathematics.PosSemidefMatrix

/-!
# The lowest value of a Hermitian form on the vectors supported on a set of basis states

For a Hermitian matrix that maps the vectors supported on a set `p` of basis states into
themselves, the form `⟨ψ, M ψ⟩ / ⟨ψ, ψ⟩` on these vectors has a minimum, it is an eigenvalue,
and the minimizers are its eigenvectors. Pure linear algebra.

## Main definitions
- `IsSupported p ψ`, `PreservesSupport p M`
- `sqNorm ψ = ⟨ψ, ψ⟩`, `quadForm M ψ = ⟨ψ, M ψ⟩`
- `IsLeastEnergy M p E`: `E` is the lowest eigenvalue of `M` on the vectors supported on `p`

## Main results
- `exists_isLeastEnergy`
- `IsLeastEnergy.mulVec_eq_of_quadForm_le`: minimizers are eigenvectors
- `isLeastEnergy_neg_ofReal_smul`: the top of `M` is the ground state of `-c M`
- `sqNorm_mulVec_le_of_abs_quadForm_le`: a bound of the form bounds the norm
- `mulVec_eq_zero_of_unique_of_overlap`: a symmetry on a nondegenerate eigenvector
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset
open scoped ComplexOrder

variable {m : Type*} [Fintype m]

/-- The vector vanishes outside `p`. -/
def IsSupported (p : m → Prop) (ψ : m → ℂ) : Prop := ∀ i, ¬p i → ψ i = 0

/-- `M` maps vectors supported on `p` to such vectors. -/
def PreservesSupport (p : m → Prop) (M : Matrix m m ℂ) : Prop := ∀ i j, p j → ¬p i → M i j = 0

/-- `⟨ψ, ψ⟩`. -/
def sqNorm (ψ : m → ℂ) : ℝ := (star ψ ⬝ᵥ ψ).re

/-- `Re ⟨ψ, M ψ⟩`. -/
def quadForm (M : Matrix m m ℂ) (ψ : m → ℂ) : ℝ := (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- `E` is an eigenvalue of `M` with an eigenvector supported on `p`, and no vector supported on
`p` has a smaller energy. -/
structure IsLeastEnergy (M : Matrix m m ℂ) (p : m → Prop) (E : ℝ) : Prop where
  exists_eigenvector : ∃ ψ : m → ℂ, ψ ≠ 0 ∧ IsSupported p ψ ∧ M *ᵥ ψ = (E : ℂ) • ψ
  le_quadForm : ∀ ψ, IsSupported p ψ → E * sqNorm ψ ≤ quadForm M ψ

variable {p : m → Prop} {M : Matrix m m ℂ} {E : ℝ} {ψ φ : m → ℂ}

theorem sqNorm_eq_sum (ψ : m → ℂ) : sqNorm ψ = ∑ i, Complex.normSq (ψ i) := by
  simp only [sqNorm, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem sqNorm_nonneg (ψ : m → ℂ) : 0 ≤ sqNorm ψ := by
  rw [sqNorm_eq_sum]
  exact sum_nonneg fun i _ => Complex.normSq_nonneg _

theorem sqNorm_pos (h : ψ ≠ 0) : 0 < sqNorm ψ :=
  (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 h)).1

theorem quadForm_of_mulVec_eq (h : M *ᵥ ψ = (E : ℂ) • ψ) : quadForm M ψ = E * sqNorm ψ := by
  rw [quadForm, h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, sqNorm]

theorem sqNorm_smul (c : ℂ) (ψ : m → ℂ) : sqNorm (c • ψ) = Complex.normSq c * sqNorm ψ := by
  simp only [sqNorm_eq_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]

/-- No eigenvalue of a vector of the sector lies below the lowest energy. -/
theorem IsLeastEnergy.le_of_eigenvector {F : ℝ} (h : IsLeastEnergy M p E) (hs : IsSupported p ψ)
    (h0 : ψ ≠ 0) (he : M *ᵥ ψ = (F : ℂ) • ψ) : E ≤ F := by
  have := h.le_quadForm ψ hs
  rw [quadForm_of_mulVec_eq he] at this
  exact le_of_mul_le_mul_right this (sqNorm_pos h0)

/-- `⟨ψ, -c M ψ⟩ = -c ⟨ψ, M ψ⟩` for a real `c`. -/
theorem quadForm_neg_ofReal_smul (c : ℝ) (M : Matrix m m ℂ) (ψ : m → ℂ) :
    quadForm (-(c : ℂ) • M) ψ = -c * quadForm M ψ := by
  rw [quadForm, quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]

/-- The eigenvalue of an eigenvector of a Hermitian matrix is its Rayleigh quotient, so it is
real. -/
theorem _root_.Matrix.IsHermitian.mulVec_eq_rayleigh_smul (hM : M.IsHermitian) (h0 : ψ ≠ 0)
    {c : ℂ} (h : M *ᵥ ψ = c • ψ) : M *ᵥ ψ = ((quadForm M ψ / sqNorm ψ : ℝ) : ℂ) • ψ := by
  have hz : star ψ ⬝ᵥ ψ = (sqNorm ψ : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 h0)).2.symm
  have hc : c.im = 0 := by
    have := hM.im_star_dotProduct_mulVec_self ψ
    rw [h, dotProduct_smul, smul_eq_mul, hz] at this
    exact (mul_eq_zero.1 ((Complex.im_mul_ofReal c _).symm.trans this)).resolve_right
      (sqNorm_pos h0).ne'
  have hr : (c.re : ℂ) = c := Complex.ext rfl hc.symm
  have hq : quadForm M ψ = c.re * sqNorm ψ := quadForm_of_mulVec_eq (by rw [hr, h])
  rw [h, hq, mul_div_cancel_right₀ _ (sqNorm_pos h0).ne', hr]

/-- A matrix with a lowest energy acts on a nontrivial space. -/
theorem IsLeastEnergy.nonempty (h : IsLeastEnergy M p E) : Nonempty m := by
  obtain ⟨ψ, h0, -⟩ := h.exists_eigenvector
  obtain ⟨i, -⟩ := Function.ne_iff.1 h0
  exact ⟨i⟩

/-- **An eigenvector at the top of `M` is a ground state of `-c M`**, for `c ≥ 0`. -/
theorem isLeastEnergy_neg_ofReal_smul {c l : ℝ} (hc : 0 ≤ c) (h0 : ψ ≠ 0)
    (he : M *ᵥ ψ = (l : ℂ) • ψ) (hle : ∀ φ, quadForm M φ ≤ l * sqNorm φ) :
    IsLeastEnergy (-(c : ℂ) • M) (fun _ => True) (-(c * l)) := by
  refine ⟨⟨ψ, h0, fun _ h => absurd trivial h, ?_⟩, fun φ _ => ?_⟩
  · rw [smul_mulVec, he, smul_smul]
    congr 1
    push_cast
    ring
  · rw [quadForm_neg_ofReal_smul]
    linarith [mul_le_mul_of_nonneg_left (hle φ) hc]

/-- The lowest energy is unique. -/
theorem IsLeastEnergy.unique {E' : ℝ} (h : IsLeastEnergy M p E) (h' : IsLeastEnergy M p E') :
    E = E' := by
  have key : ∀ F F' : ℝ, IsLeastEnergy M p F → IsLeastEnergy M p F' → F ≤ F' := by
    intro F F' hF hF'
    obtain ⟨v, hv, hvs, hvE⟩ := hF'.exists_eigenvector
    exact hF.le_of_eigenvector hvs hv hvE
  exact le_antisymm (key _ _ h h') (key _ _ h' h)

/-- **The part of a vector on a set of basis states that `M` does not leave**, in either direction,
is mapped like the vector itself. -/
theorem mulVec_ite_of_iff {r : m → Prop} [DecidablePred r] (hM : ∀ i j, M i j ≠ 0 → (r i ↔ r j))
    (ψ : m → ℂ) :
    (M *ᵥ fun i => if r i then ψ i else 0) = fun i => if r i then (M *ᵥ ψ) i else 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : M i j = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ite_eq_left ((hM i j h).1 hi)]
  · refine sum_eq_zero fun j _ => ?_
    by_cases h : M i j = 0
    · rw [h, zero_mul]
    · rw [ite_eq_right fun hj => hi ((hM i j h).2 hj), mul_zero]

/-- An eigenvector stays one when restricted to such a set of basis states. -/
theorem mulVec_ite_eq_smul_of_iff {r : m → Prop} [DecidablePred r]
    (hM : ∀ i j, M i j ≠ 0 → (r i ↔ r j)) {c : ℂ} (h : M *ᵥ ψ = c • ψ) :
    (M *ᵥ fun i => if r i then ψ i else 0) = c • fun i => if r i then ψ i else 0 := by
  rw [mulVec_ite_of_iff hM, h]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- `|Re ⟨a, b⟩| ≤ (⟨a, a⟩ + ⟨b, b⟩) / 2`. -/
theorem abs_re_star_dotProduct_le (a b : m → ℂ) :
    |(star a ⬝ᵥ b).re| ≤ (sqNorm a + sqNorm b) / 2 := by
  rw [sqNorm_eq_sum, sqNorm_eq_sum, dotProduct, Complex.re_sum, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [Pi.star_apply, abs_le]
  have h1 := Complex.normSq_nonneg (a S + b S)
  have h2 := Complex.normSq_nonneg (a S - b S)
  rw [Complex.normSq_add] at h1
  rw [Complex.normSq_sub] at h2
  have h3 : (star (a S) * b S).re = (a S * (starRingEnd ℂ) (b S)).re := by
    rw [← Complex.conj_re (star (a S) * b S), map_mul, Complex.star_def, Complex.conj_conj]
  rw [h3]
  constructor <;> linarith

omit [Fintype m] in
theorem IsSupported.add (h : IsSupported p ψ) (h' : IsSupported p φ) : IsSupported p (ψ + φ) :=
  fun i hi => by rw [Pi.add_apply, h i hi, h' i hi, add_zero]

omit [Fintype m] in
theorem IsSupported.sub (h : IsSupported p ψ) (h' : IsSupported p φ) : IsSupported p (ψ - φ) :=
  fun i hi => by rw [Pi.sub_apply, h i hi, h' i hi, sub_zero]

omit [Fintype m] in
theorem IsSupported.smul (c : ℂ) (h : IsSupported p ψ) : IsSupported p (c • ψ) :=
  fun i hi => by rw [Pi.smul_apply, h i hi, smul_zero]

theorem PreservesSupport.mulVec (hM : PreservesSupport p M) (h : IsSupported p ψ) :
    IsSupported p (M *ᵥ ψ) := fun i hi => by
  rw [Matrix.mulVec, dotProduct]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : p j
  · rw [hM i j hj hi, zero_mul]
  · rw [h j hj, mul_zero]

/-- A vector supported on `p`, extended from the subtype. -/
private theorem dotProduct_subtype [DecidablePred p] {u v : m → ℂ} (h : IsSupported p v) :
    u ⬝ᵥ v = (fun i : {i // p i} => u i) ⬝ᵥ fun i : {i // p i} => v i := by
  rw [dotProduct, dotProduct, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [add_eq_left]
  exact sum_eq_zero fun i _ => by rw [h i i.2, mul_zero]

private theorem submatrix_mulVec_restrict [DecidablePred p] (h : IsSupported p ψ) :
    M.submatrix (Subtype.val : {i // p i} → m) Subtype.val *ᵥ (fun i : {i // p i} => ψ i)
      = fun i : {i // p i} => (M *ᵥ ψ) i :=
  funext fun i => (dotProduct_subtype (u := M i) h).symm

/-- The difference `⟨ψ, M ψ⟩ - E ⟨ψ, ψ⟩` in terms of the submatrix. -/
private theorem quadForm_submatrix [DecidablePred p] [DecidableEq m] (h : IsSupported p ψ) :
    star (fun i : {i // p i} => ψ i)
        ⬝ᵥ ((M.submatrix (Subtype.val : {i // p i} → m) Subtype.val - (E : ℂ) • 1)
          *ᵥ fun i : {i // p i} => ψ i)
      = star ψ ⬝ᵥ (M *ᵥ ψ) - (E : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, submatrix_mulVec_restrict h, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_subtype (u := star ψ) h]
  have : star ψ ⬝ᵥ (M *ᵥ ψ)
      = star (fun i : {i // p i} => ψ i) ⬝ᵥ fun i : {i // p i} => (M *ᵥ ψ) i := by
    rw [dotProduct_comm (star ψ), dotProduct_comm (star fun i : {i // p i} => ψ i)]
    exact dotProduct_subtype (u := M *ᵥ ψ) (v := star ψ) fun i hi => by
      rw [Pi.star_apply, h i hi, star_zero]
  rw [this]
  rfl

/-- **The minimum is an eigenvalue.** -/
theorem exists_isLeastEnergy (hM : M.IsHermitian) (hp : PreservesSupport p M) (hne : ∃ i, p i) :
    ∃ E, IsLeastEnergy M p E := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have : Nonempty {i // p i} := ⟨⟨i₀, hi₀⟩⟩
  set B := M.submatrix (Subtype.val : {i // p i} → m) Subtype.val with hBdef
  have hB : B.IsHermitian := hM.submatrix _
  obtain ⟨k, -, hk⟩ := exists_min_image univ hB.eigenvalues univ_nonempty
  set E := hB.eigenvalues k with hE
  set v : {i // p i} → ℂ := (hB.eigenvectorBasis k).ofLp with hv
  set w : m → ℂ := fun i => if h : p i then v ⟨i, h⟩ else 0 with hw
  have hwv : (fun i : {i // p i} => w i) = v := funext fun i => dite_eq_left i.2
  have hws : IsSupported p w := fun i hi => dite_eq_right hi
  have hv0 : v ≠ 0 := fun h => by
    have h1 := hB.eigenvectorBasis.orthonormal.1 k
    have h2 : hB.eigenvectorBasis k = 0 := by
      ext i
      exact congrFun h i
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨E, ⟨w, fun h => hv0 (by rw [← hwv, h]; rfl), hws, ?_⟩, fun ψ hψ => ?_⟩
  · have hBv : B *ᵥ v = (E : ℂ) • v := by
      rw [hv, hB.mulVec_eigenvectorBasis, ← hE, ← Complex.coe_smul]
    funext i
    by_cases hi : p i
    · have := congrFun (submatrix_mulVec_restrict (M := M) hws) ⟨i, hi⟩
      rw [hwv, ← hBdef, hBv] at this
      rw [← this, Pi.smul_apply, Pi.smul_apply, ← hwv]
    · rw [hp.mulVec hws i hi, Pi.smul_apply, hws i hi, smul_zero]
  · have hpos : (B - (E : ℂ) • 1).PosSemidef := by
      refine posSemidef_of_forall_eigenvalue_nonneg
        (hB.sub (isHermitian_one.smul (Complex.conj_ofReal E))) fun μ z hz0 hz => ?_
      have hz' : B *ᵥ z = ((μ + E : ℝ) : ℂ) • z := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at hz
        rw [hz, Complex.ofReal_add, add_smul]
      have hmem : μ + E ∈ spectrum ℝ B := by
        refine (spectrum.algebraMap_mem_iff ℂ).1 ?_
        rw [← Matrix.spectrum_mulVecLin, Complex.coe_algebraMap]
        refine Module.End.HasEigenvalue.mem_spectrum
          (Module.End.hasEigenvalue_of_hasEigenvector (x := z) ⟨?_, hz0⟩)
        rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, hz']
      rw [hB.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨j, hj⟩ := hmem
      have := hk j (mem_univ j)
      rw [hj] at this
      linarith
    have h := hpos.re_dotProduct_nonneg fun i : {i // p i} => ψ i
    rw [hBdef, quadForm_submatrix hψ, map_sub, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul, sub_nonneg] at h
    exact h

/-- **A vector that reaches the lowest energy is an eigenvector.** -/
theorem IsLeastEnergy.mulVec_eq_of_quadForm_le (hE : IsLeastEnergy M p E) (hM : M.IsHermitian)
    (hp : PreservesSupport p M) (hψ : IsSupported p ψ) (h : quadForm M ψ ≤ E * sqNorm ψ) :
    M *ᵥ ψ = (E : ℂ) • ψ := by
  classical
  have heq : quadForm M ψ = E * sqNorm ψ := le_antisymm h (hE.le_quadForm ψ hψ)
  set r := M *ᵥ ψ - (E : ℂ) • ψ with hr
  have hrs : IsSupported p r := (hp.mulVec hψ).sub (hψ.smul _)
  -- the form at `ψ - t r` is nonnegative for every `t`
  have hexp : ∀ t : ℝ, quadForm M (ψ - (t : ℂ) • r) - E * sqNorm (ψ - (t : ℂ) • r)
      = t ^ 2 * (quadForm M r - E * sqNorm r) - 2 * t * sqNorm r := by
    intro t
    have h1 : star ψ ⬝ᵥ (M *ᵥ r) = star (M *ᵥ ψ) ⬝ᵥ r := by
      rw [star_mulVec, hM.eq, dotProduct_mulVec]
    have h2 : (star r ⬝ᵥ (M *ᵥ ψ)) = star r ⬝ᵥ r + (E : ℂ) * (star r ⬝ᵥ ψ) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, hr, sub_add_cancel]
    have h3 : star (M *ᵥ ψ) ⬝ᵥ r = star r ⬝ᵥ r + (E : ℂ) * (star ψ ⬝ᵥ r) := by
      have : M *ᵥ ψ = r + (E : ℂ) • ψ := by rw [hr, sub_add_cancel]
      rw [this, star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
    have key : star (ψ - (t : ℂ) • r) ⬝ᵥ (M *ᵥ (ψ - (t : ℂ) • r))
          - (E : ℂ) * (star (ψ - (t : ℂ) • r) ⬝ᵥ (ψ - (t : ℂ) • r))
        = (star ψ ⬝ᵥ (M *ᵥ ψ) - (E : ℂ) * (star ψ ⬝ᵥ ψ))
          + (t : ℂ) ^ 2 * (star r ⬝ᵥ (M *ᵥ r) - (E : ℂ) * (star r ⬝ᵥ r))
          - 2 * (t : ℂ) * (star r ⬝ᵥ r) := by
      simp only [mulVec_sub, mulVec_smul, star_sub, star_smul, Complex.star_def,
        Complex.conj_ofReal, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      rw [h1, h2, h3]
      ring
    have := congrArg Complex.re key
    have e2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
    have e3 : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [e2, e3] at this
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at this
    simp only [quadForm, sqNorm] at heq ⊢
    rw [this, heq]
    ring
  have hr0 : sqNorm r = 0 := by
    by_contra hne
    have hpos : 0 < sqNorm r := (sqNorm_nonneg r).lt_of_ne' hne
    set C := quadForm M r - E * sqNorm r with hC
    have hC0 : 0 ≤ C := sub_nonneg.2 (hE.le_quadForm r hrs)
    set t := sqNorm r / (C + sqNorm r) with ht
    have hd : 0 < C + sqNorm r := by linarith
    have ht0 : 0 < t := div_pos hpos hd
    have h4 := hE.le_quadForm _ (hψ.sub (hrs.smul (t : ℂ)))
    rw [← sub_nonneg, hexp] at h4
    have h5 : t * (C + sqNorm r) = sqNorm r := div_mul_cancel₀ _ hd.ne'
    have h6 : t * C < 2 * sqNorm r := by nlinarith [mul_pos ht0 hpos]
    nlinarith [mul_pos ht0 (sub_pos.2 h6)]
  have : r = 0 := by
    by_contra hne
    exact (sqNorm_pos hne).ne' hr0
  exact sub_eq_zero.1 this

/-- A Hermitian matrix whose form is bounded by `τ` on the vectors supported on `p` increases
their norm at most by the factor `τ`. -/
theorem sqNorm_mulVec_le_of_abs_quadForm_le (hM : M.IsHermitian) (hp : PreservesSupport p M)
    {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ ψ, IsSupported p ψ → |quadForm M ψ| ≤ τ * sqNorm ψ)
    (hψ : IsSupported p ψ) : sqNorm (M *ᵥ ψ) ≤ τ ^ 2 * sqNorm ψ := by
  rcases hτ.eq_or_lt with rfl | hτ'
  · have h0 : IsLeastEnergy M p 0 → M *ᵥ ψ = 0 := fun hE => by
      have := hE.mulVec_eq_of_quadForm_le hM hp hψ
        ((le_abs_self _).trans ((h ψ hψ).trans_eq (by rw [zero_mul])))
      rwa [Complex.ofReal_zero, zero_smul] at this
    by_cases hne : ∃ i, p i
    · obtain ⟨E, hE⟩ := exists_isLeastEnergy hM hp hne
      obtain ⟨v, hv, hvs, hMv⟩ := hE.exists_eigenvector
      have hE0 : E = 0 := by
        have h1 := h v hvs
        rw [quadForm_of_mulVec_eq hMv, zero_mul, abs_nonpos_iff, mul_eq_zero] at h1
        exact h1.resolve_right (sqNorm_pos hv).ne'
      rw [h0 (hE0 ▸ hE)]
      simp [sqNorm]
    · have : ψ = 0 := funext fun i => hψ i fun hi => hne ⟨i, hi⟩
      rw [this, mulVec_zero]
      simp [sqNorm]
  set w := ((τ⁻¹ : ℝ) : ℂ) • (M *ᵥ ψ) with hw
  have hws : IsSupported p w := (hp.mulVec hψ).smul _
  have hpar : quadForm M (ψ + w) - quadForm M (ψ - w) = 4 * (τ⁻¹ * sqNorm (M *ᵥ ψ)) := by
    have h1 : star ψ ⬝ᵥ (M *ᵥ w) = star (M *ᵥ ψ) ⬝ᵥ w := by
      rw [star_mulVec, hM.eq, dotProduct_mulVec]
    have h2 : star (M *ᵥ ψ) ⬝ᵥ w = ((τ⁻¹ : ℝ) : ℂ) * (star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ)) := by
      rw [hw, dotProduct_smul, smul_eq_mul]
    have h3 : star w ⬝ᵥ (M *ᵥ ψ) = ((τ⁻¹ : ℝ) : ℂ) * (star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ)) := by
      rw [hw, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have key : star (ψ + w) ⬝ᵥ (M *ᵥ (ψ + w)) - star (ψ - w) ⬝ᵥ (M *ᵥ (ψ - w))
        = 2 * (star ψ ⬝ᵥ (M *ᵥ w) + star w ⬝ᵥ (M *ᵥ ψ)) := by
      simp only [mulVec_add, mulVec_sub, star_add, star_sub, add_dotProduct, dotProduct_add,
        sub_dotProduct, dotProduct_sub]
      ring
    rw [h1, h2, h3, ← two_mul, ← mul_assoc] at key
    have e : (2 * 2 : ℂ) = ((4 : ℝ) : ℂ) := by
      rw [Complex.ofReal_ofNat]
      ring
    rw [e] at key
    have := congrArg Complex.re key
    rwa [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
  have hsum : sqNorm (ψ + w) + sqNorm (ψ - w) = 2 * sqNorm ψ + 2 * sqNorm w := by
    simp only [sqNorm_eq_sum, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply,
      Complex.normSq_add, Complex.normSq_sub]
    exact sum_congr rfl fun i _ => by ring
  have hwn : sqNorm w = τ⁻¹ ^ 2 * sqNorm (M *ᵥ ψ) := by
    rw [hw, sqNorm_smul, Complex.normSq_ofReal, sq]
  have h1 := (le_abs_self _).trans (h _ (hψ.add hws))
  have h2 := (neg_le_abs _).trans (h _ (hψ.sub hws))
  have h3 : τ⁻¹ * sqNorm (M *ᵥ ψ) * 4 ≤ τ * (2 * sqNorm ψ + 2 * sqNorm w) := by
    rw [← hsum]
    linarith [hpar]
  have e1 : τ * (2 * sqNorm ψ + 2 * sqNorm w)
      = 2 * τ * sqNorm ψ + 2 * (τ⁻¹ * sqNorm (M *ᵥ ψ)) := by
    rw [hwn]
    field_simp
  have h4 : τ⁻¹ * sqNorm (M *ᵥ ψ) ≤ τ * sqNorm ψ := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hτ
  rwa [← mul_assoc, mul_inv_cancel₀ hτ'.ne', one_mul, ← mul_assoc, ← sq] at h5

/-- A symmetry `A` that annihilates a vector with a nonzero overlap with the only eigenvector of
the energy `E` in the sector annihilates this eigenvector. -/
theorem mulVec_eq_zero_of_unique_of_overlap {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAp : PreservesSupport p A) (hc : Commute M A) (hψ : IsSupported p ψ)
    (hMψ : M *ᵥ ψ = (E : ℂ) • ψ)
    (huniq : ∀ u, IsSupported p u → M *ᵥ u = (E : ℂ) • u → ∃ c : ℂ, u = c • ψ)
    (hAφ : A *ᵥ φ = 0) (h : star φ ⬝ᵥ ψ ≠ 0) : A *ᵥ ψ = 0 := by
  obtain ⟨c, hcψ⟩ := huniq (A *ᵥ ψ) (hAp.mulVec hψ)
    (by rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hMψ, mulVec_smul])
  have h0 : star φ ⬝ᵥ (A *ᵥ ψ) = 0 := by
    have : star φ ᵥ* A = star (A *ᵥ φ) := by rw [star_mulVec, hA.eq]
    rw [dotProduct_mulVec, this, hAφ, star_zero, zero_dotProduct]
  rw [hcψ, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rw [hcψ, h0.resolve_right h, zero_smul]

end PhysicsMath.Mathematics
