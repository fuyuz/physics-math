module

public import PhysicsMath.Mathematics.SpectralProjectionConj

/-!
# Spectral projections: complex conjugation, involutions and families

## Main results
- `spectralProjection_map_conj`: the spectral projection of `Ā` is `P̄`
- `spectralProjection_of_mul_self`: if `A² = c²` with `c > 0`, the states of negative energy are
  projected out by `(1 - A / c) / 2`
- `continuousOn_spectralProjection`: along a continuous family with a gap at `μ` the spectral
  projection is continuous
-/

@[expose] public section

open Matrix Set
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex conjugation of the entries, as a star algebra homomorphism over `ℝ`. -/
private noncomputable def conjStarAlgHom : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (Complex.conjAe.toAlgHom).mapMatrix with
    map_star' := fun M => by
      ext i j
      simp [star_eq_conjTranspose] }

/-- **The spectral projection of the complex conjugate** is the complex conjugate. -/
theorem spectralProjection_map_conj {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : (A.map (starRingEnd ℂ)).IsHermitian) (μ : ℝ) :
    spectralProjection (A.map (starRingEnd ℂ)) hB μ
      = (spectralProjection A hA μ).map (starRingEnd ℂ) := by
  have happ : ∀ M : Matrix n n ℂ, conjStarAlgHom M = M.map (starRingEnd ℂ) := fun M => rfl
  have hc : Continuous (conjStarAlgHom : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ) := by
    change Continuous fun M : Matrix n n ℂ => M.map (starRingEnd ℂ)
    exact continuous_id.matrix_map Complex.continuous_conj
  rw [spectralProjection_eq_cfc, spectralProjection_eq_cfc, ← happ, ← happ]
  exact (StarAlgHomClass.map_cfc conjStarAlgHom _ A (Matrix.finite_real_spectrum.continuousOn _)
    hc hA.isSelfAdjoint (by rw [happ]; exact hB.isSelfAdjoint)).symm

/-- **An involution up to a factor**: if `A² = c²` with `c > 0`, the projection on the states of
negative energy is `(1 - A / c) / 2`. -/
theorem spectralProjection_of_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 < c) (h : A * A = ((c ^ 2 : ℝ) : ℂ) • 1) :
    spectralProjection A hA 0 = (2 : ℂ)⁻¹ • (1 - (c : ℂ)⁻¹ • A) := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hs : ∀ x ∈ spectrum ℝ A, x = c ∨ x = -c := by
    intro x hx
    have h2 : x ^ 2 ∈ spectrum ℝ (A ^ 2) := by
      have := spectrum.subset_polynomial_aeval A (Polynomial.X ^ 2 : Polynomial ℝ)
      simp only [map_pow, Polynomial.aeval_X] at this
      exact this ⟨x, hx, by simp⟩
    have h3 : A ^ 2 = algebraMap ℝ (Matrix n n ℂ) (c ^ 2) := by
      rw [pow_two, h, Algebra.algebraMap_eq_smul_one]
      exact Complex.coe_smul _ _
    rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hsub | hnt
    · rw [spectrum.of_subsingleton] at hx
      exact hx.elim
    rw [h3, spectrum.scalar_eq] at h2
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  have e : EqOn (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (fun x => 2⁻¹ * (1 - c⁻¹ * x))
      (spectrum ℝ A) := by
    intro x hx
    rcases hs x hx with rfl | rfl
    · simp [not_lt.2 hc.le, hc.ne']
    · simp only [neg_lt_zero.2 hc, ite_true, mul_neg, inv_mul_cancel₀ hc.ne']
      norm_num
  rw [spectralProjection_eq_cfc, cfc_congr e,
    cfc_const_mul _ (fun x : ℝ => 1 - c⁻¹ * x) A, cfc_sub _ (fun x : ℝ => c⁻¹ * x) A,
    cfc_const_one ℝ A, cfc_const_mul_id c⁻¹ A]
  have h1 : ∀ (r : ℝ) (M : Matrix n n ℂ), r • M = (r : ℂ) • M := fun r M =>
    (Complex.coe_smul r M).symm
  rw [h1, h1]
  push_cast
  rfl

/-- **Along a continuous family with a gap the spectral projection is continuous.** -/
theorem continuousOn_spectralProjection {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {A : Y → Matrix n n ℂ} (hA : ∀ y, (A y).IsHermitian) (hc : ContinuousOn A s) {μ : ℝ}
    (hgap : ∀ y ∈ s, (A y - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0) :
    ContinuousOn (fun y => spectralProjection (A y) (hA y) μ) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  set B : s → Matrix n n ℂ := fun y => A y - (μ : ℂ) • 1 with hB
  have hBc : Continuous B := hc.domRestrict.sub continuous_const
  refine continuous_matrix fun i j => ?_
  have h : ∀ y : s, spectralProjection (A y) (hA y) μ i j
      = (2 : ℂ)⁻¹ * ((1 : Matrix n n ℂ) i j - (2 / π : ℂ)
        * ∫ θ in (0 : ℝ)..π / 2, (B y * (signDenominator (B y) θ)⁻¹) i j) := fun y =>
    (spectralProjection_eq_integral (hA y) (hgap y y.2)).2 i j
  refine Continuous.congr ?_ fun y => (h y).symm
  have hD : Continuous fun z : s × ℝ => signDenominator (B z.1) z.2 := by
    unfold signDenominator
    fun_prop
  have hdet : ∀ z : s × ℝ, (signDenominator (B z.1) z.2).det ≠ 0 := fun z =>
    (spectralProjection_eq_integral (hA z.1) (hgap z.1 z.1.2)).1 z.2
  have hinv : Continuous fun z : s × ℝ => (signDenominator (B z.1) z.2)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine (continuousAt_matrix_inv _ ?_).comp hD.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hdet z)
  have hf : Continuous fun z : s × ℝ => (B z.1 * (signDenominator (B z.1) z.2)⁻¹) i j :=
    ((hBc.comp continuous_fst).matrix_mul hinv).matrix_elem i j
  exact continuous_const.mul (continuous_const.sub (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : s) θ => (B y * (signDenominator (B y) θ)⁻¹) i j) hf 0 (π / 2))))

end PhysicsMath.Mathematics
