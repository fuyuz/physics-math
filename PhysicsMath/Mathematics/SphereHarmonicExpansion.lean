module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PhysicsMath.Mathematics.SolidHarmonics
public import PhysicsMath.Mathematics.SphereFunkHecke

/-!
# Expansion of functions on the sphere in spherical harmonics

A real spherical harmonic of degree `l` is a function of three variables given by a solid harmonic
of degree `l`, restricted to the unit sphere. Harmonics of different degrees are orthogonal,
every polynomial agrees on the sphere with a finite sum of harmonics, and the polynomials are
dense in the continuous functions. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsSphericalHarmonic l u`

## Main results
- `IsSphericalHarmonic.funk_hecke`, `IsSphericalHarmonic.integral_mul_eq_zero`
- `exists_isSphericalHarmonic_ne_zero`: every degree occurs
- `exists_sphericalHarmonic_expansion`: polynomials on the sphere
- `exists_polynomial_near_on_sphere`: continuous functions on the sphere

## References
- E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV
-/

@[expose] public section

open Real MeasureTheory Set Matrix MvPolynomial
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A **spherical harmonic** of degree `l`: the values of a solid harmonic of degree `l` that is
real on real points. -/
def IsSphericalHarmonic (l : ℕ) (u : Space3 → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin 3) ℂ, IsSolidHarmonic l p ∧ ∀ n, polyFun p (WithLp.toLp 2 n) = u n

namespace IsSphericalHarmonic

variable {l l' : ℕ} {u v : Space3 → ℝ}

theorem continuous (h : IsSphericalHarmonic l u) : Continuous u := by
  obtain ⟨p, -, hp⟩ := h
  have e : u = fun n => (polyFun p (WithLp.toLp 2 n)).re := funext fun n => by
    rw [hp, Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp ((continuous_polyFun p).comp (PiLp.continuous_toLp 2 _))

/-- The theorem of Funk and Hecke for a real spherical harmonic. -/
theorem funk_hecke (h : IsSphericalHarmonic l u) {a : Space3} (ha : a ⬝ᵥ a = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    ∫ n, f (n ⬝ᵥ a) * u n ∂sphereMeasure 3
      = (2 * π * ∫ z in (-1 : ℝ)..1, f z * (legendrePoly l).eval z) * u a := by
  obtain ⟨p, hp, hu⟩ := h
  have h := PhysicsMath.Mathematics.funk_hecke hp ha hf
  simp only [hu, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- Spherical harmonics of different degrees are orthogonal on the sphere. -/
theorem integral_mul_eq_zero (hu : IsSphericalHarmonic l u) (hv : IsSphericalHarmonic l' v)
    (hll : l ≠ l') : ∫ n, u n * v n ∂sphereMeasure 3 = 0 := by
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨q, hq, hqv⟩ := hv
  have h := integral_sphere_conj_mul_eq_zero hp hq hll
  simp only [hpu, hqv, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

end IsSphericalHarmonic

/-- Conjugating the coefficients of a solid harmonic gives a solid harmonic. -/
private theorem IsSolidHarmonic.map_conj {l : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : IsSolidHarmonic l p) : IsSolidHarmonic l (p.map (starRingEnd ℂ)) := by
  refine ⟨hp.isHomogeneous.map _, ?_⟩
  simp only [pderiv_map]
  rw [← map_sum, hp.laplacian_eq_zero, map_zero]

private theorem polyFun_map_conj (p : MvPolynomial (Fin 3) ℂ) (n : Space3) :
    polyFun (p.map (starRingEnd ℂ)) (WithLp.toLp 2 n) = conj (polyFun p (WithLp.toLp 2 n)) := by
  rw [polyFun, polyFun, eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  simp [Function.comp_def]

/-- The real part of a solid harmonic is a spherical harmonic. -/
theorem isSphericalHarmonic_re {l : ℕ} {p : MvPolynomial (Fin 3) ℂ} (hp : IsSolidHarmonic l p) :
    IsSphericalHarmonic l fun n => (polyFun p (WithLp.toLp 2 n)).re := by
  have hm : p + p.map (starRingEnd ℂ) ∈ solidHarmonics l :=
    add_mem (mem_solidHarmonics.2 hp) (mem_solidHarmonics.2 hp.map_conj)
  refine ⟨_, mem_solidHarmonics.1 (Submodule.smul_mem _ (2⁻¹ : ℂ) hm), fun n => ?_⟩
  have h := polyFun_map_conj p n
  simp only [polyFun] at h ⊢
  rw [smul_eval, map_add, h, Complex.add_conj]
  push_cast
  ring

/-- **There is a spherical harmonic of every degree**: `Re (x + iy)^l`. -/
theorem exists_isSphericalHarmonic_ne_zero (l : ℕ) :
    ∃ u : Space3 → ℝ, IsSphericalHarmonic l u ∧ u ![1, 0, 0] = 1 := by
  set q : MvPolynomial (Fin 3) ℂ := X 0 + C Complex.I * X 1 with hq
  have hql : IsSolidHarmonic l (q ^ l) := by
    have h1 : q.IsHomogeneous 1 := (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    refine ⟨by simpa using h1.pow l, ?_⟩
    have d0 : pderiv 0 q = 1 := by simp [hq, pderiv_X]
    have d1 : pderiv 1 q = C Complex.I := by simp [hq, pderiv_X]
    have d2 : pderiv 2 q = 0 := by simp [hq, pderiv_X]
    have hI : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
    simp only [Fin.sum_univ_three, pderiv_pow, d0, d1, d2, mul_one, mul_zero, map_zero,
      add_zero, Derivation.leibniz, pderiv_C, Derivation.map_natCast, Derivation.map_one_eq_zero,
      smul_eq_mul, zero_add]
    linear_combination ((l : MvPolynomial (Fin 3) ℂ) * ((l - 1 : ℕ) : MvPolynomial (Fin 3) ℂ)
      * q ^ (l - 1 - 1)) * hI
  refine ⟨_, isSphericalHarmonic_re hql, ?_⟩
  simp [polyFun, hq]

/-- Every polynomial agrees on the sphere with a sum of solid harmonics. -/
private theorem exists_mem_iSup_solidHarmonics (p : MvPolynomial (Fin 3) ℂ) :
    ∃ q ∈ ⨆ l, solidHarmonics l, ∀ n : Space3, n ⬝ᵥ n = 1 →
      polyFun p (WithLp.toLp 2 n) = polyFun q (WithLp.toLp 2 n) := by
  have hle : ∀ l, solidHarmonics l ≤ ⨆ l, solidHarmonics l := le_iSup _
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : IsSolidHarmonic 0 (C a : MvPolynomial (Fin 3) ℂ) :=
      ⟨isHomogeneous_C _ _, by simp⟩
    exact ⟨C a, hle 0 (mem_solidHarmonics.2 h), fun n _ => rfl⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, m₁, e₁⟩ := h₁
    obtain ⟨q₂, m₂, e₂⟩ := h₂
    refine ⟨q₁ + q₂, add_mem m₁ m₂, fun n hn => ?_⟩
    have a := e₁ n hn
    have b := e₂ n hn
    simp only [polyFun, map_add] at a b ⊢
    rw [a, b]
  | mul_X p i h =>
    obtain ⟨q, mq, eq⟩ := h
    have key : ∃ q' ∈ ⨆ l, solidHarmonics l, ∀ n : Space3, n ⬝ᵥ n = 1 →
        polyFun (q * X i) (WithLp.toLp 2 n) = polyFun q' (WithLp.toLp 2 n) := by
      refine Submodule.iSup_induction (p := fun l => solidHarmonics l) (motive := fun q =>
        ∃ q' ∈ ⨆ l, solidHarmonics l, ∀ n : Space3, n ⬝ᵥ n = 1 →
          polyFun (q * X i) (WithLp.toLp 2 n) = polyFun q' (WithLp.toLp 2 n))
        mq (fun l x hx => ?_) ?_ fun x y hx hy => ?_
      · obtain ⟨q₁, q₂, h₁, h₂, -, he⟩ :=
          exists_isSolidHarmonic_coord_mul (mem_solidHarmonics.1 hx) i
        refine ⟨q₁ + q₂, add_mem (hle _ (mem_solidHarmonics.2 h₁))
          (hle _ (mem_solidHarmonics.2 h₂)), fun n hn => ?_⟩
        have hr : polyFun radiusSqPoly (WithLp.toLp 2 n) = 1 := by
          rw [polyFun_radiusSqPoly, EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, ← sq] at hn
          simp [hn]
        rw [mul_comm, he]
        simp only [polyFun, map_add, map_mul] at hr ⊢
        rw [hr, one_mul]
      · exact ⟨0, zero_mem _, fun n _ => by simp [polyFun]⟩
      · obtain ⟨x', mx, ex⟩ := hx
        obtain ⟨y', my, ey⟩ := hy
        refine ⟨x' + y', add_mem mx my, fun n hn => ?_⟩
        have a := ex n hn
        have b := ey n hn
        simp only [polyFun, add_mul, map_add] at a b ⊢
        rw [a, b]
    obtain ⟨q', mq', e'⟩ := key
    refine ⟨q', mq', fun n hn => ?_⟩
    rw [← e' n hn]
    have a := eq n hn
    simp only [polyFun, map_mul] at a ⊢
    rw [a]

/-- **Every polynomial agrees on the unit sphere with a finite sum of spherical harmonics.** -/
theorem exists_sphericalHarmonic_expansion (P : MvPolynomial (Fin 3) ℝ) :
    ∃ (s : Finset ℕ) (v : ℕ → Space3 → ℝ), (∀ l, IsSphericalHarmonic l (v l)) ∧
      ∀ n : Space3, n ⬝ᵥ n = 1 → eval n P = ∑ l ∈ s, v l n := by
  obtain ⟨q, mq, e⟩ := exists_mem_iSup_solidHarmonics (P.map Complex.ofRealHom)
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 mq
  refine ⟨f.support, fun l n => (polyFun (f l) (WithLp.toLp 2 n)).re,
    fun l => isSphericalHarmonic_re (mem_solidHarmonics.1 (hf l)), fun n hn => ?_⟩
  have h1 : polyFun (P.map Complex.ofRealHom) (WithLp.toLp 2 n) = ((eval n P : ℝ) : ℂ) := by
    rw [polyFun, eval_map, ← Complex.ofRealHom_eq_coe, eval, coe_eval₂Hom, eval₂_comp_left,
      RingHom.comp_id]
    rfl
  have h2 : polyFun q (WithLp.toLp 2 n) = ∑ l ∈ f.support, polyFun (f l) (WithLp.toLp 2 n) := by
    rw [← hsum, Finsupp.sum]
    simp only [polyFun, map_sum]
  rw [← Complex.ofReal_re (eval n P), ← h1, e n hn, h2, Complex.re_sum]

/-- **Polynomials are dense** in the continuous functions on the unit sphere. -/
theorem exists_polynomial_near_on_sphere {u : Space3 → ℝ} (hu : Continuous u) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ n : Space3, n ⬝ᵥ n = 1 → |u n - eval n P| ≤ ε := by
  set S : Set Space3 := {n | n ⬝ᵥ n = 1}
  have : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_setOf_dotProduct_self_eq_one
  let x : Fin 3 → C(S, ℝ) := fun i =>
    ⟨fun n => (n : Space3) i, (continuous_apply i).comp continuous_subtypeVal⟩
  set A : Subalgebra ℝ C(S, ℝ) := (aeval x).range with hA
  have hsep : A.SeparatesPoints := by
    intro n m hnm
    obtain ⟨i, hi⟩ : ∃ i, (n : Space3) i ≠ (m : Space3) i := by
      by_contra h
      push Not at h
      exact hnm (Subtype.ext (funext h))
    exact ⟨x i, ⟨x i, ⟨X i, aeval_X _ _⟩, rfl⟩, hi⟩
  obtain ⟨⟨g, P, hP⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep (fun n : S => u n) (hu.comp continuous_subtypeVal) ε hε
  refine ⟨P, fun n hn => ?_⟩
  have e : g ⟨n, hn⟩ = eval n P := by
    have h := comp_aeval_apply (R := ℝ) x (ContinuousMap.evalAlgHom ℝ ℝ (⟨n, hn⟩ : S)) P
    rw [show g = aeval x P from hP.symm]
    exact h.trans (by rw [aeval_eq_eval]; rfl)
  have h := hg ⟨n, hn⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  rw [← e]
  exact h.le

end PhysicsMath.Mathematics
