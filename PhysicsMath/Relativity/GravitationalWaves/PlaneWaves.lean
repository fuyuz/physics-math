module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Mathematics.PseudoRiemannian.LinearizedPlaneWave
public import PhysicsMath.Relativity.GravitationalWaves.Linearized

/-!
# Plane gravitational waves

The perturbation `h_μν(x) = A_μν f(k_α x^α)` of the Minkowski metric, with a constant symmetric
amplitude `A`, a wave covector `k_α` and a smooth profile `f`.

## Physical assumptions
- Einstein's equation to first order in the vacuum, `IsLinearizedVacuum` (from `Linearized.lean`).

## Main results
For a profile with `f'' ≠ 0` somewhere:

- `planeWave_isLinearizedVacuum_iff_null`: if `k` is null, the wave solves the equation exactly if
  `k^μ Ā_μν = 0`
- `planeWave_isLinearizedVacuum_iff_nonnull`: if `k` is not null, it solves the equation exactly if
  `A` is pure gauge, `A = k ⊗ ξ + ξ ⊗ k`
- `planeWave_isLinearizedVacuum`, `planeWave_lorenzVector`: such waves exist for every profile
- `planeWave_null_of_curvature`: **gravitational waves travel with the speed of light**: a plane
  wave that solves the equation and has curvature has a null wave vector

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.GravitationalWaves

variable {A : Matrix (Fin 4) (Fin 4) ℝ} {k : Fin 4 → ℝ} {f : ℝ → ℝ}

/-- `η^μν k_μ k_ν = k₀² - k₁² - k₂² - k₃²`. -/
theorem minkowskiSquare_covector (k : Fin 4 → ℝ) :
    k ⬝ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2 := by
  rw [minkowskiMatrix_inv]
  simp only [dotProduct, minkowskiMatrix, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  simp [metricSign]
  ring

/-- The **plane wave** `h_μν(x) = f(k_α x^α) A_μν` on all of `ℝ⁴`. -/
noncomputable def planeWave (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsSymm) (k : Fin 4 → ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : FlatPerturbation 4 where
  background := minkowskiMatrix
  background_isSymm := minkowskiMatrix_isSymm
  background_det_ne_zero := minkowskiMatrix_det_ne_zero
  domain := Set.univ
  isOpen_domain := isOpen_univ
  toFun x := f (k ⬝ᵥ x) • A
  smooth x _ a b := by
    have h : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => k ⬝ᵥ y := by
      simp only [dotProduct]
      fun_prop
    exact ((hf.comp h).mul contDiff_const).contDiffAt
  isSymm _ _ := hA.smul _

private theorem partialDeriv_profile {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (a : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv a (fun y => g (k ⬝ᵥ y) * c) x = k a * (deriv g (k ⬝ᵥ x) * c) := by
  set L : (Fin 4 → ℝ) →L[ℝ] ℝ := ∑ i, k i • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 => ℝ) i with hL
  have hLy : ∀ y, L y = k ⬝ᵥ y := fun y => by
    simp [hL, dotProduct]
  have h : HasFDerivAt (fun y => g (k ⬝ᵥ y) * c) (c • (deriv g (k ⬝ᵥ x) • L)) x := by
    have h1 : HasFDerivAt (fun y => k ⬝ᵥ y) L x := by
      have := L.hasFDerivAt (x := x)
      rwa [show (L : (Fin 4 → ℝ) → ℝ) = fun y => k ⬝ᵥ y from funext hLy] at this
    exact ((hg _).hasDerivAt.comp_hasFDerivAt x h1).mul_const c
  have h2 : L (Pi.single a 1) = k a := by
    rw [hLy, dotProduct_single, mul_one]
  rw [partialDeriv, h.fderiv]
  simp only [smul_apply, smul_eq_mul, h2]
  ring

/-- The second derivatives of a plane wave are `f'' k_μ k_ν A`. -/
theorem secondDeriv_planeWave (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    secondDeriv (planeWave A hA k f hf).toFun x
      = fun a b => deriv (deriv f) (k ⬝ᵥ x) • waveTensor k A a b := by
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv f) := hf'.differentiable (by simp)
  funext a b
  ext c d
  have h3 : partialDeriv b (fun y => f (k ⬝ᵥ y) * A c d)
      = fun y => deriv f (k ⬝ᵥ y) * (k b * A c d) := by
    funext y
    rw [partialDeriv_profile h1]
    ring
  have h4 : (fun y => (planeWave A hA k f hf).toFun y c d)
      = fun y => f (k ⬝ᵥ y) * A c d := by
    funext y
    simp only [planeWave, Matrix.smul_apply, smul_eq_mul]
  rw [secondDeriv_apply, h4, h3, partialDeriv_profile h2]
  simp only [waveTensor, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For `k ≠ 0` the phase `k_α x^α` takes every value. -/
private theorem exists_phase (hk : k ≠ 0) (s : ℝ) : ∃ x : Fin 4 → ℝ, k ⬝ᵥ x = s := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
  refine ⟨Pi.single m (s / k m), ?_⟩
  rw [dotProduct_single, mul_div_cancel₀ _ hm]

private theorem linEinstein_waveTensor_zero (A : Matrix (Fin 4) (Fin 4) ℝ) :
    linEinstein minkowskiMatrix (waveTensor (0 : Fin 4 → ℝ) A) = 0 := by
  have h0 : waveTensor (0 : Fin 4 → ℝ) A
      = fun a b => (0 : ℝ) • waveTensor (0 : Fin 4 → ℝ) A a b := by
    funext a b
    simp [waveTensor]
  rw [h0, linEinstein_smul, zero_smul]

/-- A plane wave solves the linearized vacuum equation exactly if the algebraic condition
`G(k, A) = 0` holds. -/
theorem planeWave_isLinearizedVacuum_iff (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0) :
    IsLinearizedVacuum (planeWave A hA k f hf)
      ↔ linEinstein minkowskiMatrix (waveTensor k A) = 0 := by
  have h : ∀ x, linEinstein minkowskiMatrix (secondDeriv (planeWave A hA k f hf).toFun x)
      = deriv (deriv f) (k ⬝ᵥ x) • linEinstein minkowskiMatrix (waveTensor k A) := fun x => by
    rw [secondDeriv_planeWave, linEinstein_smul]
  rw [isLinearizedVacuum_iff]
  constructor
  · intro h0
    by_cases hk : k = 0
    · rw [hk, linEinstein_waveTensor_zero]
    obtain ⟨s, hs⟩ := hf''
    obtain ⟨x, hx⟩ := exists_phase hk s
    have h1 := (h x).symm.trans (h0 x (Set.mem_univ x))
    rw [hx] at h1
    exact (smul_eq_zero.1 h1).resolve_left hs
  · intro h0 x _
    exact (h x).trans (by rw [h0, smul_zero])

/-- A plane wave with `k` null and `k^μ Ā_μν = 0` solves the linearized vacuum equation, for every
smooth profile. -/
theorem planeWave_isLinearizedVacuum (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hnull : k ⬝ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = 0)
    (hA' : traceReverse minkowskiMatrix A *ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = 0) :
    IsLinearizedVacuum (planeWave A hA k f hf) := by
  have h : linEinstein minkowskiMatrix (waveTensor k A) = 0 := by
    by_cases hk : k = 0
    · rw [hk, linEinstein_waveTensor_zero]
    · exact (linEinstein_waveTensor_null minkowskiMatrix_isSymm minkowskiMatrix_det_ne_zero hA
        (by norm_num) hk hnull).2 hA'
  rw [isLinearizedVacuum_iff]
  intro x _
  change linEinstein minkowskiMatrix (secondDeriv (planeWave A hA k f hf).toFun x) = 0
  rw [secondDeriv_planeWave, linEinstein_smul, h, smul_zero]

/-- Such a wave is in the Lorenz gauge `∂^μ h̄_μν = 0`. -/
theorem planeWave_lorenzVector (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hA' : traceReverse minkowskiMatrix A *ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = 0)
    (x : Fin 4 → ℝ) (b : Fin 4) : (planeWave A hA k f hf).lorenzVector x b = 0 := by
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hs : (traceReverse minkowskiMatrix A).IsSymm :=
    hA.sub (minkowskiMatrix_isSymm.smul _)
  have h : ∀ c d, partialDeriv d (fun y => traceReverse (planeWave A hA k f hf).background
        ((planeWave A hA k f hf).toFun y) c b) x
      = k d * (deriv f (k ⬝ᵥ x) * traceReverse minkowskiMatrix A c b) := fun c d => by
    have h2 : (fun y => traceReverse (planeWave A hA k f hf).background
          ((planeWave A hA k f hf).toFun y) c b)
        = fun y => f (k ⬝ᵥ y) * traceReverse minkowskiMatrix A c b := by
      funext y
      simp only [planeWave, traceReverse, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h2, partialDeriv_profile h1]
  have h0 := congrFun hA' b
  have hsum : (planeWave A hA k f hf).lorenzVector x b
      = deriv f (k ⬝ᵥ x)
        * (traceReverse minkowskiMatrix A *ᵥ (minkowskiMatrix⁻¹ *ᵥ k)) b := by
    have hbg : (planeWave A hA k f hf).background = minkowskiMatrix := rfl
    simp only [FlatPerturbation.lorenzVector, h]
    simp only [hbg, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hs.apply c b]
    ring
  rw [hsum, h0, Pi.zero_apply, mul_zero]

/-- **A plane wave with a null wave vector** solves the linearized vacuum equation exactly if
`k^μ Ā_μν = 0`, where `k^μ = η^μν k_ν` and `Ā` is the trace reversal of `A`. -/
theorem planeWave_isLinearizedVacuum_iff_null (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0)
    (hnull : k ⬝ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = 0) :
    IsLinearizedVacuum (planeWave A hA k f hf)
      ↔ traceReverse minkowskiMatrix A *ᵥ (minkowskiMatrix⁻¹ *ᵥ k) = 0 := by
  by_cases hk : k = 0
  · exact iff_of_true (planeWave_isLinearizedVacuum hA hf hnull (by simp [hk])) (by simp [hk])
  rw [planeWave_isLinearizedVacuum_iff hA hf hf'',
    linEinstein_waveTensor_null minkowskiMatrix_isSymm minkowskiMatrix_det_ne_zero hA
      (by norm_num) hk hnull]

/-- **A plane wave whose wave vector is not null** solves the linearized vacuum equation exactly if
it is pure gauge. -/
theorem planeWave_isLinearizedVacuum_iff_nonnull (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0) (hnull : k ⬝ᵥ (minkowskiMatrix⁻¹ *ᵥ k) ≠ 0) :
    IsLinearizedVacuum (planeWave A hA k f hf) ↔ ∃ ξ, A = gaugeAmplitude k ξ := by
  rw [planeWave_isLinearizedVacuum_iff hA hf hf'',
    linEinstein_waveTensor_nonnull minkowskiMatrix_isSymm minkowskiMatrix_det_ne_zero hA
      (by norm_num) hnull]

/-- **A plane wave has no linearized curvature exactly if its amplitude is pure gauge.** -/
theorem planeWave_curvature_eq_zero_iff (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f) (hk : k ≠ 0)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0) :
    (∀ x a b c d,
        linRiemannLower (secondDeriv (planeWave A hA k f hf).toFun x) a b c d = 0)
      ↔ ∃ ξ, A = gaugeAmplitude k ξ := by
  have h : ∀ x a b c d,
      linRiemannLower (secondDeriv (planeWave A hA k f hf).toFun x) a b c d
        = deriv (deriv f) (k ⬝ᵥ x) * linRiemannLower (waveTensor k A) a b c d :=
    fun x a b c d => by rw [secondDeriv_planeWave, linRiemannLower_smul]
  rw [← linRiemannLower_waveTensor_eq_zero_iff hk hA]
  constructor
  · intro h0 a b c d
    obtain ⟨s, hs⟩ := hf''
    obtain ⟨x, hx⟩ := exists_phase hk s
    have h1 := (h x a b c d).symm.trans (h0 x a b c d)
    rw [hx] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs
  · intro h0 x a b c d
    rw [h, h0, mul_zero]

/-- **Gravitational waves travel with the speed of light**: a plane wave that solves the linearized
vacuum equation and has curvature somewhere has a null wave vector. -/
theorem planeWave_null_of_curvature (hA : A.IsSymm) (hf : ContDiff ℝ ∞ f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0)
    (hsol : IsLinearizedVacuum (planeWave A hA k f hf)) {x : Fin 4 → ℝ} {a b c d : Fin 4}
    (hcurv : linRiemannLower (secondDeriv (planeWave A hA k f hf).toFun x) a b c d ≠ 0) :
    k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  by_contra hne
  have hnull : k ⬝ᵥ (minkowskiMatrix⁻¹ *ᵥ k) ≠ 0 := by
    rw [minkowskiSquare_covector]
    intro h
    exact hne (by linear_combination h)
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hnull
  exact hcurv ((planeWave_curvature_eq_zero_iff hA hf hk hf'').2
    ((planeWave_isLinearizedVacuum_iff_nonnull hA hf hf'' hnull).1 hsol) x a b c d)

end PhysicsMath.Relativity.GravitationalWaves
