module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.Algebra.MvPolynomial
public import PhysicsMath.Mathematics.CoulombSingularity
public import PhysicsMath.Mathematics.RadialFunctions

/-!
# The Laplacian of a harmonic polynomial times a radial function in `ℝ³`

For a homogeneous harmonic polynomial `P` of degree `l` and a radial profile `g` that decays
exponentially, `P(x) g(‖x‖)` is in the domain of the Laplacian on `L²(ℝ³)` and
`Δ (P g(r)) = P (g''(r) + (2l + 2)/r · g'(r))`. The function need not be differentiable at `0`:
the proof replaces `r` by `√(r² + ε²)`, integrates by parts against Schwartz functions and lets
`ε → 0`. Pure mathematics; no physical assumption is used.

## Main results
- `mem_domain_negLaplacian_radial`: **the formula for `Δ (P g(r))`**, in the sense of the domain
  of the Laplacian on `L²`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §IX.7
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Set Module MvPolynomial LineDeriv Laplacian
open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real

namespace PhysicsMath.Mathematics

section Radial

variable {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} {g g₁ g₂ : ℝ → ℝ} {C γ : ℝ}

/-- The first derivative of `P g(ρ_ε)` along the `i`-th axis. -/
private noncomputable def d1 (p : MvPolynomial (Fin 3) ℂ) (g g₁ : ℝ → ℝ) (ε : ℝ) (i : Fin 3)
    (x : ℝ³) : ℂ :=
  polyFun (pderiv i p) x * g (softRadius ε x)
    + polyFun p x * (g₁ (softRadius ε x) * (x i / softRadius ε x) : ℝ)

/-- The second derivative of `P g(ρ_ε)` along the `i`-th axis. -/
private noncomputable def d2 (p : MvPolynomial (Fin 3) ℂ) (g g₁ g₂ : ℝ → ℝ) (ε : ℝ) (i : Fin 3)
    (x : ℝ³) : ℂ :=
  polyFun (pderiv i (pderiv i p)) x * g (softRadius ε x)
    + 2 * (polyFun (pderiv i p) x * (g₁ (softRadius ε x) * (x i / softRadius ε x) : ℝ))
    + polyFun p x * (g₂ (softRadius ε x) * (x i / softRadius ε x) ^ 2
      + g₁ (softRadius ε x) * (1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3) : ℝ)

private theorem hasLineDerivAt_value (hg : IsDecayingProfile g g₁ g₂ C γ) {ε : ℝ} (hε : ε ≠ 0)
    (i : Fin 3) (x : ℝ³) :
    HasLineDerivAt ℝ (fun y => polyFun p y * (g (softRadius ε y) : ℂ)) (d1 p g g₁ ε i x) x
      (unitVec i) := by
  have hρ := hasLineDerivAt_softRadius hε x i
  have h0 : x + (0 : ℝ) • unitVec i = x := by simp
  have hg' : HasDerivAt (fun t : ℝ => g (softRadius ε (x + t • unitVec i)))
      (g₁ (softRadius ε x) * (x i / softRadius ε x)) 0 := by
    have h1 := hg.hasDerivAt (softRadius ε (x + (0 : ℝ) • unitVec i))
    have h2 := h1.comp (0 : ℝ) hρ
    rwa [h0] at h2
  have h := (hasLineDerivAt_polyFun p x i).mul hg'.ofReal_comp
  rw [h0] at h
  exact h

private theorem hasLineDerivAt_d1 (hg : IsDecayingProfile g g₁ g₂ C γ) {ε : ℝ} (hε : ε ≠ 0)
    (i : Fin 3) (x : ℝ³) :
    HasLineDerivAt ℝ (d1 p g g₁ ε i) (d2 p g g₁ g₂ ε i x) x (unitVec i) := by
  have hρ := hasLineDerivAt_softRadius hε x i
  have h0 : x + (0 : ℝ) • unitVec i = x := by simp
  have hρ0 := (softRadius_pos hε x).ne'
  have hg' : HasDerivAt (fun t : ℝ => g₁ (softRadius ε (x + t • unitVec i)))
      (g₂ (softRadius ε x) * (x i / softRadius ε x)) 0 := by
    have h1 := hg.hasDerivAt' (softRadius ε (x + (0 : ℝ) • unitVec i))
    have h2 := h1.comp (0 : ℝ) hρ
    rwa [h0] at h2
  have hxi : HasDerivAt (fun t : ℝ => (x + t • unitVec i) i) 1 0 := by
    have e : (fun t : ℝ => (x + t • unitVec i) i) = fun t => x i + t := by
      funext t
      simp
    rw [e]
    exact (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have hq : HasDerivAt
      (fun t : ℝ => (x + t • unitVec i) i / softRadius ε (x + t • unitVec i))
      (1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3) 0 := by
    have h1 := hxi.div hρ (by rw [h0]; exact hρ0)
    rw [h0] at h1
    refine h1.congr_deriv ?_
    field_simp
  have hA := (hasLineDerivAt_value (p := pderiv i p) hg hε i x)
  have hB := (hasLineDerivAt_polyFun p x i).mul (hg'.mul hq).ofReal_comp
  rw [h0] at hB
  have h := hA.add hB
  refine h.congr_deriv ?_
  rw [d1, d2]
  simp only [Pi.mul_apply, h0]
  push_cast
  ring

/-- The sum of the second derivatives, by Euler's identity and `ΔP = 0`. -/
private theorem sum_d2 (hp : IsSolidHarmonic l p) {ε : ℝ} (hε : ε ≠ 0) (x : ℝ³) :
    ∑ i, d2 p g g₁ g₂ ε i x = polyFun p x *
      ((g₂ (softRadius ε x) * (‖x‖ ^ 2 / softRadius ε x ^ 2)
        + g₁ (softRadius ε x) * ((2 * l + 3) / softRadius ε x - ‖x‖ ^ 2 / softRadius ε x ^ 3)
          : ℝ) : ℂ) := by
  have hρ0 : (softRadius ε x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (softRadius_pos hε x).ne'
  have hlap : ∑ i, polyFun (pderiv i (pderiv i p)) x = 0 := by
    have h := congrArg (eval fun j => (x j : ℂ)) hp.laplacian_eq_zero
    simpa [polyFun, map_sum] using h
  have heuler := sum_coord_mul_polyFun_pderiv hp.isHomogeneous x
  have hsq : ∑ i, (x i : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
    exact_mod_cast sum_coord_sq x
  simp only [Fin.sum_univ_three] at hlap heuler hsq ⊢
  simp only [d2]
  push_cast
  linear_combination (g (softRadius ε x) : ℂ) * hlap
    + 2 * (g₁ (softRadius ε x) : ℂ) / (softRadius ε x : ℂ) * heuler
    + polyFun p x * ((g₂ (softRadius ε x) : ℂ) / (softRadius ε x : ℂ) ^ 2
      - (g₁ (softRadius ε x) : ℂ) / (softRadius ε x : ℂ) ^ 3) * hsq

/-- A function bounded by `M (rⁿ + 1) e^{-γ r}` is bounded. -/
private theorem exists_bound_of_le {f : ℝ³ → ℂ} {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (n : ℕ)
    (h : ∀ x, ‖f x‖ ≤ M * ((‖x‖ ^ n + 1) * Real.exp (-γ * ‖x‖))) : ∃ B, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨M₁, h1⟩ := exists_pow_mul_exp_le hγ n
  obtain ⟨M₀, h0⟩ := exists_pow_mul_exp_le hγ 0
  refine ⟨M * (M₁ + M₀), fun x => (h x).trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
  rw [add_mul, one_mul]
  have h0' := h0 ‖x‖ (norm_nonneg _)
  rw [pow_zero, one_mul] at h0'
  exact add_le_add (h1 _ (norm_nonneg _)) h0'

/-- A Schwartz function (or one of its derivatives) times a bounded continuous function is
integrable. -/
private theorem integrable_schwartz_mul (f : 𝓢(ℝ³, ℂ)) {u : ℝ³ → ℂ} (hu : Continuous u)
    (hB : ∃ B, ∀ x, ‖u x‖ ≤ B) : Integrable fun x => conj (f x) * u x := by
  obtain ⟨B, hB⟩ := hB
  refine (f.integrable.norm.mul_const B).mono'
    ((Complex.continuous_conj.comp f.continuous).mul hu).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

private theorem hasLineDerivAt_conj (f : 𝓢(ℝ³, ℂ)) (x v : ℝ³) :
    HasLineDerivAt ℝ (fun y => conj (f y)) (conj ((∂_{v} f : 𝓢(ℝ³, ℂ)) x)) x v := by
  have h := (f.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt v
  rw [HasLineDerivAt] at h ⊢
  have e : (∂_{v} f : 𝓢(ℝ³, ℂ)) x = fderiv ℝ f x v := lineDerivOp_apply_eq_fderiv v f x
  rw [e]
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h

/-- The first derivatives of the regularized radial function are continuous. -/
private theorem continuous_d1 (hg : IsDecayingProfile g g₁ g₂ C γ) {ε : ℝ} (hε : ε ≠ 0)
    (i : Fin 3) : Continuous (d1 p g g₁ ε i) := by
  have hρc := continuous_softRadius ε
  have hρ0 : ∀ x, softRadius ε x ≠ 0 := fun x => (softRadius_pos hε x).ne'
  have hcoord : ∀ i : Fin 3, Continuous fun x : ℝ³ => x i := fun i =>
    PiLp.continuous_apply 2 _ i
  have h1 : Continuous fun x => g (softRadius ε x) := hg.continuous_g.comp hρc
  have h2 : Continuous fun x => g₁ (softRadius ε x) := hg.continuous_g₁.comp hρc
  exact ((continuous_polyFun _).mul (Complex.continuous_ofReal.comp h1)).add
    ((continuous_polyFun p).mul (Complex.continuous_ofReal.comp
      (h2.mul ((hcoord i).div hρc hρ0))))

/-- The second derivatives of the regularized radial function are continuous. -/
private theorem continuous_d2 (hg : IsDecayingProfile g g₁ g₂ C γ) {ε : ℝ} (hε : ε ≠ 0)
    (i : Fin 3) : Continuous (d2 p g g₁ g₂ ε i) := by
  have hρc := continuous_softRadius ε
  have hρ0 : ∀ x, softRadius ε x ≠ 0 := fun x => (softRadius_pos hε x).ne'
  have hcoord : ∀ i : Fin 3, Continuous fun x : ℝ³ => x i := fun i =>
    PiLp.continuous_apply 2 _ i
  have h1 : Continuous fun x => g (softRadius ε x) := hg.continuous_g.comp hρc
  have h2 : Continuous fun x => g₁ (softRadius ε x) := hg.continuous_g₁.comp hρc
  have h3 : Continuous fun x => g₂ (softRadius ε x) := hg.continuous.comp hρc
  have hq : Continuous fun x => x i / softRadius ε x := (hcoord i).div hρc hρ0
  refine (((continuous_polyFun _).mul (Complex.continuous_ofReal.comp h1)).add
    (continuous_const.mul ((continuous_polyFun _).mul
      (Complex.continuous_ofReal.comp (h2.mul hq))))).add
    ((continuous_polyFun p).mul (Complex.continuous_ofReal.comp ?_))
  exact (h3.mul (hq.pow 2)).add (h2.mul ((continuous_const.div hρc hρ0).sub
    (((hcoord i).pow 2).div (hρc.pow 3) fun x => pow_ne_zero 3 (hρ0 x))))

private theorem norm_mul_ofReal_le {C γ K' A : ℝ} {u : ℂ} {a : ℝ} {n : ℕ} {x : ℝ³} (hC : 0 ≤ C)
    (hK' : 0 ≤ K') (hA : 0 ≤ A) (hu : ‖u‖ ≤ K' * ‖x‖ ^ n)
    (ha : |a| ≤ A * C * Real.exp (-γ * ‖x‖)) :
    ‖u * (a : ℂ)‖ ≤ K' * A * C * ((‖x‖ ^ n + 1) * Real.exp (-γ * ‖x‖)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul hu ha (abs_nonneg _) (by positivity)).trans ?_
  have h : ‖x‖ ^ n * Real.exp (-γ * ‖x‖) ≤ (‖x‖ ^ n + 1) * Real.exp (-γ * ‖x‖) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K' * A * C))
  ring

/-- The first derivatives of the regularized radial function are bounded. -/
private theorem exists_norm_d1_le (hp : p.IsHomogeneous l) (hg : IsDecayingProfile g g₁ g₂ C γ)
    (ε : ℝ) (i : Fin 3) : ∃ B, ∀ x, ‖d1 p g g₁ ε i x‖ ≤ B := by
  have hC := hg.const_nonneg
  obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp
  obtain ⟨K', hK', hD'⟩ := exists_norm_polyFun_le (hp.pderiv (i := i))
  have hle : ∀ (x : ℝ³) (f : ℝ → ℝ), (∀ r, 0 ≤ r → |f r| ≤ C * Real.exp (-γ * r)) →
      |f (softRadius ε x)| ≤ C * Real.exp (-γ * ‖x‖) := fun x f hf =>
    hg.le_exp_norm hf (norm_nonneg _) (norm_le_softRadius ε x)
  have hq : ∀ x : ℝ³, |g₁ (softRadius ε x) * (x i / softRadius ε x)|
      ≤ 1 * C * Real.exp (-γ * ‖x‖) := fun x => by
    rw [abs_mul, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_div_softRadius_le ε x i)).trans
      (hle x g₁ hg.bound₁)
  obtain ⟨B₁, h1⟩ := exists_bound_of_le (f := fun x => polyFun (pderiv i p) x
      * (g (softRadius ε x) : ℂ)) hg.rate_pos (M := K' * 1 * C) (by positivity) (l - 1)
    fun x => (norm_mul_ofReal_le (n := l - 1) (x := x) (K' := K') (A := 1) hC hK' zero_le_one
      (hD' x) (by rw [one_mul]; exact hle x g hg.bound))
  obtain ⟨B₂, h2⟩ := exists_bound_of_le (f := fun x => polyFun p x
      * ((g₁ (softRadius ε x) * (x i / softRadius ε x) : ℝ) : ℂ)) hg.rate_pos (M := K * 1 * C)
    (by positivity) l fun x =>
      norm_mul_ofReal_le (n := l) (x := x) (K' := K) (A := 1) hC hK0 zero_le_one (hK x) (hq x)
  exact ⟨B₁ + B₂, fun x => (norm_add_le _ _).trans (add_le_add (h1 x) (h2 x))⟩

/-- The second derivatives of the regularized radial function are bounded. -/
private theorem exists_norm_d2_le (hp : p.IsHomogeneous l) (hg : IsDecayingProfile g g₁ g₂ C γ)
    {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : ∃ B, ∀ x, ‖d2 p g g₁ g₂ ε i x‖ ≤ B := by
  have hC := hg.const_nonneg
  obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp
  obtain ⟨K', hK', hD'⟩ := exists_norm_polyFun_le (hp.pderiv (i := i))
  obtain ⟨K'', hK'', hDD'⟩ := exists_norm_polyFun_le ((hp.pderiv (i := i)).pderiv (i := i))
  have hle : ∀ (x : ℝ³) (f : ℝ → ℝ), (∀ r, 0 ≤ r → |f r| ≤ C * Real.exp (-γ * r)) →
      |f (softRadius ε x)| ≤ C * Real.exp (-γ * ‖x‖) := fun x f hf =>
    hg.le_exp_norm hf (norm_nonneg _) (norm_le_softRadius ε x)
  have hq : ∀ x : ℝ³, |g₁ (softRadius ε x) * (x i / softRadius ε x)|
      ≤ 1 * C * Real.exp (-γ * ‖x‖) := fun x => by
    rw [abs_mul, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_div_softRadius_le ε x i)).trans
      (hle x g₁ hg.bound₁)
  have hε' : 0 < |ε| := abs_pos.mpr hε
  have hρε : ∀ x, |ε| ≤ softRadius ε x := fun x => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨B₁, h1⟩ := exists_bound_of_le (f := fun x => polyFun (pderiv i (pderiv i p)) x
      * (g (softRadius ε x) : ℂ)) hg.rate_pos (M := K'' * 1 * C) (by positivity) (l - 1 - 1)
    fun x => (norm_mul_ofReal_le (n := l - 1 - 1) (x := x) (K' := K'') (A := 1) hC hK''
      zero_le_one (hDD' x) (by rw [one_mul]; exact hle x g hg.bound))
  obtain ⟨B₂, h2⟩ := exists_bound_of_le (f := fun x => polyFun (pderiv i p) x
      * ((g₁ (softRadius ε x) * (x i / softRadius ε x) : ℝ) : ℂ)) hg.rate_pos (M := K' * 1 * C)
    (by positivity) (l - 1) fun x =>
      norm_mul_ofReal_le (n := l - 1) (x := x) (K' := K') (A := 1) hC hK' zero_le_one (hD' x)
        (hq x)
  obtain ⟨B₃, h3⟩ := exists_bound_of_le (f := fun x => polyFun p x
      * ((g₂ (softRadius ε x) * (x i / softRadius ε x) ^ 2
        + g₁ (softRadius ε x) * (1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3) : ℝ) : ℂ))
    hg.rate_pos (M := K * (1 + 2 / |ε|) * C) (by positivity) l fun x => by
      refine norm_mul_ofReal_le (n := l) (x := x) (K' := K) (A := 1 + 2 / |ε|) hC hK0
        (by positivity) (hK x) ?_
      have hρp := softRadius_pos hε x
      have hu := abs_coord_div_softRadius_le ε x i
      have hu2 : |(x i / softRadius ε x) ^ 2| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hu
      have hinv : 1 / softRadius ε x ≤ 1 / |ε| := one_div_le_one_div_of_le hε' (hρε x)
      have hv : |1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3| ≤ 2 / |ε| := by
        have e : 1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3
            = 1 / softRadius ε x * (1 - (x i / softRadius ε x) ^ 2) := by
          field_simp
        have h1 : |1 - (x i / softRadius ε x) ^ 2| ≤ 2 :=
          (abs_sub _ _).trans (by rw [abs_one]; linarith)
        rw [e, abs_mul, abs_of_pos (one_div_pos.mpr hρp),
          show 2 / |ε| = 1 / |ε| * 2 by ring]
        exact mul_le_mul hinv h1 (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hA := hle x g₂ hg.bound₂
      have hB := hle x g₁ hg.bound₁
      have hE : 0 ≤ C * Real.exp (-γ * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
      refine (add_le_add (mul_le_mul hA hu2 (abs_nonneg _) hE)
        (mul_le_mul hB hv (abs_nonneg _) hE)).trans_eq ?_
      ring
  refine ⟨B₁ + 2 * B₂ + B₃, fun x => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h1 x) ?_)) (h3 x))
  rw [norm_mul, Complex.norm_two]
  exact mul_le_mul_of_nonneg_left (h2 x) two_pos.le

/-- **Two integrations by parts** against a Schwartz function, for the smooth radius. -/
private theorem integral_laplacian_mul_value (hp : IsSolidHarmonic l p)
    (hg : IsDecayingProfile g g₁ g₂ C γ) {ε : ℝ} (hε : ε ≠ 0) (f : 𝓢(ℝ³, ℂ)) :
    ∫ x, conj ((Δ f : 𝓢(ℝ³, ℂ)) x) * (polyFun p x * (g (softRadius ε x) : ℂ))
      = ∫ x, conj (f x) * ∑ i, d2 p g g₁ g₂ ε i x := by
  have hC := hg.const_nonneg
  have hc0 : Continuous fun x => polyFun p x * (g (softRadius ε x) : ℂ) :=
    (continuous_polyFun p).mul (Complex.continuous_ofReal.comp
      (hg.continuous_g.comp (continuous_softRadius ε)))
  have hc1 : ∀ i, Continuous (d1 p g g₁ ε i) := continuous_d1 hg hε
  have hc2 : ∀ i, Continuous (d2 p g g₁ g₂ ε i) := continuous_d2 hg hε
  obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp.isHomogeneous
  have hle : ∀ (x : ℝ³) (f : ℝ → ℝ), (∀ r, 0 ≤ r → |f r| ≤ C * Real.exp (-γ * r)) →
      |f (softRadius ε x)| ≤ C * Real.exp (-γ * ‖x‖) := fun x f hf =>
    hg.le_exp_norm hf (norm_nonneg _) (norm_le_softRadius ε x)
  have hb0 : ∃ B, ∀ x, ‖polyFun p x * (g (softRadius ε x) : ℂ)‖ ≤ B := by
    refine exists_bound_of_le hg.rate_pos (M := K * 1 * C) (by positivity) l fun x => ?_
    refine (norm_mul_ofReal_le (n := l) (x := x) (K' := K) (A := 1) hC hK0 zero_le_one (hK x) ?_)
    rw [one_mul]
    exact hle x g hg.bound
  have hb1 : ∀ i, ∃ B, ∀ x, ‖d1 p g g₁ ε i x‖ ≤ B := exists_norm_d1_le hp.isHomogeneous hg ε
  have hb2 : ∀ i, ∃ B, ∀ x, ‖d2 p g g₁ g₂ ε i x‖ ≤ B :=
    exists_norm_d2_le hp.isHomogeneous hg hε
  -- the two integrations by parts
  have hibp : ∀ i, ∫ x, conj ((∂_{unitVec i} (∂_{unitVec i} f) : 𝓢(ℝ³, ℂ)) x)
      * (polyFun p x * (g (softRadius ε x) : ℂ)) = ∫ x, conj (f x) * d2 p g g₁ g₂ ε i x := by
    intro i
    set f₁ : 𝓢(ℝ³, ℂ) := ∂_{unitVec i} f
    set f₂ : 𝓢(ℝ³, ℂ) := ∂_{unitVec i} f₁
    have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := unitVec i)
      (f := fun x => conj (f₁ x)) (f' := fun x => conj (f₂ x))
      (g := fun x => polyFun p x * (g (softRadius ε x) : ℂ)) (g' := d1 p g g₁ ε i)
      (integrable_schwartz_mul f₂ hc0 hb0) (integrable_schwartz_mul f₁ (hc1 i) (hb1 i))
      (integrable_schwartz_mul f₁ hc0 hb0) (fun x _ => hasLineDerivAt_conj f₁ x _)
      (fun x _ => hasLineDerivAt_value hg hε i x)
    have h2 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := unitVec i)
      (f := fun x => conj (f x)) (f' := fun x => conj (f₁ x))
      (g := d1 p g g₁ ε i) (g' := d2 p g g₁ g₂ ε i)
      (integrable_schwartz_mul f₁ (hc1 i) (hb1 i)) (integrable_schwartz_mul f (hc2 i) (hb2 i))
      (integrable_schwartz_mul f (hc1 i) (hb1 i)) (fun x _ => hasLineDerivAt_conj f x _)
      (fun x _ => hasLineDerivAt_d1 hg hε i x)
    simp only [ContinuousLinearMap.mul_apply'] at h1 h2
    rw [h2, h1, neg_neg]
  have hΔ : ∀ x, (Δ f : 𝓢(ℝ³, ℂ)) x
      = ∑ i, (∂_{unitVec i} (∂_{unitVec i} f) : 𝓢(ℝ³, ℂ)) x := fun x => by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply]
    simp only [EuclideanSpace.basisFun_apply]
  simp_rw [hΔ, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_schwartz_mul _ hc0 hb0,
    integral_finsetSum _ fun i _ => integrable_schwartz_mul f (hc2 i) (hb2 i)]
  exact Finset.sum_congr rfl fun i _ => hibp i

/-- The function `P(x) g(‖x‖)`. -/
noncomputable def radialFun (p : MvPolynomial (Fin 3) ℂ) (g : ℝ → ℝ) (x : ℝ³) : ℂ :=
  polyFun p x * (g ‖x‖ : ℂ)

/-- The function `P(x) (g''(r) + (2l + 2)/r g'(r))`, the Laplacian of `P g(r)`. -/
noncomputable def radialLaplacian (p : MvPolynomial (Fin 3) ℂ) (l : ℕ) (g₁ g₂ : ℝ → ℝ)
    (x : ℝ³) : ℂ :=
  polyFun p x * ((g₂ ‖x‖ + (2 * l + 2) / ‖x‖ * g₁ ‖x‖ : ℝ) : ℂ)

/-- A function bounded by `M rˡ (1 + 1/r) e^{-γ r}` is square integrable. -/
private theorem memLp_of_le {f : ℝ³ → ℂ} (hf : AEStronglyMeasurable f) {γ M : ℝ} (hγ : 0 < γ)
    (n : ℕ) (h : ∀ x, ‖f x‖ ≤ M * (‖x‖ ^ n * Real.exp (-γ * ‖x‖) * (1 + ‖x‖⁻¹))) :
    MemLp f 2 := by
  refine (memLp_two_iff_integrable_sq_norm hf).mpr ?_
  have hγ2 : 0 < 2 * γ := mul_pos two_pos hγ
  have h0 := integrable_norm_pow_mul_exp hγ2 (2 * n) (m := 0) (Nat.zero_le _)
  have h1 := integrable_norm_pow_mul_exp hγ2 (2 * n) (m := 1) one_le_two
  have h2 := integrable_norm_pow_mul_exp hγ2 (2 * n) (m := 2) le_rfl
  refine (((h0.add (h1.const_mul 2)).add h2).const_mul (M ^ 2)).mono'
    (hf.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans_eq ?_
  have e : Real.exp (-(2 * γ) * ‖x‖) = Real.exp (-γ * ‖x‖) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.add_apply, e]
  ring

theorem memLp_radialFun (hp : p.IsHomogeneous l) (hg : IsDecayingProfile g g₁ g₂ C γ) :
    MemLp (radialFun p g) 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp
  have hC := hg.const_nonneg
  refine memLp_of_le ((continuous_polyFun p).mul (Complex.continuous_ofReal.comp
    (hg.continuous_g.comp continuous_norm))).aestronglyMeasurable hg.rate_pos l (M := K * C)
    fun x => ?_
  rw [radialFun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (hK x) (hg.bound _ (norm_nonneg _)) (abs_nonneg _) (by positivity)).trans ?_
  have h : (0 : ℝ) ≤ K * C * (‖x‖ ^ l * Real.exp (-γ * ‖x‖) * ‖x‖⁻¹) := by positivity
  linear_combination h

theorem memLp_radialLaplacian (hp : p.IsHomogeneous l) (hg : IsDecayingProfile g g₁ g₂ C γ) :
    MemLp (radialLaplacian p l g₁ g₂) 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp
  have hC := hg.const_nonneg
  have hm : AEStronglyMeasurable (radialLaplacian p l g₁ g₂) := by
    refine (continuous_polyFun p).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
    exact (hg.continuous.comp continuous_norm).measurable.add
      ((measurable_const.div measurable_norm).mul
        (hg.continuous_g₁.comp continuous_norm).measurable)
  refine memLp_of_le hm hg.rate_pos l (M := K * C * (2 * l + 2)) fun x => ?_
  rw [radialLaplacian, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hr : (0 : ℝ) ≤ (2 * l + 2) / ‖x‖ := by positivity
  have h1 : |g₂ ‖x‖ + (2 * l + 2) / ‖x‖ * g₁ ‖x‖|
      ≤ C * Real.exp (-γ * ‖x‖) * ((2 * l + 2) * (1 + ‖x‖⁻¹)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hr]
    refine (add_le_add (hg.bound₂ _ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hg.bound₁ _ (norm_nonneg _)) hr)).trans ?_
    have h : (0 : ℝ) ≤ C * Real.exp (-γ * ‖x‖) * (2 * l + 1) := by positivity
    rw [div_eq_mul_inv]
    linear_combination h
  refine (mul_le_mul (hK x) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- **The Laplacian of `P(x) g(‖x‖)`**: it is in the domain of `-c Δ` on `L²(ℝ³)` and
`-c Δ (P g) = -c P (g'' + (2l + 2)/r g')`. -/
theorem mem_domain_negLaplacian_radial {c : ℝ} (hc : 0 ≤ c) (hp : IsSolidHarmonic l p)
    (hg : IsDecayingProfile g g₁ g₂ C γ) :
    ∃ h : (memLp_radialFun hp.isHomogeneous hg).toLp _ ∈ (negLaplacian (E := ℝ³) c).domain,
      negLaplacian c ⟨_, h⟩
        = (-c : ℂ) • (memLp_radialLaplacian hp.isHomogeneous hg).toLp _ := by
  refine mem_domain_negLaplacian_of_forall_inner hc fun f => ?_
  have hC := hg.const_nonneg
  set ψ := radialFun p g with hψ
  set η := radialLaplacian p l g₁ g₂ with hη
  have key : ∫ x, conj ((Δ f : 𝓢(ℝ³, ℂ)) x) * ψ x = ∫ x, conj (f x) * η x := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_polyFun_le hp.isHomogeneous
    set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε : ∀ n, ε n ≠ 0 := fun n => by positivity
    have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => ∫ x, conj ((Δ f : 𝓢(ℝ³, ℂ)) x)
        * (polyFun p x * (g (softRadius (ε n) x) : ℂ))) atTop
        (𝓝 (∫ x, conj ((Δ f : 𝓢(ℝ³, ℂ)) x) * ψ x)) := by
      obtain ⟨M, hM⟩ := exists_pow_mul_exp_le hg.rate_pos l
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖(Δ f : 𝓢(ℝ³, ℂ)) x‖ * (K * C * M)) (fun n => ?_)
        ((Δ f : 𝓢(ℝ³, ℂ)).integrable.norm.mul_const _)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · exact ((Complex.continuous_conj.comp (Δ f : 𝓢(ℝ³, ℂ)).continuous).mul
          ((continuous_polyFun p).mul (Complex.continuous_ofReal.comp
            (hg.continuous_g.comp (continuous_softRadius _))))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (mul_le_mul (hK x) (hg.le_exp_norm hg.bound (norm_nonneg _)
          (norm_le_softRadius _ x)) (abs_nonneg _) (by positivity)).trans ?_
        refine le_of_eq_of_le (show _ = K * C * (‖x‖ ^ l * Real.exp (-γ * ‖x‖)) by ring) ?_
        exact mul_le_mul_of_nonneg_left (hM _ (norm_nonneg _)) (by positivity)
      · refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
        exact (Complex.continuous_ofReal.tendsto _).comp
          ((hg.continuous_g.tendsto _).comp (tendsto_softRadius hε0 x))
    have hlim' : Tendsto (fun n => ∫ x, conj (f x) * ∑ i, d2 p g g₁ g₂ (ε n) i x) atTop
        (𝓝 (∫ x, conj (f x) * η x)) := by
      obtain ⟨Bf, hBf⟩ : ∃ B, ∀ x, ‖f x‖ ≤ B :=
        ⟨‖f.toBoundedContinuousFunction‖, f.toBoundedContinuousFunction.norm_coe_le_norm⟩
      have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf 0)
      set M : ℝ := K * C * (2 * l + 5)
      have hdom : Integrable fun x : ℝ³ =>
          Bf * M * (‖x‖ ^ l * Real.exp (-γ * ‖x‖) * (1 + ‖x‖⁻¹)) := by
        refine Integrable.const_mul ?_ _
        have h0 := integrable_norm_pow_mul_exp hg.rate_pos l (m := 0) (Nat.zero_le _)
        have h1 := integrable_norm_pow_mul_exp hg.rate_pos l (m := 1) one_le_two
        refine (h0.add h1).congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        ring
      refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom
        (fun n => ?_) ?_
      · simp only [sum_d2 hp (hε n)]
        refine (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable.mul
          ((continuous_polyFun p).aestronglyMeasurable.mul ?_)
        have hρc := continuous_softRadius (ε n)
        have hρ0 : ∀ x, softRadius (ε n) x ≠ 0 := fun x => (softRadius_pos (hε n) x).ne'
        refine (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
        exact ((hg.continuous.comp hρc).mul ((continuous_norm.pow 2).div (hρc.pow 2)
          fun x => pow_ne_zero 2 (hρ0 x))).add ((hg.continuous_g₁.comp hρc).mul
            ((continuous_const.div hρc hρ0).sub ((continuous_norm.pow 2).div (hρc.pow 3)
              fun x => pow_ne_zero 3 (hρ0 x))))
      · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
        have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set ρ := softRadius (ε n) x with hρ
        have hρp : 0 < ρ := softRadius_pos (hε n) x
        have hrρ : ‖x‖ ≤ ρ := norm_le_softRadius _ x
        set t := ‖x‖ / ρ with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := div_le_one_of_le₀ hrρ hρp.le
        have hA : |‖x‖ ^ 2 / ρ ^ 2| ≤ 1 := by
          rw [← div_pow, ← ht, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ ht0 ht1
        have hB : |(2 * (l : ℝ) + 3) / ρ - ‖x‖ ^ 2 / ρ ^ 3| ≤ (2 * (l : ℝ) + 4) * ‖x‖⁻¹ := by
          have e : (2 * (l : ℝ) + 3) / ρ - ‖x‖ ^ 2 / ρ ^ 3 = (2 * (l : ℝ) + 3 - t ^ 2) / ρ := by
            rw [ht]
            field_simp
          have h1 : |2 * (l : ℝ) + 3 - t ^ 2| ≤ 2 * (l : ℝ) + 4 := by
            have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
            have h3 := sq_nonneg t
            have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
            rw [abs_le]
            constructor <;> linarith
          rw [e, abs_div, abs_of_pos hρp, div_eq_mul_inv]
          exact mul_le_mul h1 (inv_anti₀ hr hrρ) (by positivity) (by positivity)
        have hE : 0 ≤ C * Real.exp (-γ * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
        have h2 := hg.le_exp_norm hg.bound₂ hr.le hrρ
        have h1 := hg.le_exp_norm hg.bound₁ hr.le hrρ
        have hsum : |g₂ ρ * (‖x‖ ^ 2 / ρ ^ 2) + g₁ ρ * ((2 * (l : ℝ) + 3) / ρ - ‖x‖ ^ 2 / ρ ^ 3)|
            ≤ C * Real.exp (-γ * ‖x‖) * ((2 * (l : ℝ) + 5) * (1 + ‖x‖⁻¹)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          refine (add_le_add (mul_le_mul h2 hA (abs_nonneg _) hE)
            (mul_le_mul h1 hB (abs_nonneg _) hE)).trans ?_
          have h : (0 : ℝ) ≤ C * Real.exp (-γ * ‖x‖)
              * (2 * (l : ℝ) + 4 + ‖x‖⁻¹) := by positivity
          linear_combination h
        rw [sum_d2 hp (hε n), ← hρ, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        refine (mul_le_mul (hBf x) (mul_le_mul (hK x) hsum (abs_nonneg _) (by positivity))
          (by positivity) hBf0).trans_eq ?_
        simp only [M]
        ring
      · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
        have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp only [sum_d2 hp (hε _)]
        refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have hρ := tendsto_softRadius hε0 x
        have h1 : Tendsto (fun n => g₁ (softRadius (ε n) x)) atTop (𝓝 (g₁ ‖x‖)) :=
          (hg.continuous_g₁.tendsto _).comp hρ
        have h2 : Tendsto (fun n => g₂ (softRadius (ε n) x)) atTop (𝓝 (g₂ ‖x‖)) :=
          (hg.continuous.tendsto _).comp hρ
        have h := (h2.mul ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div (hρ.pow 2)
          (pow_ne_zero 2 hr))).add
          (h1.mul (((tendsto_const_nhds (x := 2 * (l : ℝ) + 3)).div hρ hr).sub
            ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div (hρ.pow 3) (pow_ne_zero 3 hr))))
        have e : g₂ ‖x‖ * (‖x‖ ^ 2 / ‖x‖ ^ 2)
            + g₁ ‖x‖ * ((2 * l + 3) / ‖x‖ - ‖x‖ ^ 2 / ‖x‖ ^ 3)
            = g₂ ‖x‖ + (2 * l + 2) / ‖x‖ * g₁ ‖x‖ := by
          field_simp
          ring
        rwa [e] at h
    refine tendsto_nhds_unique hlim (hlim'.congr fun n => ?_)
    exact (integral_laplacian_mul_value hp hg (hε n) f).symm
  have e1 : ⟪((-c : ℂ) • Δ f).toLp 2 volume, (memLp_radialFun hp.isHomogeneous hg).toLp _⟫_ℂ
      = (-c : ℂ) * ∫ x, conj ((Δ f : 𝓢(ℝ³, ℂ)) x) * ψ x := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [((-c : ℂ) • Δ f).coeFn_toLp two_ne_zero volume,
      (memLp_radialFun hp.isHomogeneous hg).coeFn_toLp] with x h1 h2
    rw [h1, h2, smul_apply, RCLike.inner_apply, smul_eq_mul, map_mul, map_neg,
      Complex.conj_ofReal, hψ]
    ring
  have e2 : ⟪f.toLp 2 volume, (-c : ℂ) • (memLp_radialLaplacian hp.isHomogeneous hg).toLp _⟫_ℂ
      = (-c : ℂ) * ∫ x, conj (f x) * η x := by
    rw [inner_smul_right, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp two_ne_zero volume,
      (memLp_radialLaplacian hp.isHomogeneous hg).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm, hη]
  rw [e1, e2, key]

end Radial

end PhysicsMath.Mathematics
