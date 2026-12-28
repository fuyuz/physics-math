module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.Algebra.MvPolynomial
public import PhysicsMath.Mathematics.CoulombSingularity

/-!
# Radial functions and harmonic polynomials in `ℝ³`

Tools for functions of the form `P(x) g(‖x‖)` in three-dimensional space: integrability of powers
of the radius times an exponential, the smooth radius `√(‖x‖² + ε²)`, polynomials as functions, and
decaying radial profiles. Pure mathematics; no physical assumption is used.

## Main definitions
- `softRadius ε x`: the smooth radius `√(‖x‖² + ε²)`
- `polyFun p x`: the value of a polynomial at `x`
- `IsSolidHarmonic l p`: `p` is homogeneous of degree `l` and harmonic

## Main results
- `integrable_norm_pow_mul_exp`: `rⁿ e^{-γ r} / r^m` is integrable for `m ≤ 2`
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Set Module MvPolynomial LineDeriv Laplacian
open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real

namespace PhysicsMath.Mathematics

/-- Three-dimensional Euclidean space. -/
scoped notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit vector of the `i`-th coordinate axis. -/
noncomputable abbrev unitVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

theorem norm_unitVec (i : Fin 3) : ‖unitVec i‖ = 1 := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  rwa [EuclideanSpace.basisFun_apply] at h

/-! ### Integrability of powers times an exponential -/

/-- `rⁿ e^{-γ r} (1/r)^m` is integrable over `ℝ³` for `γ > 0` and `m ≤ 2`. -/
theorem integrable_norm_pow_mul_exp {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {m : ℕ} (hm : m ≤ 2) :
    Integrable fun x : ℝ³ => ‖x‖ ^ n * Real.exp (-γ * ‖x‖) * (‖x‖⁻¹) ^ m := by
  refine (integrable_fun_norm_addHaar (volume : Measure ℝ³)
    (f := fun r : ℝ => r ^ n * Real.exp (-γ * r) * (r⁻¹) ^ m)).mpr ?_
  · rw [finrank_euclideanSpace_fin]
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((n + 2 - m : ℕ) : ℝ))
      (b := γ) (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _)) one_pos hγ
    refine h1.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
    have e : y ^ (n + 2 - m) * y ^ m = y ^ 2 * y ^ n := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    simp only [Real.rpow_natCast, Real.rpow_one, smul_eq_mul]
    rw [show (3 - 1) = 2 from rfl, inv_pow]
    field_simp
    linear_combination e

/-! ### The smooth radius -/

/-- The smooth radius `√(‖x‖² + ε²)`. -/
noncomputable def softRadius (ε : ℝ) (x : ℝ³) : ℝ := √(‖x‖ ^ 2 + ε ^ 2)

theorem softRadius_sq (ε : ℝ) (x : ℝ³) : softRadius ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem softRadius_pos {ε : ℝ} (hε : ε ≠ 0) (x : ℝ³) : 0 < softRadius ε x :=
  Real.sqrt_pos.mpr (by positivity)

theorem norm_le_softRadius (ε : ℝ) (x : ℝ³) : ‖x‖ ≤ softRadius ε x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem continuous_softRadius (ε : ℝ) : Continuous (softRadius ε) := by
  unfold softRadius
  fun_prop

/-- As `ε → 0` the smooth radius tends to the radius. -/
theorem tendsto_softRadius {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (x : ℝ³) :
    Tendsto (fun n => softRadius (ε n) x) atTop (𝓝 ‖x‖) := by
  have h := ((hε.pow 2).const_add (‖x‖ ^ 2)).sqrt
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at h

theorem abs_coord_le_norm (x : ℝ³) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem abs_coord_div_softRadius_le (ε : ℝ) (x : ℝ³) (i : Fin 3) :
    |x i / softRadius ε x| ≤ 1 := by
  have h0 : 0 ≤ softRadius ε x := Real.sqrt_nonneg _
  rw [abs_div, abs_of_nonneg h0]
  exact div_le_one_of_le₀ ((abs_coord_le_norm x i).trans (norm_le_softRadius ε x)) h0

theorem sum_coord_sq (x : ℝ³) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- `∂ᵢ √(r² + ε²) = xᵢ / √(r² + ε²)`. -/
theorem hasLineDerivAt_softRadius {ε : ℝ} (hε : ε ≠ 0) (x : ℝ³) (i : Fin 3) :
    HasLineDerivAt ℝ (softRadius ε) (x i / softRadius ε x) x (unitVec i) := by
  have hn : ∀ t : ℝ, ‖x + t • unitVec i‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
    intro t
    rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
      norm_unitVec, mul_one, Real.norm_eq_abs, sq_abs, one_mul,
      conj_trivial]
    ring
  have h : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2) (2 * x i) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x i)).const_add
      (‖x‖ ^ 2)).add (hasDerivAt_pow 2 (0 : ℝ))
    simpa using h1.add_const (ε ^ 2)
  have hpos : (‖x‖ ^ 2 + 2 * (0 : ℝ) * x i + (0 : ℝ) ^ 2 + ε ^ 2) ≠ 0 := by
    have : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    simpa using this.ne'
  have h2 := h.sqrt hpos
  have e : (fun t : ℝ => softRadius ε (x + t • unitVec i))
      = fun t => √(‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2) := by
    funext t
    rw [softRadius, hn]
  have hv : 2 * x i / (2 * √(‖x‖ ^ 2 + 2 * (0 : ℝ) * x i + (0 : ℝ) ^ 2 + ε ^ 2))
      = x i / softRadius ε x := by
    rw [mul_div_mul_left _ _ two_ne_zero, softRadius]
    simp
  rw [HasLineDerivAt, e, ← hv]
  exact h2

/-! ### Polynomials -/

/-- The value of a polynomial at the point `x`. -/
noncomputable def polyFun (p : MvPolynomial (Fin 3) ℂ) (x : ℝ³) : ℂ :=
  eval (fun j => (x j : ℂ)) p

theorem continuous_polyFun (p : MvPolynomial (Fin 3) ℂ) : Continuous (polyFun p) := by
  unfold polyFun
  exact (p.continuous_eval).comp (continuous_pi fun j =>
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j))

/-- The derivative of a polynomial function along a coordinate axis is the partial derivative. -/
theorem hasLineDerivAt_polyFun (p : MvPolynomial (Fin 3) ℂ) (x : ℝ³) (i : Fin 3) :
    HasLineDerivAt ℝ (polyFun p) (polyFun (pderiv i p) x) x (unitVec i) := by
  have hcoord : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => (((x + t • unitVec i) j : ℝ) : ℂ))
      (if j = i then 1 else 0) 0 := by
    intro j
    have h : HasDerivAt (fun t : ℝ => x j + t * (if j = i then 1 else 0))
        (if j = i then (1 : ℝ) else 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j)
    have e : (fun t : ℝ => (x + t • unitVec i) j)
        = fun t => x j + t * (if j = i then 1 else 0) := by
      funext t
      simp [PiLp.single_apply]
    rw [← e] at h
    have h' := h.ofReal_comp
    refine h'.congr_deriv ?_
    split_ifs <;> simp
  rw [HasLineDerivAt]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [polyFun, eval_C, pderiv_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [polyFun, map_add] at hp hq ⊢
    exact hp.add hq
  | mul_X p j hp =>
    have h := hp.mul (hcoord j)
    simp only [zero_smul, add_zero] at h
    simp only [polyFun, pderiv_mul, map_add, map_mul, eval_X, pderiv_X] at h ⊢
    refine h.congr_deriv ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- A homogeneous polynomial of degree `l` is bounded by a multiple of `rˡ`. -/
theorem exists_norm_polyFun_le {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : p.IsHomogeneous l) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℝ³, ‖polyFun p x‖ ≤ K * ‖x‖ ^ l := by
  refine ⟨∑ d ∈ p.support, ‖p.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => ?_⟩
  rw [polyFun, eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hdeg : ∑ j, d j = l := by
    have h := hp (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    simpa using h
  calc ∏ j, ‖((x j : ℝ) : ℂ) ^ d j‖ ≤ ∏ j, ‖x‖ ^ d j := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm x j) _
    _ = ‖x‖ ^ l := by rw [Finset.prod_pow_eq_pow_sum, hdeg]

/-- A solid harmonic of degree `l`: a homogeneous polynomial of degree `l` with `ΔP = 0`. -/
structure IsSolidHarmonic (l : ℕ) (p : MvPolynomial (Fin 3) ℂ) : Prop where
  /-- Every monomial has total degree `l`. -/
  isHomogeneous : p.IsHomogeneous l
  /-- The Laplacian vanishes. -/
  laplacian_eq_zero : ∑ i, pderiv i (pderiv i p) = 0

/-- The constant `1` is a solid harmonic of degree `0`. -/
theorem isSolidHarmonic_one : IsSolidHarmonic 0 (1 : MvPolynomial (Fin 3) ℂ) :=
  ⟨isHomogeneous_one _ _, by simp⟩

/-- Euler's identity `x · ∇P = l P`. -/
theorem sum_coord_mul_polyFun_pderiv {p : MvPolynomial (Fin 3) ℂ} {l : ℕ}
    (hp : p.IsHomogeneous l) (x : ℝ³) :
    ∑ i, (x i : ℂ) * polyFun (pderiv i p) x = l * polyFun p x := by
  have h := congrArg (eval fun j => (x j : ℂ)) hp.sum_X_mul_pderiv
  simpa [polyFun, map_sum, nsmul_eq_mul] using h

/-! ### A polynomial times a radial function -/

/-- A function of one variable with two derivatives, all three decaying like `e^{-γ r}`. -/
structure IsDecayingProfile (g g₁ g₂ : ℝ → ℝ) (C γ : ℝ) : Prop where
  /-- The decay rate is positive. -/
  rate_pos : 0 < γ
  /-- `g₁ = g'`. -/
  hasDerivAt : ∀ r, HasDerivAt g (g₁ r) r
  /-- `g₂ = g''`. -/
  hasDerivAt' : ∀ r, HasDerivAt g₁ (g₂ r) r
  /-- `g''` is continuous. -/
  continuous : Continuous g₂
  /-- The bound on `g`. -/
  bound : ∀ r, 0 ≤ r → |g r| ≤ C * Real.exp (-γ * r)
  /-- The bound on `g'`. -/
  bound₁ : ∀ r, 0 ≤ r → |g₁ r| ≤ C * Real.exp (-γ * r)
  /-- The bound on `g''`. -/
  bound₂ : ∀ r, 0 ≤ r → |g₂ r| ≤ C * Real.exp (-γ * r)

namespace IsDecayingProfile

variable {g g₁ g₂ : ℝ → ℝ} {C γ : ℝ}

theorem const_nonneg (h : IsDecayingProfile g g₁ g₂ C γ) : 0 ≤ C := by
  have h0 := h.bound 0 le_rfl
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  exact (abs_nonneg _).trans h0

theorem continuous_g (h : IsDecayingProfile g g₁ g₂ C γ) : Continuous g :=
  continuous_iff_continuousAt.mpr fun r => (h.hasDerivAt r).continuousAt

theorem continuous_g₁ (h : IsDecayingProfile g g₁ g₂ C γ) : Continuous g₁ :=
  continuous_iff_continuousAt.mpr fun r => (h.hasDerivAt' r).continuousAt

/-- Each of the three functions at `ρ ≥ ‖x‖` is bounded by `C e^{-γ ‖x‖}`. -/
theorem le_exp_norm (h : IsDecayingProfile g g₁ g₂ C γ) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → |f r| ≤ C * Real.exp (-γ * r)) {ρ a : ℝ} (ha : 0 ≤ a) (haρ : a ≤ ρ) :
    |f ρ| ≤ C * Real.exp (-γ * a) := by
  refine (hf ρ (ha.trans haρ)).trans (mul_le_mul_of_nonneg_left ?_ h.const_nonneg)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left haρ (neg_nonpos.mpr h.rate_pos.le))

end IsDecayingProfile

/-- `rⁿ e^{-γ r}` is bounded on `[0, ∞)`. -/
theorem exists_pow_mul_exp_le {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ M, ∀ r : ℝ, 0 ≤ r → r ^ n * Real.exp (-γ * r) ≤ M := by
  refine ⟨n.factorial / γ ^ n, fun r hr => ?_⟩
  have h := Real.pow_div_factorial_le_exp (γ * r) (mul_nonneg hγ.le hr) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [mul_pow, div_le_iff₀ hf] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hγ _),
    mul_comm, mul_comm (n.factorial : ℝ)]
  exact h

end PhysicsMath.Mathematics
