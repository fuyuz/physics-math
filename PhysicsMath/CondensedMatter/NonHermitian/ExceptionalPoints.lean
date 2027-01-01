module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.Field
public import PhysicsMath.CondensedMatter.NonHermitian.RealSpectrum
public import PhysicsMath.Mathematics.MomentEquations

/-!
# Two modes with gain and loss: an exceptional point

Two coupled modes, one with gain and one with loss at the rate `γ`, coupled with the amplitude `g`:
`i ψ̇ = K ψ` with `K = [[iγ, g], [g, -iγ]]`. At `|γ| = |g| ≠ 0` eigenvalues **and eigenvectors**
merge.

## Physical assumptions
The matrix `K` (a coupled-mode equation for two waveguides or resonators) is an input that
describes the system.

## Main definitions
- `gainLossMatrix γ g`

## Main results
- `hasEigenvalue_gainLoss_iff`: the eigenvalues are the roots of `E² = g² - γ²`
- `gainLoss_solution_eq`, `gainLoss_solution_eq_of_exceptional`: all solutions
- `norm_solution_le_of_unbroken`: **for `|γ| < |g|` the evolution is bounded**
- `exists_growing_solution`: **for `|γ| > |g|` a solution grows exponentially**
- `eigenvector_unique_of_exceptional`, `not_isDiagonalizable_of_exceptional`: **at the
  exceptional point there is one eigenvector only**, and solutions grow linearly
  (`le_norm_solution_of_exceptional`)
- `posDef_gainLossMetric`, `gainLossMetric_mul`: the conserved scalar product for `|γ| < g`
- `exists_continuous_splitting`, `splitting_exchanged`: **once around the exceptional point
  exchanges the two eigenvalues**; their size grows like the square root of the distance

## References
- W. D. Heiss, *The physics of exceptional points*, J. Phys. A **45**, 444016 (2012)
- C. M. Bender, S. Boettcher, *Real spectra in non-Hermitian Hamiltonians having PT symmetry*,
  Phys. Rev. Lett. **80**, 5243 (1998)
-/

@[expose] public section

open Matrix Complex Set
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

/-- The generator `[[iγ, g], [g, -iγ]]` of two coupled modes with gain and loss. -/
def gainLossMatrix (γ g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![I * γ, g; g, -(I * γ)]

variable {γ g : ℂ}

theorem gainLossMatrix_mul_self (γ g : ℂ) :
    gainLossMatrix γ g * gainLossMatrix γ g = (g ^ 2 - γ ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gainLossMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination γ ^ 2 * I_sq
  · ring
  · ring
  · linear_combination γ ^ 2 * I_sq

theorem gainLossMatrix_mulVec_mulVec (γ g : ℂ) (v : Fin 2 → ℂ) :
    gainLossMatrix γ g *ᵥ (gainLossMatrix γ g *ᵥ v) = (g ^ 2 - γ ^ 2) • v := by
  rw [mulVec_mulVec, gainLossMatrix_mul_self, smul_mulVec, one_mulVec]

/-- **The eigenvalues** are the two roots of `E² = g² - γ²`. -/
theorem hasEigenvalue_gainLoss_iff (γ g E : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ gainLossMatrix γ g *ᵥ v = E • v) ↔ E ^ 2 = g ^ 2 - γ ^ 2 := by
  have hdet : (gainLossMatrix γ g - scalar (Fin 2) E).det = E ^ 2 - (g ^ 2 - γ ^ 2) := by
    rw [det_fin_two]
    simp [gainLossMatrix]
    linear_combination -γ ^ 2 * I_sq
  have h : ∀ v : Fin 2 → ℂ, gainLossMatrix γ g *ᵥ v = E • v
      ↔ (gainLossMatrix γ g - scalar (Fin 2) E) *ᵥ v = 0 := fun v => by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  simp only [h]
  rw [exists_mulVec_eq_zero_iff, hdet, sub_eq_zero]

/-- A solution of `i ψ̇ = K ψ`. -/
def IsModeSolution (K : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t, HasDerivAt ψ (-I • (K *ᵥ ψ t)) t

/-- Two solutions with the same initial value agree for `t ≥ 0`. -/
theorem IsModeSolution.eq_of_eq_zero {K : Matrix (Fin 2) (Fin 2) ℂ} {ψ φ : ℝ → Fin 2 → ℂ}
    (hψ : IsModeSolution K ψ) (hφ : IsModeSolution K φ) (h0 : ψ 0 = φ 0) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = φ t := by
  set A : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    (LinearMap.toContinuousLinearMap (toLin' (-I • K))).restrictScalars ℝ with hA
  have hAapp : ∀ v, A v = -I • (K *ᵥ v) := fun v => by
    rw [← smul_mulVec]
    rfl
  have key : ∀ f : ℝ → Fin 2 → ℂ, IsModeSolution K f →
      f t = NormedSpace.exp (t • A) (f 0) := fun f hf =>
    eq_exp_smul_of_hasDerivWithinAt A
      (fun s _ => ((hf s).congr_deriv (hAapp _).symm).hasDerivWithinAt) ht
  rw [key ψ hψ, key φ hφ, h0]

/-- The solution with the initial value `v` if `μ² = g² - γ² ≠ 0`. -/
noncomputable def gainLossSolution (γ g μ : ℂ) (v : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  cos (μ * t) • v - (I * sin (μ * t) / μ) • (gainLossMatrix γ g *ᵥ v)

/-- The solution with the initial value `v` at an exceptional point, `1 - iKt`. -/
noncomputable def exceptionalSolution (γ g : ℂ) (v : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  v - (I * t) • (gainLossMatrix γ g *ᵥ v)

private theorem hasDerivAt_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => μ * s) μ t := by
  simpa using (hasDerivAt_id t).ofReal_comp.const_mul μ

theorem isModeSolution_gainLossSolution {μ : ℂ} (hμ : μ ^ 2 = g ^ 2 - γ ^ 2) (hμ0 : μ ≠ 0)
    (v : Fin 2 → ℂ) :
    IsModeSolution (gainLossMatrix γ g) (gainLossSolution γ g μ v) := fun t => by
  have hm := hasDerivAt_mul_ofReal μ t
  have hc := (hasDerivAt_cos (μ * t)).comp t hm
  have hs := ((((hasDerivAt_sin (μ * t)).comp t hm).const_mul I).div_const μ)
  refine ((hc.smul_const v).sub (hs.smul_const (gainLossMatrix γ g *ᵥ v))).congr_deriv ?_
  rw [gainLossSolution, mulVec_sub, mulVec_smul, mulVec_smul, gainLossMatrix_mulVec_mulVec, ← hμ,
    smul_sub, smul_smul, smul_smul, smul_smul]
  have e1 : -sin (μ * t) * μ = -I * (-(I * sin (μ * t) / μ) * μ ^ 2) := by
    field_simp
    linear_combination -sin (μ * t) * I_sq
  have e2 : I * (cos (μ * t) * μ) / μ = I * cos (μ * t) := by
    field_simp
  rw [e1, e2]
  module

theorem isModeSolution_exceptionalSolution (h : g ^ 2 = γ ^ 2) (v : Fin 2 → ℂ) :
    IsModeSolution (gainLossMatrix γ g) (exceptionalSolution γ g v) := fun t => by
  refine (((hasDerivAt_mul_ofReal I t).smul_const (gainLossMatrix γ g *ᵥ v)).const_sub
    v).congr_deriv ?_
  rw [exceptionalSolution, mulVec_sub, mulVec_smul, gainLossMatrix_mulVec_mulVec, h, sub_self,
    zero_smul, smul_zero, sub_zero, neg_smul]

/-- All solutions away from an exceptional point, for `t ≥ 0`. -/
theorem gainLoss_solution_eq {μ : ℂ} (hμ : μ ^ 2 = g ^ 2 - γ ^ 2) (hμ0 : μ ≠ 0)
    {ψ : ℝ → Fin 2 → ℂ} (hψ : IsModeSolution (gainLossMatrix γ g) ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = gainLossSolution γ g μ (ψ 0) t :=
  hψ.eq_of_eq_zero (isModeSolution_gainLossSolution hμ hμ0 _) (by simp [gainLossSolution]) ht

/-- All solutions at an exceptional point, for `t ≥ 0`. -/
theorem gainLoss_solution_eq_of_exceptional (h : g ^ 2 = γ ^ 2) {ψ : ℝ → Fin 2 → ℂ}
    (hψ : IsModeSolution (gainLossMatrix γ g) ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = exceptionalSolution γ g (ψ 0) t :=
  hψ.eq_of_eq_zero (isModeSolution_exceptionalSolution h _) (by simp [exceptionalSolution]) ht

/-- **Unbroken symmetry**: for real `γ`, `g` with `|γ| < |g|` every solution stays bounded. -/
theorem norm_solution_le_of_unbroken {γ g : ℝ} (h : γ ^ 2 < g ^ 2) {ψ : ℝ → Fin 2 → ℂ}
    (hψ : IsModeSolution (gainLossMatrix γ g) ψ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t‖ ≤ ‖ψ 0‖ + ‖gainLossMatrix γ g *ᵥ ψ 0‖ / √(g ^ 2 - γ ^ 2) := by
  set μ := √(g ^ 2 - γ ^ 2) with hμ
  have hμ0 : 0 < μ := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have hμ2 : (μ : ℂ) ^ 2 = (g : ℂ) ^ 2 - (γ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_pos.mpr h).le
  rw [gainLoss_solution_eq hμ2 (ofReal_ne_zero.mpr hμ0.ne') hψ ht, gainLossSolution,
    ← ofReal_mul, ← ofReal_cos, ← ofReal_sin]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, norm_div, norm_mul, norm_I, one_mul, norm_real, norm_real,
      Real.norm_of_nonneg hμ0.le, Real.norm_eq_abs, div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- **Broken symmetry**: for `|γ| > |g|` there is a solution `e^{κt} v`, `κ = √(γ² - g²)`. -/
theorem exists_growing_solution {γ g : ℝ} (h : g ^ 2 < γ ^ 2) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ IsModeSolution (gainLossMatrix γ g)
      fun t => (Real.exp (√(γ ^ 2 - g ^ 2) * t) : ℂ) • v := by
  set κ := √(γ ^ 2 - g ^ 2) with hκ
  have hκ2 : (κ : ℂ) ^ 2 = (γ : ℂ) ^ 2 - (g : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_pos.mpr h).le
  obtain ⟨v, hv0, hv⟩ := (hasEigenvalue_gainLoss_iff γ g (I * κ)).mpr (by
    linear_combination (κ : ℂ) ^ 2 * I_sq - hκ2)
  refine ⟨v, hv0, fun t => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => (Real.exp (κ * s) : ℂ)) (Real.exp (κ * t) * κ) t := by
    have := ((hasDerivAt_id t).const_mul κ).exp.ofReal_comp
    simpa using this
  refine (h1.smul_const v).congr_deriv ?_
  rw [mulVec_smul, hv, smul_smul, smul_smul]
  congr 1
  linear_combination (Real.exp (κ * t) : ℂ) * (κ : ℂ) * I_sq

theorem gainLossMatrix_ne_zero (hg : g ≠ 0) : gainLossMatrix γ g ≠ 0 := fun h =>
  hg (by simpa [gainLossMatrix] using congrFun (congrFun h 0) 1)

/-- **At the exceptional point there is one eigenvector only**: all eigenvectors belong to the
eigenvalue `0` and are multiples of each other. -/
theorem eigenvector_unique_of_exceptional (hg : g ≠ 0) (h : g ^ 2 = γ ^ 2) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ gainLossMatrix γ g *ᵥ v = 0 ∧
      ∀ (E : ℂ) (w : Fin 2 → ℂ), w ≠ 0 → gainLossMatrix γ g *ᵥ w = E • w →
        E = 0 ∧ ∃ c : ℂ, w = c • v := by
  have h0 : gainLossMatrix γ g *ᵥ ![g, -(I * γ)] = 0 := by
    ext i
    fin_cases i
    · simp [gainLossMatrix, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [gainLossMatrix, mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h + γ ^ 2 * I_sq
  refine ⟨![g, -(I * γ)], fun h1 => hg (by simpa using congrFun h1 0), h0, fun E w hw hE => ?_⟩
  have hE0 : E = 0 := by
    have := (hasEigenvalue_gainLoss_iff γ g E).mp ⟨w, hw, hE⟩
    rw [h, sub_self] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  refine ⟨hE0, w 0 / g, ?_⟩
  rw [hE0, zero_smul] at hE
  have h1 := congrFun hE 0
  simp [gainLossMatrix, mulVec, dotProduct, Fin.sum_univ_two] at h1
  funext i
  fin_cases i
  · simp [hg]
  · simp only [Fin.mk_one, Pi.smul_apply, cons_val_one, cons_val_fin_one, smul_eq_mul]
    field_simp
    linear_combination h1

/-- At the exceptional point the matrix has no basis of eigenvectors. -/
theorem not_isDiagonalizable_of_exceptional (hg : g ≠ 0) (h : g ^ 2 = γ ^ 2) :
    ¬ IsDiagonalizable (gainLossMatrix γ g) := by
  rw [isDiagonalizable_fin_two_iff, not_or, not_not]
  refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
  · simp [gainLossMatrix, det_fin_two, trace_fin_two]
    linear_combination -h - γ ^ 2 * I_sq
  · have := congrFun (congrFun hc 0) 1
    simp [gainLossMatrix] at this
    exact hg this

/-- **Linear growth at the exceptional point.** -/
theorem le_norm_solution_of_exceptional (h : g ^ 2 = γ ^ 2) {ψ : ℝ → Fin 2 → ℂ}
    (hψ : IsModeSolution (gainLossMatrix γ g) ψ) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖gainLossMatrix γ g *ᵥ ψ 0‖ - ‖ψ 0‖ ≤ ‖ψ t‖ := by
  rw [gainLoss_solution_eq_of_exceptional h hψ ht, exceptionalSolution, norm_sub_rev]
  refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
  rw [norm_smul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg ht]

/-! ### The conserved scalar product -/

/-- The metric `[[g, -iγ], [iγ, g]]`. -/
def gainLossMetric (γ g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![g, -(I * γ); I * γ, g]

/-- `η K = K† η` for real `γ`, `g`. -/
theorem gainLossMetric_mul (γ g : ℝ) :
    gainLossMetric γ g * gainLossMatrix γ g
      = (gainLossMatrix γ g)ᴴ * gainLossMetric γ g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gainLossMetric, gainLossMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The metric is positive definite for `|γ| < g`. -/
theorem posDef_gainLossMetric {γ g : ℝ} (h : |γ| < g) : (gainLossMetric γ g).PosDef := by
  have hg : 0 < g := (abs_nonneg γ).trans_lt h
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gainLossMetric]
  have key : star x ⬝ᵥ (gainLossMetric γ g *ᵥ x)
      = ((((g - |γ|) * (normSq (x 0) + normSq (x 1))
          + |γ| * normSq (x 0 - (I * (if 0 ≤ γ then 1 else -1)) * x 1)) : ℝ) : ℂ) := by
    have hγ : (γ : ℂ) = ((|γ| : ℝ) : ℂ) * (if 0 ≤ γ then 1 else -1) := by
      split_ifs with h0
      · rw [abs_of_nonneg h0, mul_one]
      · rw [abs_of_neg (not_le.mp h0)]
        push_cast
        ring
    set σ : ℂ := if 0 ≤ γ then 1 else -1 with hσ
    have hσ2 : σ * σ = 1 := by
      rw [hσ]
      split_ifs <;> ring
    have hσc : (starRingEnd ℂ) σ = σ := by
      rw [hσ]
      split_ifs <;> simp
    simp only [dotProduct, mulVec, gainLossMetric, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, cons_val', Pi.star_apply, ← starRingEnd_apply]
    push_cast
    simp only [normSq_eq_conj_mul_self, map_sub, map_mul, conj_I, hσc]
    rw [hγ]
    linear_combination ((|γ| : ℝ) : ℂ) * (starRingEnd ℂ (x 1) * x 1) * (σ * σ) * I_sq
      - ((|γ| : ℝ) : ℂ) * (starRingEnd ℂ (x 1) * x 1) * hσ2
  rw [key, zero_lt_real]
  have hpos : 0 < normSq (x 0) + normSq (x 1) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have := normSq_pos.mpr hi
    fin_cases i
    · exact add_pos_of_pos_of_nonneg this (normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) this
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hpos)
    (mul_nonneg (abs_nonneg _) (normSq_nonneg _))

/-- For `|γ| < g` the matrix is diagonalizable with real eigenvalues. -/
theorem hasRealDiagonalization_gainLossMatrix {γ g : ℝ} (h : |γ| < g) :
    HasRealDiagonalization (gainLossMatrix γ g) :=
  (hasRealDiagonalization_iff_exists_posDef _).mpr
    ⟨_, posDef_gainLossMetric h, gainLossMetric_mul γ g⟩

/-! ### Around the exceptional point -/

/-- The loss rate on a circle of radius `‖ε‖` around the exceptional point `γ = g`. -/
noncomputable def encircling (g ε : ℂ) (φ : ℝ) : ℂ := g + ε * exp (φ * I)

/-- **The splitting grows like the square root of the distance** `‖ε‖` from the exceptional
point. -/
theorem norm_sq_splitting {g ε E : ℂ} {φ : ℝ}
    (h : E ^ 2 = g ^ 2 - encircling g ε φ ^ 2) :
    ‖E‖ ^ 2 = ‖ε‖ * ‖2 * g + ε * exp (φ * I)‖ := by
  rw [← norm_pow, h, encircling,
    show g ^ 2 - (g + ε * exp (φ * I)) ^ 2 = -(ε * exp (φ * I) * (2 * g + ε * exp (φ * I))) by
      ring, norm_neg, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- There is a continuous choice of one eigenvalue along the circle, and it comes back with the
opposite sign. -/
theorem exists_continuous_splitting {g ε : ℂ} (hε : ε ≠ 0) (h : ‖ε‖ < 2 * ‖g‖) :
    ∃ E : ℝ → ℂ, Continuous E ∧ (∀ φ, E φ ^ 2 = g ^ 2 - encircling g ε φ ^ 2) ∧
      (∀ φ, E φ ≠ 0) ∧ E (2 * Real.pi) = -E 0 := by
  have hg : g ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg ε])
  have h2g : (2 : ℂ) * g ≠ 0 := mul_ne_zero two_ne_zero hg
  set z : ℝ → ℂ := fun φ => 1 + ε / (2 * g) * exp (φ * I) with hz
  have hzs : ∀ φ, z φ ∈ slitPlane := fun φ => by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 : ‖ε / (2 * g) * exp (φ * I)‖ < 1 := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_mul, RCLike.norm_ofNat,
        div_lt_one (mul_pos two_pos (norm_pos_iff.mpr hg))]
      exact h
    have h2 := (abs_lt.mp ((abs_re_le_norm _).trans_lt h1)).1
    simp only [hz, add_re, one_re]
    linarith
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-(2 * g * ε))
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, mul_zero, neg_eq_zero] at hs
    exact mul_ne_zero h2g hε hs
  set E : ℝ → ℂ := fun φ => s * exp (φ / 2 * I) * exp (log (z φ) / 2) with hE
  refine ⟨E, ?_, fun φ => ?_,
    fun φ => mul_ne_zero (mul_ne_zero hs0 (exp_ne_zero _)) (exp_ne_zero _), ?_⟩
  · have hzc : Continuous z := by
      rw [hz]
      fun_prop
    have hlog : Continuous fun φ => log (z φ) := hzc.clog hzs
    rw [hE]
    fun_prop
  · have h1 : exp (log (z φ) / 2) ^ 2 = z φ := by
      rw [← exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        exp_log (slitPlane_ne_zero (hzs φ))]
    have h2 : exp (φ / 2 * I) ^ 2 = exp (φ * I) := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hE, mul_pow, mul_pow, h1, h2, encircling, sq s, ← hs, hz]
    field_simp
    ring
  · have h1 : z (2 * Real.pi) = z 0 := by
      simp only [hz, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, ofReal_zero, zero_mul, exp_zero]
    have h2 : exp ((2 * Real.pi : ℝ) / 2 * I) = -1 := by
      rw [show ((2 * Real.pi : ℝ) : ℂ) / 2 * I = Real.pi * I by push_cast; ring, exp_pi_mul_I]
    simp only [hE, h1, h2, ofReal_zero, zero_div, zero_mul, exp_zero]
    ring

/-- **Going once around the exceptional point exchanges the two eigenvalues**: every continuous
choice `E φ` of an eigenvalue of `K(γ(φ))` ends with `E (2π) = -E 0 ≠ E 0`. -/
theorem splitting_exchanged {g ε : ℂ} (hε : ε ≠ 0) (h : ‖ε‖ < 2 * ‖g‖) {E : ℝ → ℂ}
    (hc : Continuous E) (hE : ∀ φ, E φ ^ 2 = g ^ 2 - encircling g ε φ ^ 2) :
    E (2 * Real.pi) = -E 0 ∧ E (2 * Real.pi) ≠ E 0 := by
  obtain ⟨F, hFc, hF, hF0, hFπ⟩ := exists_continuous_splitting hε h
  have key : E (2 * Real.pi) = -E 0 ∧ E 0 ≠ 0 := by
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hc.continuousOn hFc.continuousOn
      (fun φ _ => (hE φ).trans (hF φ).symm) (fun {φ} _ => hF0 φ) with h1 | h1
    · rw [h1 (mem_univ _), h1 (mem_univ _)]
      exact ⟨hFπ, hF0 0⟩
    · rw [h1 (mem_univ _), h1 (mem_univ _), Pi.neg_apply, Pi.neg_apply, hFπ]
      exact ⟨rfl, neg_ne_zero.mpr (hF0 0)⟩
  refine ⟨key.1, fun h1 => key.2 ?_⟩
  rw [key.1] at h1
  exact CharZero.neg_eq_self_iff.mp h1

end PhysicsMath.CondensedMatter.NonHermitian
