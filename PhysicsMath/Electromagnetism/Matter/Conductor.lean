module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.Matter.Macroscopic
public import PhysicsMath.Optics.Interfaces.Energy
public import PhysicsMath.Optics.Interfaces.Normal

/-!
# Conductors: charge relaxation, the skin effect and Joule heat

A homogeneous conductor with `D = εE`, `B = μH` and Ohm's law `j = σE`. A free charge density in
it decays as `exp(-σt/ε)`. A plane wave `exp(i(kz - ωt))` has `k² = μεω² + iμσω`; the root with
`Im k > 0` decays with the skin depth `1/Im k`, and the energy that enters through the surface
`z = 0` of the half-space `z > 0` is dissipated as heat `∫ σ|E|²`.

## Physical assumptions
- The macroscopic Maxwell equations (`Macroscopic.lean`).
- **Linear response** `D = εE`, `B = μH` and **Ohm's law** `j = σE`, with constants `ε, μ, σ`.
  These are properties of the material, inputs. Dispersion of `ε, μ, σ` is not described.
- For the plane waves: no free charge density.

## Main definitions
- `IsConductorSolution`, `conductorWavenumber`

## Main results
- `charge_relaxation`: `ρ(t, x) = ρ(0, x) exp(-σt/ε)`
- `isConductorSolution_planeWave_iff`: plane waves and the dispersion relation
- `conductorWavenumber_sq`, `eq_conductorWavenumber`, `norm_conductorField`
- `tendsto_skinDepth`: `Im k / √(μσω/2) → 1` as `σ → ∞`
- `flux_eq_dissipation`: the time averaged flux through the surface is the dissipated power

## References
- J. D. Jackson, *Classical Electrodynamics*, §5.18, §8.1
-/

@[expose] public section

open MeasureTheory Filter Set Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Optics.Interfaces
open scoped Topology Real ComplexConjugate

namespace PhysicsMath.Electromagnetism.Matter

/-! ### Relaxation of free charge -/

/-- **Charge relaxation**: in a homogeneous conductor the free charge density `ρ = ∇·(εE)` decays
as `exp(-σt/ε)`. The only equation used is `∇×H - ∂_t(εE) = σE`, for `C²` fields. -/
theorem charge_relaxation {ε σ : ℝ} (hε : ε ≠ 0) {E H : Field} (hE : ContDiff ℝ 2 E)
    (hH : ContDiff ℝ 2 H)
    (ampere : ∀ x i, spatialCurl H x i - partialDeriv 0 (fun y => (ε • E) y i) x = σ * E x i)
    (x : FourVector) :
    spatialDiv (ε • E) x
      = spatialDiv (ε • E) (Function.update x 0 0) * Real.exp (-(σ / ε) * x 0) := by
  have hD : ContDiff ℝ 2 (ε • E) := hE.const_smul ε
  have hDc : ∀ i, ContDiff ℝ 2 fun y => (ε • E) y i := contDiff_pi.1 hD
  have hHc : ∀ i, ContDiff ℝ 2 fun y => H y i := contDiff_pi.1 hH
  have hdD : ∀ (μ : Fin 4) (i : Fin 3), Differentiable ℝ (partialDeriv μ fun y => (ε • E) y i) :=
    fun μ i => (contDiff_partialDeriv (n := 1) (hDc i)).differentiable one_ne_zero
  have hdH : ∀ (μ : Fin 4) (i : Fin 3), Differentiable ℝ (partialDeriv μ fun y => H y i) :=
    fun μ i => (contDiff_partialDeriv (n := 1) (hHc i)).differentiable one_ne_zero
  have hρ : Differentiable ℝ (spatialDiv (ε • E)) :=
    Differentiable.fun_sum fun i _ => hdD i.succ i
  -- The continuity equation.
  have hcont : ∀ y, partialDeriv 0 (spatialDiv (ε • E)) y = -(σ / ε) * spatialDiv (ε • E) y := by
    intro y
    have h1 : partialDeriv 0 (spatialDiv (ε • E)) y
        = spatialDiv (fun z i => partialDeriv 0 (fun w => (ε • E) w i) z) y := by
      unfold spatialDiv
      rw [partialDeriv_sum (f := fun (i : Fin 3) z => partialDeriv i.succ (fun w => (ε • E) w i) z)
        fun i _ => hdD i.succ i y]
      exact Finset.sum_congr rfl fun i _ => partialDeriv_comm (hDc i) _ _ _
    have hcurl : ∀ i : Fin 3, Differentiable ℝ fun z => spatialCurl H z i := by
      intro i
      fin_cases i <;> exact (hdH _ _).sub (hdH _ _)
    have h2 : (fun z i => partialDeriv 0 (fun w => (ε • E) w i) z)
        = fun z i => spatialCurl H z i - (σ / ε) * (ε • E) z i := by
      funext z i
      have := ampere z i
      have he : σ / ε * (ε • E) z i = σ * E z i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [he]
      linear_combination -this
    have h3 : spatialDiv (fun z i => spatialCurl H z i - (σ / ε) * (ε • E) z i) y
        = spatialDiv (spatialCurl H) y - (σ / ε) * spatialDiv (ε • E) y := by
      have hdi : ∀ i, DifferentiableAt ℝ (fun z => (ε • E) z i) y := fun i =>
        (hDc i).differentiable two_ne_zero y
      unfold spatialDiv
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_sub (hcurl i y) ((hdi i).const_mul _), partialDeriv_const_mul _ (hdi i)]
    rw [h1, h2, h3, spatialDiv_spatialCurl hH]
    ring
  -- Integrate along the time line through `x`.
  set p : ℝ → FourVector := fun t => Function.update x 0 t with hp
  have hline : ∀ t, HasDerivAt p (Pi.single 0 1) t := fun t => hasDerivAt_update x 0 t
  set f : ℝ → ℝ := fun t => spatialDiv (ε • E) (p t) * Real.exp (σ / ε * t) with hf
  have hd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h1 := (hρ (p t)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := ((hasDerivAt_id t).const_mul (σ / ε)).exp
    refine (h1.mul h2).congr_deriv ?_
    have e : fderiv ℝ (spatialDiv (ε • E)) (p t) (Pi.single 0 1)
        = -(σ / ε) * spatialDiv (ε • E) (p t) := by
      rw [← hcont (p t), partialDeriv]
    simp only [e, Function.comp_apply, id_eq]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (x 0) 0
  have hpx : p (x 0) = x := Function.update_eq_self 0 x
  simp only [hf, hpx, mul_zero, Real.exp_zero, mul_one] at hc
  have h0 : p 0 = Function.update x 0 0 := rfl
  rw [← h0, ← hc, mul_assoc, ← Real.exp_add, show σ / ε * x 0 + -(σ / ε) * x 0 = 0 by ring,
    Real.exp_zero, mul_one]

/-! ### Fields in a conductor -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Maxwell's equations in a homogeneous conductor without free charge density:
`∇·(εE) = 0`, `∇×H - ∂_t(εE) = σE`, `∇·(μH) = 0`, `∇×E + ∂_t(μH) = 0`. -/
structure IsConductorSolution (ε μ σ : ℝ) (E H : VectorField V) : Prop where
  gauss : ∀ x, ε • divergence E x = 0
  ampere : ∀ x i, curl H x i - ε • partialDeriv 0 (fun y => E y i) x = σ • E x i
  gauss_magnetism : ∀ x, μ • divergence H x = 0
  faraday : ∀ x i, curl E x i + μ • partialDeriv 0 (fun y => H y i) x = 0

/-- The equations are real-linear: the real part of a complex solution is a solution. -/
theorem IsConductorSolution.map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ε μ σ : ℝ} {E H : VectorField V} (h : IsConductorSolution ε μ σ E H)
    (hE : Differentiable ℝ E) (hH : Differentiable ℝ H) (L : V →L[ℝ] W) :
    IsConductorSolution ε μ σ (mapField L E) (mapField L H) := by
  have hdE : ∀ (i : Fin 3) (ν : Fin 4) (x : FourVector),
      partialDeriv ν (fun y => mapField L E y i) x = L (partialDeriv ν (fun y => E y i) x) :=
    fun i ν x => partialDeriv_clm_comp L (differentiable_pi.1 hE i x) ν
  have hdH : ∀ (i : Fin 3) (ν : Fin 4) (x : FourVector),
      partialDeriv ν (fun y => mapField L H y i) x = L (partialDeriv ν (fun y => H y i) x) :=
    fun i ν x => partialDeriv_clm_comp L (differentiable_pi.1 hH i x) ν
  have hcE : ∀ x i, curl (mapField L E) x i = L (curl E x i) := fun x i => by
    fin_cases i <;> simp [curl, hdE]
  have hcH : ∀ x i, curl (mapField L H) x i = L (curl H x i) := fun x i => by
    fin_cases i <;> simp [curl, hdH]
  refine ⟨fun x => ?_, fun x i => ?_, fun x => ?_, fun x i => ?_⟩
  · have hv : divergence (mapField L E) x = L (divergence E x) := by
      simp only [divergence, hdE, map_sum]
    rw [hv, ← map_smul, h.gauss, map_zero]
  · rw [hcH, hdE, ← map_smul, ← map_sub, h.ampere, map_smul]
    rfl
  · have hv : divergence (mapField L H) x = L (divergence H x) := by
      simp only [divergence, hdH, map_sum]
    rw [hv, ← map_smul, h.gauss_magnetism, map_zero]
  · rw [hcE, hdH, ← map_smul, ← map_add, h.faraday, map_zero]

/-- The wave `E = E₀ e^{i(kz - ωt)} e_x`. -/
noncomputable def waveE (k : ℂ) (ω : ℝ) (E₀ : ℂ) : VectorField ℂ :=
  planeWave ![0, 0, k] ω ![E₀, 0, 0]

/-- The wave `H = H₀ e^{i(kz - ωt)} e_y`. -/
noncomputable def waveH (k : ℂ) (ω : ℝ) (H₀ : ℂ) : VectorField ℂ :=
  planeWave ![0, 0, k] ω ![0, H₀, 0]

/-- **Plane waves in a conductor**: the fields solve the equations exactly if `H₀ = k E₀/(μω)` and
`k² = μεω² + iμσω` (the latter unless `E₀ = 0`). -/
theorem isConductorSolution_planeWave_iff {ε μ σ ω : ℝ} (hμ : μ ≠ 0) (hω : ω ≠ 0)
    (k E₀ H₀ : ℂ) :
    IsConductorSolution ε μ σ (waveE k ω E₀) (waveH k ω H₀) ↔
      H₀ = k * E₀ / (μ * ω) ∧ k ^ 2 * E₀ = (μ * ε * ω ^ 2 + I * (μ * σ * ω)) * E₀ := by
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  set φ := phase ![0, 0, k] ω with hφ
  have hφ0 : ∀ x, φ x ≠ 0 := fun x => phase_ne_zero _ _ _
  have hcE : ∀ x i, curl (waveE k ω E₀) x i = I * φ x * (![0, k * E₀, 0] : Fin 3 → ℂ) i := by
    intro x i
    rw [waveE, curl_planeWave]
    fin_cases i <;> simp [cross_apply, hφ]
  have hcH : ∀ x i, curl (waveH k ω H₀) x i = I * φ x * (![-(k * H₀), 0, 0] : Fin 3 → ℂ) i := by
    intro x i
    rw [waveH, curl_planeWave]
    fin_cases i <;> simp [cross_apply, hφ]
  have hdE : ∀ x i, partialDeriv 0 (fun y => waveE k ω E₀ y i) x
      = (![E₀, 0, 0] : Fin 3 → ℂ) i * φ x * -(I * ω) := by
    intro x i
    rw [waveE, partialDeriv_planeWave, phaseExponent_single_zero]
  have hdH : ∀ x i, partialDeriv 0 (fun y => waveH k ω H₀ y i) x
      = (![0, H₀, 0] : Fin 3 → ℂ) i * φ x * -(I * ω) := by
    intro x i
    rw [waveH, partialDeriv_planeWave, phaseExponent_single_zero]
  have hgE : ∀ x, divergence (waveE k ω E₀) x = 0 := fun x => by
    rw [waveE, divergence_planeWave]
    simp [dotProduct, Fin.sum_univ_three]
  have hgH : ∀ x, divergence (waveH k ω H₀) x = 0 := fun x => by
    rw [waveH, divergence_planeWave]
    simp [dotProduct, Fin.sum_univ_three]
  have hF : ∀ x, curl (waveE k ω E₀) x 1 + μ • partialDeriv 0 (fun y => waveH k ω H₀ y 1) x
      = I * φ x * (k * E₀ - μ * ω * H₀) := by
    intro x
    rw [hcE, hdH]
    simp only [Matrix.cons_val, real_smul]
    ring
  have hA : ∀ x, curl (waveH k ω H₀) x 0 - ε • partialDeriv 0 (fun y => waveE k ω E₀ y 0) x
      - σ • waveE k ω E₀ x 0 = φ x * (-(I * k * H₀) + I * ω * ε * E₀ - σ * E₀) := by
    intro x
    rw [hcH, hdE]
    have h0 : waveE k ω E₀ x 0 = E₀ * φ x := by simp [waveE, planeWave, hφ]
    simp only [h0, Matrix.cons_val, real_smul]
    ring
  have key : H₀ = k * E₀ / (μ * ω) → ((-(I * k * H₀) + I * ω * ε * E₀ - σ * E₀ = 0)
      ↔ k ^ 2 * E₀ = (μ * ε * ω ^ 2 + I * (μ * σ * ω)) * E₀) := by
    intro hH
    have e : -(I * k * H₀) + I * ω * ε * E₀ - σ * E₀
        = -(I / (μ * ω)) * (k ^ 2 * E₀ - (μ * ε * ω ^ 2 + I * (μ * σ * ω)) * E₀) := by
      rw [hH]
      field_simp
      ring_nf
      rw [I_sq]
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    exact or_iff_right (neg_ne_zero.2 (div_ne_zero I_ne_zero (mul_ne_zero hμ' hω')))
  have hHiff : k * E₀ - μ * ω * H₀ = 0 ↔ H₀ = k * E₀ / (μ * ω) := by
    rw [sub_eq_zero, eq_div_iff (mul_ne_zero hμ' hω'), mul_comm H₀]
    exact eq_comm
  constructor
  · intro h
    have h1 := h.faraday 0 1
    rw [hF, mul_eq_zero, or_iff_right (mul_ne_zero I_ne_zero (hφ0 0)), hHiff] at h1
    have h2 := sub_eq_zero.2 (h.ampere 0 0)
    rw [hA, mul_eq_zero, or_iff_right (hφ0 0)] at h2
    exact ⟨h1, (key h1).1 h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => by rw [hgE, smul_zero], fun x i => ?_, fun x => by rw [hgH, smul_zero],
      fun x i => ?_⟩
    · fin_cases i
      · refine sub_eq_zero.1 ?_
        simp only [Fin.zero_eta]
        rw [hA, (key h1).2 h2, mul_zero]
      · simp [hcH, waveE, planeWave]
      · simp [hcH, waveE, planeWave]
    · fin_cases i
      · simp [hcE, hdH]
      · simp only [Fin.mk_one]
        rw [hF, hHiff.2 h1, mul_zero]
      · simp [hcE, hdH]

/-! ### The wave number and the skin depth -/

/-- `Re k = √(μω/2 (√(ε²ω² + σ²) + εω))`. -/
noncomputable def waveNumberRe (ε μ σ ω : ℝ) : ℝ :=
  √(μ * ω / 2 * (√((ε * ω) ^ 2 + σ ^ 2) + ε * ω))

/-- `Im k = √(μω/2 (√(ε²ω² + σ²) - εω))`, the inverse skin depth. -/
noncomputable def waveNumberIm (ε μ σ ω : ℝ) : ℝ :=
  √(μ * ω / 2 * (√((ε * ω) ^ 2 + σ ^ 2) - ε * ω))

/-- The root of `k² = μεω² + iμσω` with positive real and imaginary parts. -/
noncomputable def conductorWavenumber (ε μ σ ω : ℝ) : ℂ :=
  ⟨waveNumberRe ε μ σ ω, waveNumberIm ε μ σ ω⟩

section

variable {ε μ σ ω : ℝ}

theorem abs_le_sqrt_add_sq (a σ : ℝ) : |a| ≤ √(a ^ 2 + σ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg σ))

theorem waveNumberRe_sq (hμ : 0 ≤ μ) (hω : 0 ≤ ω) :
    waveNumberRe ε μ σ ω ^ 2 = μ * ω / 2 * (√((ε * ω) ^ 2 + σ ^ 2) + ε * ω) := by
  refine Real.sq_sqrt (mul_nonneg (by positivity) ?_)
  have h := (neg_le_abs (ε * ω)).trans (abs_le_sqrt_add_sq (ε * ω) σ)
  linarith

theorem waveNumberIm_sq (hμ : 0 ≤ μ) (hω : 0 ≤ ω) :
    waveNumberIm ε μ σ ω ^ 2 = μ * ω / 2 * (√((ε * ω) ^ 2 + σ ^ 2) - ε * ω) := by
  refine Real.sq_sqrt (mul_nonneg (by positivity) ?_)
  have h := (le_abs_self (ε * ω)).trans (abs_le_sqrt_add_sq (ε * ω) σ)
  linarith

theorem waveNumberRe_mul_im (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hσ : 0 ≤ σ) :
    waveNumberRe ε μ σ ω * waveNumberIm ε μ σ ω = μ * σ * ω / 2 := by
  have hr : 0 ≤ waveNumberRe ε μ σ ω := Real.sqrt_nonneg _
  have hi : 0 ≤ waveNumberIm ε μ σ ω := Real.sqrt_nonneg _
  have hn : 0 ≤ μ * σ * ω / 2 := by positivity
  refine (sq_eq_sq₀ (mul_nonneg hr hi) hn).1 ?_
  have hs : √((ε * ω) ^ 2 + σ ^ 2) ^ 2 = (ε * ω) ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_pow, waveNumberRe_sq hμ hω, waveNumberIm_sq hμ hω]
  linear_combination (μ * ω / 2) ^ 2 * hs

/-- **The dispersion relation** `k² = μεω² + iμσω`. -/
theorem conductorWavenumber_sq (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hσ : 0 ≤ σ) :
    conductorWavenumber ε μ σ ω ^ 2 = μ * ε * ω ^ 2 + I * (μ * σ * ω) := by
  have h1 : waveNumberRe ε μ σ ω ^ 2 - waveNumberIm ε μ σ ω ^ 2 = μ * ε * ω ^ 2 := by
    rw [waveNumberRe_sq hμ hω, waveNumberIm_sq hμ hω]
    ring
  have h2 := waveNumberRe_mul_im (ε := ε) hμ hω hσ
  apply Complex.ext
  · simp only [conductorWavenumber, sq, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_im] at h1 ⊢
    linear_combination h1
  · simp only [conductorWavenumber, sq, mul_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_im]
    linear_combination 2 * h2

theorem waveNumberIm_pos (hμ : 0 < μ) (hω : 0 < ω) (hσ : 0 < σ) : 0 < waveNumberIm ε μ σ ω := by
  refine Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 ?_))
  refine (le_abs_self (ε * ω)).trans_lt ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (pow_pos hσ 2))

/-- The decaying wave is unique: the only root of the dispersion relation with `Im k > 0`. -/
theorem eq_conductorWavenumber (hμ : 0 < μ) (hω : 0 < ω) (hσ : 0 < σ) {k : ℂ}
    (hk : k ^ 2 = μ * ε * ω ^ 2 + I * (μ * σ * ω)) (him : 0 < k.im) :
    k = conductorWavenumber ε μ σ ω := by
  rw [← conductorWavenumber_sq hμ.le hω.le hσ.le] at hk
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 hk).resolve_right fun h => ?_
  have h' := waveNumberIm_pos (ε := ε) hμ hω hσ
  rw [h, neg_im] at him
  simp only [conductorWavenumber] at him
  linarith

/-- **The skin effect**: the amplitude decays as `exp(-z Im k)`, by a factor `e` over the skin
depth `1/Im k`. -/
theorem norm_waveE (k : ℂ) (ω : ℝ) (E₀ : ℂ) (x : FourVector) :
    ‖waveE k ω E₀ x 0‖ = ‖E₀‖ * Real.exp (-(k.im * x 3)) := by
  simp [waveE, planeWave, phase, phaseExponent_apply, Complex.norm_exp]

/-- **The good conductor**: for `σ → ∞` at fixed `ω`, `Im k / √(μσω/2) → 1`, so the skin depth is
asymptotically `√(2/(μσω))`. -/
theorem tendsto_skinDepth (ε : ℝ) (hμ : 0 < μ) (hω : 0 < ω) :
    Tendsto (fun σ => waveNumberIm ε μ σ ω / √(μ * σ * ω / 2)) atTop (𝓝 1) := by
  set f : ℝ → ℝ := fun σ => √(√((ε * ω / σ) ^ 2 + 1) - ε * ω / σ) with hf
  have hlim : Tendsto f atTop (𝓝 1) := by
    have h0 : Tendsto (fun σ : ℝ => ε * ω / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := (((h0.pow 2).add_const 1).sqrt.sub h0).sqrt
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hn : 0 < μ * σ * ω / 2 := by positivity
  have h1 : √((ε * ω / σ) ^ 2 + 1) = √((ε * ω) ^ 2 + σ ^ 2) / σ := by
    have e : (ε * ω / σ) ^ 2 + 1 = ((ε * ω) ^ 2 + σ ^ 2) / σ ^ 2 := by
      field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have h2 : μ * ω / 2 * (√((ε * ω) ^ 2 + σ ^ 2) - ε * ω)
      = μ * σ * ω / 2 * (√((ε * ω / σ) ^ 2 + 1) - ε * ω / σ) := by
    rw [h1]
    field_simp
  rw [waveNumberIm, h2, Real.sqrt_mul hn.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hn).ne']

/-! ### Energy -/

/-- The time average over a period `2π/ω`. -/
noncomputable def timeAverage (ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω, f t

theorem wave_at_depth (k : ℂ) (ω : ℝ) (A : ℂ) (t z : ℝ) :
    A * phase ![0, 0, k] ω ![t, 0, 0, z] = A * exp (I * k * z) * exp (-(I * ω * t)) := by
  rw [phase, phaseExponent_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  simp [Matrix.cons_val]
  ring

/-- The time averaged energy flux `⟨E_x H_y⟩` of the real fields at the depth `z`. -/
noncomputable def averageFlux (k : ℂ) (ω : ℝ) (E₀ H₀ : ℂ) (z : ℝ) : ℝ :=
  timeAverage ω fun t => (waveE k ω E₀ ![t, 0, 0, z] 0).re * (waveH k ω H₀ ![t, 0, 0, z] 1).re

/-- The time averaged power `⟨σ E²⟩` of the real field per volume, at the depth `z`. -/
noncomputable def averageHeat (σ : ℝ) (k : ℂ) (ω : ℝ) (E₀ : ℂ) (z : ℝ) : ℝ :=
  timeAverage ω fun t => σ * (waveE k ω E₀ ![t, 0, 0, z] 0).re ^ 2

theorem averageFlux_eq (hω : ω ≠ 0) (k : ℂ) (E₀ H₀ : ℂ) (z : ℝ) :
    averageFlux k ω E₀ H₀ z
      = (E₀ * conj H₀).re / 2 * Real.exp (-(2 * k.im * z)) := by
  have hE : ∀ t : ℝ, waveE k ω E₀ ![t, 0, 0, z] 0
      = E₀ * exp (I * k * z) * exp (-(I * ω * t)) := fun t => by
    rw [← wave_at_depth]
    simp [waveE, planeWave]
  have hH : ∀ t : ℝ, waveH k ω H₀ ![t, 0, 0, z] 1
      = H₀ * exp (I * k * z) * exp (-(I * ω * t)) := fun t => by
    rw [← wave_at_depth]
    simp [waveH, planeWave]
  have h := timeAverage_re_mul_re hω (E₀ * exp (I * k * z)) (H₀ * exp (I * k * z))
  have hc : (E₀ * exp (I * k * z)) * conj (H₀ * exp (I * k * z))
      = (E₀ * conj H₀) * (Real.exp (-(2 * k.im * z)) : ℂ) := by
    have he : exp (I * k * z) * conj (exp (I * k * z)) = (Real.exp (-(2 * k.im * z)) : ℂ) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      apply Complex.ext
      · simp
        ring
      · simp
    rw [map_mul, ← he]
    ring
  unfold averageFlux timeAverage
  simp only [hE, hH]
  rw [h, hc, re_mul_ofReal]
  ring

theorem averageHeat_eq (hω : ω ≠ 0) (σ : ℝ) (k : ℂ) (E₀ : ℂ) (z : ℝ) :
    averageHeat σ k ω E₀ z = σ * ‖E₀‖ ^ 2 / 2 * Real.exp (-(2 * k.im * z)) := by
  have h := averageFlux_eq hω k E₀ E₀ z
  have hH : ∀ t : ℝ, waveH k ω E₀ ![t, 0, 0, z] 1 = waveE k ω E₀ ![t, 0, 0, z] 0 :=
    fun t => by simp [waveH, waveE, planeWave]
  have hc : (E₀ * conj E₀).re = ‖E₀‖ ^ 2 := by
    rw [Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq]
  have e : averageHeat σ k ω E₀ z = σ * averageFlux k ω E₀ E₀ z := by
    unfold averageHeat averageFlux timeAverage
    simp only [hH, ← sq, intervalIntegral.integral_const_mul]
    ring
  rw [e, h, hc]
  ring

/-- **Joule heat**: the time averaged energy flux through the surface `z = 0` into the conductor is
the heat `σ⟨E²⟩` produced in the half-space `z > 0`, per unit area. -/
theorem flux_eq_dissipation (hμ : 0 < μ) (hω : 0 < ω) (hσ : 0 < σ) (E₀ : ℂ) :
    averageFlux (conductorWavenumber ε μ σ ω) ω E₀
        (conductorWavenumber ε μ σ ω * E₀ / (μ * ω)) 0
      = ∫ z in Ioi (0 : ℝ), averageHeat σ (conductorWavenumber ε μ σ ω) ω E₀ z := by
  set k := conductorWavenumber ε μ σ ω with hk
  have hβ : 0 < k.im := waveNumberIm_pos hμ hω hσ
  have hab : k.re * k.im = μ * σ * ω / 2 := waveNumberRe_mul_im hμ.le hω.le hσ.le
  have hflux : (E₀ * conj (k * E₀ / (μ * ω))).re = ‖E₀‖ ^ 2 * k.re / (μ * ω) := by
    have e : E₀ * conj (k * E₀ / (μ * ω))
        = ((‖E₀‖ ^ 2 / (μ * ω) : ℝ) : ℂ) * conj k := by
      have h : E₀ * conj E₀ = ((‖E₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [map_div₀, map_mul, map_mul, conj_ofReal, conj_ofReal, ofReal_div, ← h, ofReal_mul]
      ring
    rw [e, re_ofReal_mul, conj_re]
    ring
  have hint : ∫ z in Ioi (0 : ℝ), Real.exp (-(2 * k.im * z)) = (2 * k.im)⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -(2 * k.im)) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h
    simp only [h]
    rw [neg_div_neg_eq, one_div]
  simp only [averageHeat_eq hω.ne']
  rw [averageFlux_eq hω.ne', integral_const_mul, hint, hflux, mul_zero, neg_zero, Real.exp_zero,
    mul_one]
  have hβ' := hβ.ne'
  have hμ' := hμ.ne'
  have hω' := hω.ne'
  field_simp
  linear_combination (2 * ‖E₀‖ ^ 2) * hab

end

end PhysicsMath.Electromagnetism.Matter
