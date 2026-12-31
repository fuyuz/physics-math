module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Optics.Interfaces.Energy

/-!
# Polarization of light: the Jones vector and Stokes' parameters

A plane wave that runs along `z` has the electric field `(x, y, 0) e^{i(kz - ωt)}`. Its complex
amplitude `ψ = (x, y) ∈ ℂ²` (the Jones vector) describes the polarization. Stokes' parameters are
`S₀ = |x|² + |y|²` and `S = (|x|² - |y|², 2 Re x̄y, 2 Im x̄y)`. The vectors `S/S₀` form the sphere
of Poincaré.

## Physical assumptions
Those of `Optics/Interfaces/`: Maxwell's equations in a homogeneous, isotropic, transparent medium
with `D = εE` and `B = μH`.

Not covered: beams of finite width, other directions of propagation than `z`.

## Main results
- `isWave_jones`, `normalFlux_jones`: every Jones vector is a wave, and `S₀` measures its flux
- `stokes_dotProduct_self`: `|S| = S₀`
- `stokes_eq_iff`: two amplitudes have the same `S` exactly if they differ by a phase
- `exists_stokes_eq`: every vector `S` occurs
- `normSq_jonesInner`: `|⟨φ|ψ⟩|² = (S₀(φ) S₀(ψ) + S(φ)·S(ψ))/2`
- `jonesInner_eq_zero_iff`: opposite points of the sphere are orthogonal polarizations
- `isLinear_iff`, `isCircular_iff`: linear polarizations are the equator, circular ones the poles

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- R. C. Jones, *A New Calculus for the Treatment of Optical Systems I*, J. Opt. Soc. Am. **31**,
  488 (1941)
-/

@[expose] public section

open Complex PhysicsMath.Optics.Interfaces
open scoped Matrix ComplexConjugate

namespace PhysicsMath.Optics.Polarization

/-- A **Jones vector**: the complex amplitudes of `E_x` and `E_y` of a wave along `z`. -/
abbrev Jones := Fin 2 → ℂ

/-- Stokes' parameter `S₀ = |x|² + |y|²`, the intensity. -/
noncomputable def intensity (ψ : Jones) : ℝ := normSq (ψ 0) + normSq (ψ 1)

/-- **Stokes' parameters** `(S₁, S₂, S₃) = (|x|² - |y|², 2 Re x̄y, 2 Im x̄y)`. -/
noncomputable def stokes (ψ : Jones) : Fin 3 → ℝ :=
  ![normSq (ψ 0) - normSq (ψ 1), 2 * (conj (ψ 0) * ψ 1).re, 2 * (conj (ψ 0) * ψ 1).im]

/-- The scalar product `⟨φ|ψ⟩` of two Jones vectors. -/
noncomputable def jonesInner (φ ψ : Jones) : ℂ := conj (φ 0) * ψ 0 + conj (φ 1) * ψ 1

/-- The Jones vector `(cos α, sin α)` of light that is polarized linearly at the angle `α`. -/
noncomputable def linearJones (α : ℝ) : Jones := ![(Real.cos α : ℂ), (Real.sin α : ℂ)]

theorem intensity_nonneg (ψ : Jones) : 0 ≤ intensity ψ :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem intensity_eq_zero_iff (ψ : Jones) : intensity ψ = 0 ↔ ψ = 0 := by
  rw [intensity, add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _), normSq_eq_zero,
    normSq_eq_zero, funext_iff, Fin.forall_fin_two]
  rfl

theorem intensity_smul (c : ℂ) (ψ : Jones) : intensity (c • ψ) = normSq c * intensity ψ := by
  simp only [intensity, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem stokes_smul (c : ℂ) (ψ : Jones) : stokes (c • ψ) = normSq c • stokes ψ := by
  have h : conj (c * ψ 0) * (c * ψ 1) = (normSq c : ℂ) * (conj (ψ 0) * ψ 1) := by
    rw [normSq_eq_conj_mul_self, map_mul]
    ring
  funext i
  fin_cases i
  · simp [stokes]
    ring
  all_goals simp [stokes, -map_mul, h]; ring

theorem intensity_linearJones (α : ℝ) : intensity (linearJones α) = 1 := by
  simp [intensity, linearJones, normSq_ofReal, -ofReal_cos, -ofReal_sin, ← sq]

theorem stokes_linearJones (α : ℝ) :
    stokes (linearJones α) = ![Real.cos (2 * α), Real.sin (2 * α), 0] := by
  funext i
  fin_cases i <;>
    simp [stokes, linearJones, normSq_ofReal, -ofReal_cos, -ofReal_sin, Real.cos_two_mul',
      Real.sin_two_mul, ← sq, mul_assoc]
  ring

/-! ### The wave -/

/-- The amplitude `(x, y, 0)` of the electric field. -/
def jonesField (ψ : Jones) : Fin 3 → ℂ := ![ψ 0, ψ 1, 0]

/-- The wave vector `(0, 0, nω)`. -/
noncomputable def axialWaveVector (M : Medium) (ω : ℝ) : Fin 3 → ℂ :=
  ![0, 0, ((M.index * ω : ℝ) : ℂ)]

/-- The amplitude `(k × E)/ω = n(-y, x, 0)` of the magnetic field. -/
noncomputable def jonesFieldB (M : Medium) (ψ : Jones) : Fin 3 → ℂ :=
  ![-(M.index : ℂ) * ψ 1, (M.index : ℂ) * ψ 0, 0]

/-- **Every Jones vector is a wave** along `z` that satisfies Maxwell's equations. -/
theorem isWave_jones (M : Medium) {ω : ℝ} (hω : ω ≠ 0) (ψ : Jones) :
    IsWave M (axialWaveVector M ω) ω (jonesField ψ) (jonesFieldB M ψ) := by
  have hk : axialWaveVector M ω ⬝ᵥ axialWaveVector M ω = M.ε * M.μ * ω ^ 2 := by
    have h : ((M.index : ℂ)) ^ 2 = M.ε * M.μ := by exact_mod_cast M.index_sq
    simp only [axialWaveVector, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    linear_combination (ω : ℂ) ^ 2 * h
  have h := isWave_of_transverse M (e := jonesField ψ) hω hk
    (by simp [axialWaveVector, jonesField, dotProduct, Fin.sum_univ_three])
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hb : (ω : ℂ)⁻¹ • (axialWaveVector M ω ⨯₃ jonesField ψ) = jonesFieldB M ψ := by
    funext i
    fin_cases i <;> simp [axialWaveVector, jonesField, jonesFieldB, cross_apply] <;> field_simp
  rwa [hb] at h

/-- The mean flux of energy along `z` is `n S₀/(2μ)`. -/
theorem normalFlux_jones (M : Medium) (ψ : Jones) :
    normalFlux M.μ (jonesField ψ) (jonesFieldB M ψ) = M.index / (2 * M.μ) * intensity ψ := by
  simp [normalFlux, jonesField, jonesFieldB, intensity, normSq_apply, ← ofReal_inv,
    div_eq_mul_inv]
  ring

/-! ### The sphere of Poincaré -/

/-- `|S| = S₀`. -/
theorem stokes_dotProduct_self (ψ : Jones) : stokes ψ ⬝ᵥ stokes ψ = intensity ψ ^ 2 := by
  simp only [stokes, intensity, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, normSq_apply,
    mul_re, mul_im, conj_re, conj_im]
  ring

/-- `|⟨φ|ψ⟩|² = (S₀(φ) S₀(ψ) + S(φ)·S(ψ))/2`. -/
theorem normSq_jonesInner (φ ψ : Jones) :
    normSq (jonesInner φ ψ)
      = (intensity φ * intensity ψ + stokes φ ⬝ᵥ stokes ψ) / 2 := by
  simp only [jonesInner, stokes, intensity, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, normSq_apply,
    add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- **Two amplitudes have the same Stokes parameters exactly if they differ by a phase.** -/
theorem stokes_eq_iff (φ ψ : Jones) : stokes φ = stokes ψ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  constructor
  swap
  · rintro ⟨c, hc, rfl⟩
    rw [stokes_smul, normSq_eq_norm_sq, hc, one_pow, one_smul]
  intro h
  have hI : intensity φ = intensity ψ := by
    have h2 := congrArg (fun s => s ⬝ᵥ s) h
    simp only [stokes_dotProduct_self] at h2
    exact (sq_eq_sq₀ (intensity_nonneg _) (intensity_nonneg _)).1 h2
  have h1 : normSq (φ 0) - normSq (φ 1) = normSq (ψ 0) - normSq (ψ 1) := by
    simpa [stokes] using congrFun h 0
  have h2 : conj (φ 0) * φ 1 = conj (ψ 0) * ψ 1 := by
    have hre := congrFun h 1
    have him := congrFun h 2
    simp only [stokes, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_zero] at hre him
    exact Complex.ext (by linarith) (by linarith)
  unfold intensity at hI
  have n0 : normSq (φ 0) = normSq (ψ 0) := by linarith
  have n1 : normSq (φ 1) = normSq (ψ 1) := by linarith
  have key : ∀ a b : ℂ, normSq a = normSq b → b ≠ 0 → ‖a / b‖ = 1 := by
    intro a b hab hb
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hb)]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hab
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hab
  by_cases h0 : ψ 0 = 0
  · have hφ0 : φ 0 = 0 := by rwa [h0, map_zero, normSq_eq_zero] at n0
    by_cases h10 : ψ 1 = 0
    · have hφ1 : φ 1 = 0 := by rwa [h10, map_zero, normSq_eq_zero] at n1
      refine ⟨1, norm_one, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, h10, hφ0, hφ1]
    · refine ⟨φ 1 / ψ 1, key _ _ n1 h10, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, hφ0, h10]
  · have hφ0 : φ 0 ≠ 0 := by
      intro hφ
      rw [hφ, map_zero, eq_comm, normSq_eq_zero] at n0
      exact h0 n0
    refine ⟨φ 0 / ψ 0, key _ _ n0 h0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    have hc : conj (φ 0) ≠ 0 := (map_ne_zero _).2 hφ0
    have e : conj (φ 0) * φ 0 = conj (ψ 0) * ψ 0 := by
      rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, n0]
    have e2 : conj (φ 0) * (φ 1 * ψ 0) = conj (φ 0) * (φ 0 * ψ 1) := by
      linear_combination ψ 0 * h2 - ψ 1 * e
    have e3 := mul_left_cancel₀ hc e2
    simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e3

/-- **Every point of the sphere occurs**: every vector `S` is the Stokes vector of an amplitude of
intensity `|S|`. -/
theorem exists_stokes_eq (S : Fin 3 → ℝ) :
    ∃ ψ : Jones, stokes ψ = S ∧ intensity ψ = √(S ⬝ᵥ S) := by
  suffices h : ∃ ψ : Jones, stokes ψ = S by
    obtain ⟨ψ, h⟩ := h
    refine ⟨ψ, h, ?_⟩
    rw [← h, stokes_dotProduct_self, Real.sqrt_sq (intensity_nonneg _)]
  set r := √(S ⬝ᵥ S) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 := by
    rw [hr, Real.sq_sqrt (by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (S 0), sq_nonneg (S 1), sq_nonneg (S 2)])]
    simp only [dotProduct, Fin.sum_univ_three, sq]
  by_cases h : 0 < r + S 0
  · set x := √((r + S 0) / 2) with hx
    have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hx2 : x ^ 2 = (r + S 0) / 2 := Real.sq_sqrt (by positivity)
    have e : conj (x : ℂ) * (((S 1 / (2 * x) : ℝ) : ℂ) + ((S 2 / (2 * x) : ℝ) : ℂ) * I)
        = ((S 1 / 2 : ℝ) : ℂ) + ((S 2 / 2 : ℝ) : ℂ) * I := by
      have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
      rw [conj_ofReal]
      push_cast
      field_simp
    have hn : normSq (((S 1 / (2 * x) : ℝ) : ℂ) + ((S 2 / (2 * x) : ℝ) : ℂ) * I)
        = (r - S 0) / 2 := by
      have h4 : (2 * x) ^ 2 = 2 * (r + S 0) := by linear_combination 4 * hx2
      rw [normSq_add_mul_I, div_pow, div_pow, ← add_div, h4, div_eq_div_iff (by positivity)
        two_ne_zero]
      linear_combination (-2 : ℝ) * hr2
    refine ⟨![(x : ℂ), ((S 1 / (2 * x) : ℝ) : ℂ) + ((S 2 / (2 * x) : ℝ) : ℂ) * I], ?_⟩
    funext i
    fin_cases i <;>
      simp only [stokes, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, e, hn]
    · rw [normSq_ofReal, ← sq, hx2]
      ring
    · rw [add_re, ofReal_re, re_ofReal_mul, I_re]
      ring
    · rw [add_im, ofReal_im, im_ofReal_mul, I_im]
      ring
  · have h0 : S 0 = -r := by
      have : |S 0| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (S 1), sq_nonneg (S 2)]) hr0
      linarith [(abs_le.1 this).1]
    have h12 : S 1 ^ 2 + S 2 ^ 2 = 0 := by rw [h0, neg_sq] at hr2; linarith
    have h1 : S 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (S 2)])
    have h2 : S 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (S 1)])
    refine ⟨![0, (√r : ℂ)], funext fun i => ?_⟩
    fin_cases i <;> simp [stokes, normSq_ofReal, Real.mul_self_sqrt hr0, h0, h1, h2]

/-- **Opposite points of the sphere are orthogonal polarizations**, and only those. -/
theorem jonesInner_eq_zero_iff {φ ψ : Jones} (hφ : intensity φ = 1) (hψ : intensity ψ = 1) :
    jonesInner φ ψ = 0 ↔ stokes φ = -stokes ψ := by
  have h1 := stokes_dotProduct_self φ
  have h2 := stokes_dotProduct_self ψ
  rw [hφ, one_pow] at h1
  rw [hψ, one_pow] at h2
  have h : (stokes φ + stokes ψ) ⬝ᵥ (stokes φ + stokes ψ)
      = 4 * normSq (jonesInner φ ψ) := by
    rw [normSq_jonesInner, hφ, hψ, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (stokes ψ) (stokes φ), h1, h2]
    ring
  rw [← normSq_eq_zero, eq_neg_iff_add_eq_zero, ← dotProduct_self_eq_zero, h]
  simp

/-- The polarization is **linear**: the amplitude is a complex multiple of a real vector. -/
def IsLinear (ψ : Jones) : Prop := ∃ (c : ℂ) (α : ℝ), ψ = c • linearJones α

/-- **Linear polarizations are the equator** `S₃ = 0` of the sphere. -/
theorem isLinear_iff (ψ : Jones) : IsLinear ψ ↔ stokes ψ 2 = 0 := by
  constructor
  · rintro ⟨c, α, rfl⟩
    simp [stokes_smul, stokes_linearJones]
  intro h
  set z : ℂ := (stokes ψ 0 : ℂ) + (stokes ψ 1 : ℂ) * I with hz
  have hn : ‖z‖ = intensity ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (intensity_nonneg _)).1 ?_
    rw [← normSq_eq_norm_sq, hz, normSq_add_mul_I, ← stokes_dotProduct_self]
    simp only [dotProduct, Fin.sum_univ_three, h]
    ring
  have key : stokes ((√(intensity ψ) : ℂ) • linearJones (z.arg / 2)) = stokes ψ := by
    rw [stokes_smul, stokes_linearJones, normSq_ofReal,
      Real.mul_self_sqrt (intensity_nonneg _), mul_div_cancel₀ _ (two_ne_zero' ℝ), ← hn]
    funext i
    fin_cases i
    · simp [norm_mul_cos_arg, hz]
    · simp [norm_mul_sin_arg, hz]
    · simp [h]
  obtain ⟨c, -, hc⟩ := (stokes_eq_iff _ _).1 key.symm
  exact ⟨c * √(intensity ψ), z.arg / 2, by rw [mul_smul, ← hc]⟩

/-- The polarization is **circular**: `y = ± i x`. -/
def IsCircular (ψ : Jones) : Prop := ψ 1 = I * ψ 0 ∨ ψ 1 = -(I * ψ 0)

/-- **Circular polarizations are the poles** `S₁ = S₂ = 0` of the sphere. -/
theorem isCircular_iff (ψ : Jones) : IsCircular ψ ↔ stokes ψ 0 = 0 ∧ stokes ψ 1 = 0 := by
  have key : (ψ 1 - I * ψ 0) * (ψ 1 + I * ψ 0) = ψ 0 ^ 2 + ψ 1 ^ 2 := by
    linear_combination -(ψ 0 ^ 2) * I_sq
  have hc : IsCircular ψ ↔ ψ 0 ^ 2 + ψ 1 ^ 2 = 0 := by
    rw [← key, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, IsCircular]
  have h4 : normSq (ψ 0 ^ 2 + ψ 1 ^ 2) = stokes ψ 0 ^ 2 + stokes ψ 1 ^ 2 := by
    simp only [stokes, Matrix.cons_val_zero, Matrix.cons_val_one, sq, normSq_apply,
      add_re, add_im, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [hc, ← normSq_eq_zero, h4, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero]

end PhysicsMath.Optics.Polarization
