module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.CondensedMatter.Micromagnetism.Basic

/-!
# Spin waves

Small deviations from the uniform state `m = e_z` of a magnet with exchange, easy axis along `z`
and a field `B e_z`, depending on one coordinate. Gilbert's equation linearized about `e_z` reads,
for `ψ = δm_x + i δm_y`,

  `(1 - iα) ∂_t ψ = iγ ((B + 2K/M) ψ - (2A/M) ∂_x² ψ)`.

The plane waves `e^{ikx + iωt/(1 - iα)}` solve it with `ω(k) = γ(B + (2K + 2Ak²)/M)`: the
frequency is `ω/(1 + α²)` and the decay rate `αω/(1 + α²)`. All waves decay exactly if
`B > -2K/M`, the field at which the uniform magnet is reversed.

## Physical assumptions
Gilbert's equation and the energy (exchange, anisotropy, field) are inputs that describe the
model. The waves are solutions of the linearized equation, which is obtained as the derivative of
the exact equation at `e_z`.

Not covered: nonlinear waves, the demagnetizing field, and the interaction of Dzyaloshinskii and
Moriya (which shifts the frequency for waves along the field).

## Main definitions
- `chainField A K M B m x`, `IsLinearizedSolution γ α A K M B ψ`, `spinWaveFrequency γ A K M B k`

## Main results
- `hasDerivAt_gilbert_residual`: the linearization
- `isLinearizedSolution_planeWave_iff`, `spinWave_rate_re`, `spinWave_rate_im`
- `forall_spinWave_decays_iff`

## References
- F. Bloch, *Zur Theorie des Austauschproblems und der Remanenzerscheinung der Ferromagnetika*,
  Z. Phys. **74**, 295 (1932)
- C. Kittel, *On the Theory of Ferromagnetic Resonance Absorption*, Phys. Rev. **73**, 155 (1948)
-/

@[expose] public section

open Real Matrix

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The effective field `(2A ∂_x²m + 2K m_z e_z)/M + B e_z` for fields of one coordinate. -/
noncomputable def chainField (A K M B : ℝ) (m : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  (2 * A / M) • deriv (deriv m) x + ![0, 0, B + 2 * K / M * m x 2]

/-- The transverse vector `(Re p, Im p, 0)`. -/
def transverse (p : ℂ) : Fin 3 → ℝ := ![p.re, p.im, 0]

/-- A solution of Gilbert's equation linearized about `e_z`. -/
def IsLinearizedSolution (γ α A K M B : ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x, ∃ v w, HasDerivAt (fun s => ψ s x) v t ∧ (∀ y, DifferentiableAt ℝ (ψ t) y) ∧
    HasDerivAt (deriv (ψ t)) w x ∧
    (1 - α * Complex.I) * v
      = Complex.I * γ * ((B + 2 * K / M : ℝ) * ψ t x - (2 * A / M : ℝ) * w)

private theorem hasDerivAt_transverse {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (ε : ℝ) :
    HasDerivAt (fun y => ![0, 0, 1] + ε • transverse (f y)) (ε • transverse f') x := by
  have h : HasDerivAt (fun y => transverse (f y)) (transverse f') x := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [transverse, Fin.reduceFinMk, Matrix.cons_val]
    exacts [Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf,
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf, hasDerivAt_const x 0]
  exact (h.const_smul ε).const_add _

/-- **Linearization.** Put `m = e_z + ε (Re ψ, Im ψ, 0)` and `ṁ = ε (Re u, Im u, 0)` into the
difference of the two sides of Gilbert's equation. Its derivative in `ε` at `0` is the transverse
vector of the residual of the linearized equation. -/
theorem hasDerivAt_gilbert_residual {γ α A K M B : ℝ} {ψ ψ' : ℝ → ℂ} {w u : ℂ} {x : ℝ}
    (hψ : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ' : HasDerivAt ψ' w x) :
    HasDerivAt
      (fun ε : ℝ =>
        let m : ℝ → Fin 3 → ℝ := fun y => ![0, 0, 1] + ε • transverse (ψ y)
        ε • transverse u - (-γ • (m x ⨯₃ chainField A K M B m x)
          + α • (m x ⨯₃ (ε • transverse u))))
      (transverse ((1 - α * Complex.I) * u
        - Complex.I * γ * ((B + 2 * K / M : ℝ) * ψ x - (2 * A / M : ℝ) * w))) 0 := by
  have hdd : ∀ ε : ℝ, deriv (deriv fun y => ![0, 0, 1] + ε • transverse (ψ y)) x
      = ε • transverse w := fun ε => by
    have h1 : deriv (fun y => ![0, 0, 1] + ε • transverse (ψ y))
        = fun y => ε • transverse (ψ' y) :=
      funext fun y => (hasDerivAt_transverse (hψ y) ε).deriv
    rw [h1]
    have h2 := (hasDerivAt_transverse hψ' ε).sub_const ![0, 0, 1]
    simp only [add_sub_cancel_left] at h2
    exact h2.deriv
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [chainField, hdd]
  have hid := hasDerivAt_id (0 : ℝ)
  have h2 := hasDerivAt_pow 2 (0 : ℝ)
  fin_cases i <;>
    simp only [transverse, cross_apply, Fin.reduceFinMk, cons_val, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
  · refine (((hid.mul_const (u.re + γ * ((B + 2 * K / M) * (ψ x).im - 2 * A / M * w.im)
      + α * u.im))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv
      (by ring)
    simp only [id]
    ring
  · refine (((hid.mul_const (u.im - γ * ((B + 2 * K / M) * (ψ x).re - 2 * A / M * w.re)
      - α * u.re))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv
      (by ring)
    simp only [id]
    ring
  · refine ((h2.mul_const (γ * (2 * A / M) * ((ψ x).re * w.im - (ψ x).im * w.re)
      - α * ((ψ x).re * u.im - (ψ x).im * u.re))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv (by simp)
    ring

/-- `ω(k) = γ (B + (2K + 2Ak²)/M)`. -/
noncomputable def spinWaveFrequency (γ A K M B k : ℝ) : ℝ := γ * (B + (2 * K + 2 * A * k ^ 2) / M)

variable {γ α A K M B k : ℝ}

private theorem one_sub_mul_I_ne_zero (α : ℝ) : (1 : ℂ) - α * Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this

/-- **The dispersion relation**: the wave `C e^{ikx + λt}` with `C ≠ 0` solves the linearized
equation exactly if `λ = iω(k)/(1 - iα)`. -/
theorem isLinearizedSolution_planeWave_iff {C lam : ℂ} (hC : C ≠ 0) :
    IsLinearizedSolution γ α A K M B
        (fun t x => C * Complex.exp (Complex.I * k * x + lam * t))
      ↔ lam = Complex.I * spinWaveFrequency γ A K M B k / (1 - α * Complex.I) := by
  have hx : ∀ (t x : ℝ) (c : ℂ),
      HasDerivAt (fun y : ℝ => c * Complex.exp (Complex.I * k * y + lam * t))
        (c * (Complex.I * k) * Complex.exp (Complex.I * k * x + lam * t)) x := fun t x c => by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * k)).add_const
      (lam * t)).cexp.const_mul c
    exact h.congr_deriv (by simp; ring)
  have ht : ∀ t x : ℝ, HasDerivAt (fun s : ℝ => C * Complex.exp (Complex.I * k * x + lam * s))
      (C * lam * Complex.exp (Complex.I * k * x + lam * t)) t := fun t x => by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam).const_add
      (Complex.I * k * x)).cexp.const_mul C
    exact h.congr_deriv (by simp; ring)
  have hd : ∀ t : ℝ, deriv (fun y : ℝ => C * Complex.exp (Complex.I * k * y + lam * t))
      = fun y : ℝ => C * (Complex.I * k) * Complex.exp (Complex.I * k * y + lam * t) := fun t =>
    funext fun y => (hx t y C).deriv
  -- the equation for one wave
  have key : ∀ E : ℂ, E ≠ 0 →
      ((1 - α * Complex.I) * (C * lam * E)
          = Complex.I * γ * ((B + 2 * K / M : ℝ) * (C * E)
            - (2 * A / M : ℝ) * (C * (Complex.I * k) * (Complex.I * k) * E))
        ↔ lam = Complex.I * spinWaveFrequency γ A K M B k / (1 - α * Complex.I)) := by
    intro E hE
    have e : Complex.I * γ * ((B + 2 * K / M : ℝ) * (C * E)
          - (2 * A / M : ℝ) * (C * (Complex.I * k) * (Complex.I * k) * E))
        = Complex.I * spinWaveFrequency γ A K M B k * (C * E) := by
      rw [spinWaveFrequency]
      push_cast
      linear_combination (-(Complex.I * γ * (2 * A / M) * C * k ^ 2 * E)) * Complex.I_sq
    rw [e, eq_div_iff (one_sub_mul_I_ne_zero α),
      show (1 - α * Complex.I) * (C * lam * E) = lam * (1 - α * Complex.I) * (C * E) by ring,
      mul_left_inj' (mul_ne_zero hC hE)]
  constructor
  · intro h
    obtain ⟨v, w, hv, -, hw, he⟩ := h 0 0
    rw [hd] at hw
    rw [hv.unique (ht 0 0), hw.unique (hx 0 0 _)] at he
    exact (key _ (Complex.exp_ne_zero _)).1 he
  · intro h t x
    refine ⟨_, _, ht t x, fun y => (hx t y C).differentiableAt, ?_,
      (key _ (Complex.exp_ne_zero _)).2 h⟩
    rw [hd]
    exact hx t x _

/-- The decay rate is `αω/(1 + α²)`. -/
theorem spinWave_rate_re (ω α : ℝ) :
    (Complex.I * ω / (1 - α * Complex.I)).re = -(α * ω / (1 + α ^ 2)) := by
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  ring

/-- The frequency is `ω/(1 + α²)`. -/
theorem spinWave_rate_im (ω α : ℝ) :
    (Complex.I * ω / (1 - α * Complex.I)).im = ω / (1 + α ^ 2) := by
  rw [Complex.div_im]
  simp [Complex.normSq_apply]
  ring

/-- **All spin waves decay exactly if `B > -2K/M`.** -/
theorem forall_spinWave_decays_iff (hγ : 0 < γ) (hα : 0 < α) (hA : 0 ≤ A) (hM : 0 < M) :
    (∀ k : ℝ, (Complex.I * spinWaveFrequency γ A K M B k / (1 - α * Complex.I)).re < 0)
      ↔ -(2 * K / M) < B := by
  have h1 : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hre : ∀ k, (Complex.I * spinWaveFrequency γ A K M B k / (1 - α * Complex.I)).re < 0
      ↔ 0 < B + 2 * K / M + 2 * A * k ^ 2 / M := fun k => by
    rw [spinWave_rate_re, neg_lt_zero, div_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_left hα,
      spinWaveFrequency, mul_pos_iff_of_pos_left hγ, add_div, add_assoc]
  simp only [hre]
  constructor
  · intro h
    have := h 0
    rw [zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at this
    linarith
  · intro h k
    have : 0 ≤ 2 * A * k ^ 2 / M := by positivity
    linarith

end PhysicsMath.CondensedMatter.Micromagnetism
