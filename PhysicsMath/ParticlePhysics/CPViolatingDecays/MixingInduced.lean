module

public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.ParticlePhysics.CPViolatingDecays.DirectViolation
public import PhysicsMath.ParticlePhysics.NeutralMesons.Mixing

/-!
# CP violation in the interference of mixing and decay

A final state `f` that both a neutral meson `M` and its antiparticle `M̄` can reach, with the
amplitudes `A` and `Ā`, is fed by two paths: the direct decay and the decay after mixing. With
`λ = (q/p)(Ā/A)`, equal widths of the two eigenstates and `|q/p| = 1`, the asymmetry of the rates of
a meson produced as `M̄` and one produced as `M` is

`S sin (Δm t/ħ) - C cos (Δm t/ħ)`, `S = 2 Im λ/(1 + |λ|²)`, `C = (1 - |λ|²)/(1 + |λ|²)`,

where `Δm` is the mass of the eigenstate `(p, -q)` minus that of `(p, q)`. If `f` is an eigenstate
of CP and one weak phase dominates, then `|λ| = 1`, `C = 0`, and the amplitude of the oscillation
is the sine of a weak phase: no strong interaction enters (Carter and Sanda; Bigi and Sanda).

For a pair in the state `(|M M̄⟩ - |M̄ M⟩)/√2` the two mesons never decay into the same state at
the same time. If one decays into `f` at the time `t₁` and the other one shows at `t₂` whether it
was `M` or `M̄`, the asymmetry is the same function of `t₁ - t₂`. For `C = 0` it vanishes after
integration over both times: the order of the decays has to be measured.

## Physical assumptions
The equation of motion `iħ ψ' = (M - iΓ/2) ψ` with CPT symmetry (`NeutralMesons/Mixing.lean`). The
idealization `|q/p| = 1` with equal widths (which together mean `Γ₀₁ = 0`) is a hypothesis of the
theorems, approximately true for the `B⁰` mesons. Inputs that describe the decay: the amplitude
for the decay into `f` from the state `ψ` is
`A ψ₀ + Ā ψ₁`, and the rate is its squared modulus. For a pair, each meson evolves on its own.

## Main definitions
- `decayAmplitudeFrom A Ā ψ`, `pairAmplitude`, `pairDifference`
- `mixingS`, `mixingC`

## Main results
- `norm_sq_decayAmplitudeFrom_mesonEvolution`: the two rates
- `rateAsymmetry_mesonEvolution`: `S sin (Δm t/ħ) - C cos (Δm t/ħ)`
- `mixingS_sq_add_mixingC_sq_le_one`
- `cpEigenstate_ratio`, `rateAsymmetry_mesonEvolution_cpEigenstate`
- `pairAmplitude_self`, `rateAsymmetry_pairAmplitude`, `integral_pairDifference_eq_zero`

## Not covered
Different widths, `|q/p| ≠ 1`, and the calculation of `q/p`, `A` and `Ā`.

## References
- A. B. Carter, A. I. Sanda, *CP violation in B-meson decays*, Phys. Rev. D **23**, 1567 (1981)
- I. I. Bigi, A. I. Sanda, *Notes on the observability of CP violations in B decays*, Nucl. Phys.
  B **193**, 85 (1981)
-/

@[expose] public section

open Complex Matrix MeasureTheory PhysicsMath.ParticlePhysics.NeutralMesons
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

/-- The amplitude `A ψ₀ + Ā ψ₁` of the decay into a final state from the state `ψ`. -/
noncomputable def decayAmplitudeFrom (A Abar : ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  A * ψ 0 + Abar * ψ 1

/-- `S = 2 Im λ/(1 + |λ|²)`. -/
noncomputable def mixingS (l : ℂ) : ℝ := 2 * l.im / (1 + ‖l‖ ^ 2)

/-- `C = (1 - |λ|²)/(1 + |λ|²)`. -/
noncomputable def mixingC (l : ℂ) : ℝ := (1 - ‖l‖ ^ 2) / (1 + ‖l‖ ^ 2)

/-- `S² + C² ≤ 1`. -/
theorem mixingS_sq_add_mixingC_sq_le_one (l : ℂ) : mixingS l ^ 2 + mixingC l ^ 2 ≤ 1 := by
  have h : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have hl : ‖l‖ ^ 2 = l.re ^ 2 + l.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  rw [mixingS, mixingC, div_pow, div_pow, ← add_div, div_le_one (pow_pos h 2), hl]
  nlinarith [sq_nonneg l.re]

variable {M Γ : Matrix (Fin 2) (Fin 2) ℂ} {r : ℂ} {ħ t t₁ t₂ : ℝ} {A Abar : ℂ}

/-- The states of the two mesons for equal widths, `r` real, with `u = e^{-i𝓗₀₀t/ħ}`,
`θ = r t/ħ` and `η = q/p`. -/
private theorem mesonEvolution_equal_widths
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0) (h10 : effectiveMatrix M Γ 1 0 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (ħ t : ℝ) :
    let η := r / effectiveMatrix M Γ 0 1
    let u := exp (-(I * effectiveMatrix M Γ 0 0 * t / ħ))
    let θ := r.re * t / ħ
    mesonEvolution ħ M Γ 0 t = !₂[u * Real.cos θ, η * (u * (-I * Real.sin θ))] ∧
      mesonEvolution ħ M Γ 1 t = !₂[η⁻¹ * (u * (-I * Real.sin θ)), u * Real.cos θ] := by
  intro η u θ
  set fp := exp (-(I * (effectiveMatrix M Γ 0 0 + r) * t / ħ)) with hfp
  set fm := exp (-(I * (effectiveMatrix M Γ 0 0 - r) * t / ħ)) with hfm
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hr
    exact mul_ne_zero h01 h10 hr.symm
  have hη : η ≠ 0 := div_ne_zero hr0 h01
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simp [hre])
  have hθ : (θ : ℂ) * I = I * r * t / ħ := by
    conv_rhs => rw [hr']
    simp only [θ, ofReal_div, ofReal_mul]
    ring
  have ep : fp = u * (Real.cos θ - Real.sin θ * I) := by
    have e : -(I * (effectiveMatrix M Γ 0 0 + r) * t / ħ)
        = -(I * effectiveMatrix M Γ 0 0 * t / ħ) + -((θ : ℂ) * I) := by
      rw [hθ]
      ring
    rw [hfp, e, Complex.exp_add, ← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← ofReal_cos, ← ofReal_sin, neg_mul, ← sub_eq_add_neg]
  have em : fm = u * (Real.cos θ + Real.sin θ * I) := by
    have e : -(I * (effectiveMatrix M Γ 0 0 - r) * t / ħ)
        = -(I * effectiveMatrix M Γ 0 0 * t / ħ) + (θ : ℂ) * I := by
      rw [hθ]
      ring
    rw [hfm, e, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have h := mesonEvolution_eq hCPT h01 h10 hr ħ t
  have h1 : (fp + fm) / 2 = u * Real.cos θ := by rw [ep, em]; ring
  have h2 : (fp - fm) / 2 = u * (-I * Real.sin θ) := by rw [ep, em]; ring
  rw [h.1, h.2, ← hfp, ← hfm, h1, h2]
  exact ⟨rfl, rfl⟩

/-- `|cos θ - iλ sin θ|² = (1 + |λ|²)/2 (1 + C cos 2θ + S sin 2θ)`. -/
private theorem norm_sq_cos_sin (l : ℂ) (θ : ℝ) :
    ‖(Real.cos θ : ℂ) - I * l * Real.sin θ‖ ^ 2
      = (1 + ‖l‖ ^ 2) / 2 * (1 + mixingC l * Real.cos (2 * θ) + mixingS l * Real.sin (2 * θ)) := by
  have h : (1 : ℝ) + ‖l‖ ^ 2 ≠ 0 := by positivity
  have hl : ‖l‖ ^ 2 = l.re ^ 2 + l.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have e : (1 + ‖l‖ ^ 2) / 2 * (1 + mixingC l * Real.cos (2 * θ) + mixingS l * Real.sin (2 * θ))
      = ((1 + ‖l‖ ^ 2) + (1 - ‖l‖ ^ 2) * Real.cos (2 * θ) + 2 * l.im * Real.sin (2 * θ)) / 2 := by
    rw [mixingC, mixingS]
    field_simp
  rw [e, hl, Complex.sq_norm, normSq_apply, Real.cos_two_mul, Real.sin_two_mul]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination (l.re ^ 2 + l.im ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The squared moduli of the two combinations of the direct path and the path through mixing,
with a common factor `A w` and `|η| = 1`: `N (1 ± (C cos 2θ + S sin 2θ))`. -/
private theorem norm_sq_two_paths (l A w : ℂ) {η : ℂ} (hη : ‖η‖ = 1) (θ : ℝ) :
    let N := ‖A‖ ^ 2 * ‖w‖ ^ 2 * ((1 + ‖l‖ ^ 2) / 2)
    let z := mixingC l * Real.cos (2 * θ) + mixingS l * Real.sin (2 * θ)
    ‖A * w * ((Real.cos θ : ℂ) - I * l * Real.sin θ)‖ ^ 2 = N * (1 + z) ∧
      ‖A * w * η⁻¹ * (l * (Real.cos θ : ℂ) - I * Real.sin θ)‖ ^ 2 = N * (1 - z) := by
  intro N z
  have e : l * (Real.cos θ : ℂ) - I * Real.sin θ
      = I * ((Real.cos (θ + Real.pi / 2) : ℂ) - I * l * Real.sin (θ + Real.pi / 2)) := by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, ofReal_neg]
    linear_combination (l * (Real.cos θ : ℂ)) * I_sq
  have h2 : 2 * (θ + Real.pi / 2) = 2 * θ + Real.pi := by ring
  constructor
  · rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_sq_cos_sin]
    simp only [N, z]
    ring
  · rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, hη, inv_one, mul_one, norm_I, one_mul,
      mul_pow, mul_pow, norm_sq_cos_sin, h2, Real.cos_add_pi, Real.sin_add_pi]
    simp only [N, z]
    ring

private theorem norm_q_div_p (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0)
    (hq : mixingRatio M Γ = 1) : ‖r / effectiveMatrix M Γ 0 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, norm_sq_ratio h01 hr, hq,
    one_pow]

private theorem ne_zero_of_mixingRatio (hq : mixingRatio M Γ = 1) :
    effectiveMatrix M Γ 0 1 ≠ 0 ∧ effectiveMatrix M Γ 1 0 ≠ 0 := by
  constructor <;> intro h <;> simp [mixingRatio, h] at hq

/-- `|e^{-i𝓗₀₀t/ħ}|² = e^{-Γ₀₀t/ħ}`. -/
private theorem norm_sq_decayFactor (hM : M.IsHermitian) (ħ t : ℝ) :
    ‖exp (-(I * effectiveMatrix M Γ 0 0 * t / ħ))‖ ^ 2 = Real.exp (-((Γ 0 0).re * t / ħ)) := by
  have hM0 : (M 0 0).im = 0 := by
    have h := congrArg Complex.im (hM.apply 0 0)
    rw [star_def, conj_im] at h
    linarith
  have h0 : (effectiveMatrix M Γ 0 0).im = -((Γ 0 0).re / 2) := by
    have e : I / 2 * Γ 0 0 = I * (Γ 0 0 / 2) := by ring
    rw [effectiveMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e, sub_im, I_mul_im,
      div_ofNat_re, hM0, zero_sub]
  rw [norm_exp, ← Real.exp_natCast_mul, neg_re, div_ofReal_re, re_mul_ofReal, I_mul_re, h0]
  congr 1
  push_cast
  ring

/-- **The rates of a meson produced as `M` and as `M̄`**, for equal widths and `|q/p| = 1`: with
`λ = (q/p)(Ā/A)` and `Δm` the mass of `(p, -q)` minus the mass of `(p, q)`,
`|A|² e^{-Γt/ħ} (1 + |λ|²)/2 (1 ± (C cos (Δm t/ħ) - S sin (Δm t/ħ)))`. -/
theorem norm_sq_decayAmplitudeFrom_mesonEvolution (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hA : A ≠ 0) (ħ t : ℝ) :
    let l := r / effectiveMatrix M Γ 0 1 * (Abar / A)
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    let N := ‖A‖ ^ 2 * Real.exp (-((Γ 0 0).re * t / ħ)) * ((1 + ‖l‖ ^ 2) / 2)
    ‖decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 0 t)‖ ^ 2
        = N * (1 + (mixingC l * Real.cos (Δm * t / ħ) - mixingS l * Real.sin (Δm * t / ħ))) ∧
      ‖decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t)‖ ^ 2
        = N * (1 - (mixingC l * Real.cos (Δm * t / ħ) - mixingS l * Real.sin (Δm * t / ħ))) := by
  intro l Δm N
  obtain ⟨h01, h10⟩ := ne_zero_of_mixingRatio hq
  have e := mesonEvolution_equal_widths hCPT h01 h10 hr hre ħ t
  have hη := norm_q_div_p h01 hr hq
  set η := r / effectiveMatrix M Γ 0 1 with hηdef
  have hη0 : η ≠ 0 := norm_ne_zero_iff.1 (hη ▸ one_ne_zero)
  set u := exp (-(I * effectiveMatrix M Γ 0 0 * t / ħ)) with hu
  set θ := r.re * t / ħ with hθ
  have hl : l = η * (Abar / A) := by simp only [l, hηdef]
  have hΔ : Δm * t / ħ = -(2 * θ) := by
    simp only [Δm, restEnergy, add_re, sub_re, hθ]
    ring
  have a0 : decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 0 t)
      = A * u * ((Real.cos θ : ℂ) - I * l * Real.sin θ) := by
    rw [e.1, decayAmplitudeFrom]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, hl]
    field_simp
    ring
  have a1 : decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t)
      = A * u * η⁻¹ * (l * (Real.cos θ : ℂ) - I * Real.sin θ) := by
    rw [e.2, decayAmplitudeFrom]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, hl]
    field_simp
    ring
  have hN : ‖A‖ ^ 2 * ‖u‖ ^ 2 * ((1 + ‖l‖ ^ 2) / 2) = N := by
    rw [hu, norm_sq_decayFactor hM]
  have hz : mixingC l * Real.cos (Δm * t / ħ) - mixingS l * Real.sin (Δm * t / ħ)
      = mixingC l * Real.cos (2 * θ) + mixingS l * Real.sin (2 * θ) := by
    rw [hΔ, Real.cos_neg, Real.sin_neg]
    ring
  rw [a0, a1, hz, ← hN]
  exact norm_sq_two_paths l A u hη θ

private theorem asymmetry_of_rates {x y : ℂ} {N z : ℝ} (hN : N ≠ 0) (hx : ‖x‖ ^ 2 = N * (1 + z))
    (hy : ‖y‖ ^ 2 = N * (1 - z)) : rateAsymmetry x y = -z := by
  rw [rateAsymmetry, hx, hy, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hN]
  ring

/-- **The asymmetry oscillates**: `S sin (Δm t/ħ) - C cos (Δm t/ħ)`, for a meson produced as `M̄`
against one produced as `M`. -/
theorem rateAsymmetry_mesonEvolution (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hA : A ≠ 0) (ħ t : ℝ) :
    let l := r / effectiveMatrix M Γ 0 1 * (Abar / A)
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    rateAsymmetry (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 0 t))
        (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t))
      = mixingS l * Real.sin (Δm * t / ħ) - mixingC l * Real.cos (Δm * t / ħ) := by
  intro l Δm
  have h := norm_sq_decayAmplitudeFrom_mesonEvolution (Abar := Abar) hM hCPT hq hr hre hA ħ t
  rw [asymmetry_of_rates ?_ h.1 h.2, neg_sub]
  have : 0 < ‖A‖ := norm_pos_iff.2 hA
  positivity

/-! ### Eigenstates of CP -/

/-- **A final state that is an eigenstate of CP**, `η = ±1`, with one weak phase `φ`, and
`q/p = e^{-2iφ_M}`: `λ = η e^{-2i(φ + φ_M)}`, so `|λ| = 1`, `C = 0` and
`S = -η sin 2(φ + φ_M)`, whatever the strong phase `δ` is. -/
theorem cpEigenstate_ratio {a η δ φ φM : ℝ} (ha : a ≠ 0) (hη : η ^ 2 = 1) :
    let A : ℂ := a * exp ((δ + φ : ℝ) * I)
    let Abar : ℂ := η * a * exp ((δ - φ : ℝ) * I)
    let l := exp ((-(2 * φM) : ℝ) * I) * (Abar / A)
    ‖l‖ = 1 ∧ mixingC l = 0 ∧ mixingS l = -(η * Real.sin (2 * (φ + φM))) := by
  intro A Abar l
  have hl : l = η * exp ((-(2 * (φ + φM)) : ℝ) * I) := by
    have e : exp ((-(2 * φM) : ℝ) * I) * exp ((δ - φ : ℝ) * I)
        = exp ((-(2 * (φ + φM)) : ℝ) * I) * exp ((δ + φ : ℝ) * I) := by
      rw [← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
    simp only [l, A, Abar]
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero ha' (exp_ne_zero _))]
    linear_combination (η : ℂ) * a * e
  have habs : |η| = 1 := (sq_eq_sq₀ (abs_nonneg η) zero_le_one).1 (by rw [sq_abs, hη, one_pow])
  have hn : ‖l‖ = 1 := by
    rw [hl, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, habs]
  refine ⟨hn, by rw [mixingC, hn, one_pow, sub_self, zero_div], ?_⟩
  rw [mixingS, hn, one_pow, hl, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- **The amplitude of the oscillation is the sine of a weak phase**: for an eigenstate of CP with
one weak phase `φ` and `q/p = e^{-2iφ_M}` the asymmetry is `-η sin 2(φ + φ_M) sin (Δm t/ħ)`. -/
theorem rateAsymmetry_mesonEvolution_cpEigenstate (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    {a η δ φ φM : ℝ} (ha : a ≠ 0) (hη : η ^ 2 = 1)
    (hqp : r / effectiveMatrix M Γ 0 1 = exp ((-(2 * φM) : ℝ) * I)) (ħ t : ℝ) :
    let A : ℂ := a * exp ((δ + φ : ℝ) * I)
    let Abar : ℂ := η * a * exp ((δ - φ : ℝ) * I)
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    rateAsymmetry (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 0 t))
        (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t))
      = -(η * Real.sin (2 * (φ + φM))) * Real.sin (Δm * t / ħ) := by
  intro A Abar Δm
  have hA : A ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ha) (exp_ne_zero _)
  obtain ⟨-, hC, hS⟩ := cpEigenstate_ratio (δ := δ) (φ := φ) (φM := φM) ha hη
  rw [rateAsymmetry_mesonEvolution hM hCPT hq hr hre hA, hqp, hC, hS, zero_mul, sub_zero]

/-! ### A pair of mesons -/

/-- The amplitude for the pair `(|M M̄⟩ - |M̄ M⟩)/√2` to give one final state, with the amplitudes
`A₁`, `Ā₁`, at the time `t₁` and another one, with `A₂`, `Ā₂`, at the time `t₂`. -/
noncomputable def pairAmplitude (ħ : ℝ) (M Γ : Matrix (Fin 2) (Fin 2) ℂ) (A₁ Abar₁ A₂ Abar₂ : ℂ)
    (t₁ t₂ : ℝ) : ℂ :=
  (decayAmplitudeFrom A₁ Abar₁ (mesonEvolution ħ M Γ 0 t₁)
      * decayAmplitudeFrom A₂ Abar₂ (mesonEvolution ħ M Γ 1 t₂)
    - decayAmplitudeFrom A₁ Abar₁ (mesonEvolution ħ M Γ 1 t₁)
      * decayAmplitudeFrom A₂ Abar₂ (mesonEvolution ħ M Γ 0 t₂)) / √2

/-- **The two mesons never decay into the same state at the same time.** -/
theorem pairAmplitude_self (ħ : ℝ) (M Γ : Matrix (Fin 2) (Fin 2) ℂ) (A Abar : ℂ) (t : ℝ) :
    pairAmplitude ħ M Γ A Abar A Abar t t = 0 := by
  rw [pairAmplitude, mul_comm (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t)), sub_self,
    zero_div]

/-- The amplitudes of the pair if the second meson decays as `M` (`A₂ = 1`, `Ā₂ = 0`) or as
`M̄`: those of a single meson at the time `t₁ - t₂`, with `θ = r (t₁ - t₂)/ħ`. -/
private theorem pairAmplitude_tagged
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hA : A ≠ 0) (ħ t₁ t₂ : ℝ) :
    let η := r / effectiveMatrix M Γ 0 1
    let l := η * (Abar / A)
    let θ := r.re * t₁ / ħ - r.re * t₂ / ħ
    let w := exp (-(I * effectiveMatrix M Γ 0 0 * t₁ / ħ))
      * exp (-(I * effectiveMatrix M Γ 0 0 * t₂ / ħ)) / √2
    pairAmplitude ħ M Γ A Abar 0 1 t₁ t₂
        = A * w * ((Real.cos θ : ℂ) - I * l * Real.sin θ) ∧
      pairAmplitude ħ M Γ A Abar 1 0 t₁ t₂
        = -(A * w * η⁻¹ * (l * (Real.cos θ : ℂ) - I * Real.sin θ)) := by
  intro η l θ w
  obtain ⟨h01, h10⟩ := ne_zero_of_mixingRatio hq
  have e1 := mesonEvolution_equal_widths hCPT h01 h10 hr hre ħ t₁
  have e2 := mesonEvolution_equal_widths hCPT h01 h10 hr hre ħ t₂
  have hη0 : η ≠ 0 := norm_ne_zero_iff.1 (norm_q_div_p h01 hr hq ▸ one_ne_zero)
  have hc : (Real.cos θ : ℂ)
      = Real.cos (r.re * t₁ / ħ) * Real.cos (r.re * t₂ / ħ)
        + Real.sin (r.re * t₁ / ħ) * Real.sin (r.re * t₂ / ħ) := by
    exact_mod_cast Real.cos_sub (r.re * t₁ / ħ) (r.re * t₂ / ħ)
  have hs : (Real.sin θ : ℂ)
      = Real.sin (r.re * t₁ / ħ) * Real.cos (r.re * t₂ / ħ)
        - Real.cos (r.re * t₁ / ħ) * Real.sin (r.re * t₂ / ħ) := by
    exact_mod_cast Real.sin_sub (r.re * t₁ / ħ) (r.re * t₂ / ħ)
  have hl : l = η * (Abar / A) := rfl
  have hw : w = exp (-(I * effectiveMatrix M Γ 0 0 * t₁ / ħ))
      * exp (-(I * effectiveMatrix M Γ 0 0 * t₂ / ħ)) / √2 := rfl
  have h1 : mesonEvolution ħ M Γ 0 t₁ = _ ∧ mesonEvolution ħ M Γ 1 t₁ = _ := e1
  have h2 : mesonEvolution ħ M Γ 0 t₂ = _ ∧ mesonEvolution ħ M Γ 1 t₂ = _ := e2
  have hη : r / effectiveMatrix M Γ 0 1 = η := rfl
  simp only [pairAmplitude, decayAmplitudeFrom, h1.1, h1.2, h2.1, h2.2, cons_val_zero,
    cons_val_one, cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero, hη]
  clear_value η
  set u₁ := exp (-(I * effectiveMatrix M Γ 0 0 * t₁ / ħ))
  set u₂ := exp (-(I * effectiveMatrix M Γ 0 0 * t₂ / ħ))
  rw [hl, hw, hc, hs]
  constructor
  · field_simp
    linear_combination (-(u₁ * u₂ * A * (Real.sin (r.re * t₁ / ħ) : ℂ)
      * Real.sin (r.re * t₂ / ħ))) * I_sq
  · field_simp
    linear_combination (u₁ * u₂ * Abar * η * (Real.sin (r.re * t₁ / ħ) : ℂ)
      * Real.sin (r.re * t₂ / ħ)) * I_sq

/-- The rates of the pair: the second meson decays as `M` (`A₂ = 1`, `Ā₂ = 0`) or as `M̄`. -/
private theorem norm_sq_pairAmplitude (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hA : A ≠ 0) (ħ t₁ t₂ : ℝ) :
    let l := r / effectiveMatrix M Γ 0 1 * (Abar / A)
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    let N := ‖A‖ ^ 2 * Real.exp (-((Γ 0 0).re * t₁ / ħ)) * Real.exp (-((Γ 0 0).re * t₂ / ħ))
      * ((1 + ‖l‖ ^ 2) / 4)
    let z := mixingC l * Real.cos (Δm * (t₁ - t₂) / ħ)
      - mixingS l * Real.sin (Δm * (t₁ - t₂) / ħ)
    ‖pairAmplitude ħ M Γ A Abar 0 1 t₁ t₂‖ ^ 2 = N * (1 + z) ∧
      ‖pairAmplitude ħ M Γ A Abar 1 0 t₁ t₂‖ ^ 2 = N * (1 - z) := by
  intro l Δm N z
  obtain ⟨h01, -⟩ := ne_zero_of_mixingRatio hq
  have e := pairAmplitude_tagged (Abar := Abar) hCPT hq hr hre hA ħ t₁ t₂
  set θ := r.re * t₁ / ħ - r.re * t₂ / ħ with hθ
  set w := exp (-(I * effectiveMatrix M Γ 0 0 * t₁ / ħ))
    * exp (-(I * effectiveMatrix M Γ 0 0 * t₂ / ħ)) / √2 with hw
  have hN : ‖A‖ ^ 2 * ‖w‖ ^ 2 * ((1 + ‖l‖ ^ 2) / 2) = N := by
    have h2 : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
      rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
    rw [hw, norm_div, norm_mul, div_pow, mul_pow, norm_sq_decayFactor hM,
      norm_sq_decayFactor hM, h2]
    simp only [N]
    ring
  have hz : z = mixingC l * Real.cos (2 * θ) + mixingS l * Real.sin (2 * θ) := by
    have hΔ : Δm * (t₁ - t₂) / ħ = -(2 * θ) := by
      simp only [Δm, restEnergy, add_re, sub_re, hθ]
      ring
    simp only [z, hΔ, Real.cos_neg, Real.sin_neg]
    ring
  rw [e.1, e.2, norm_neg, hz, ← hN]
  exact norm_sq_two_paths l A w (norm_q_div_p h01 hr hq) θ

/-- **The asymmetry of a pair** is `S sin (Δm (t₁ - t₂)/ħ) - C cos (Δm (t₁ - t₂)/ħ)`: the rate
with the second meson decaying as `M`, so that the first one was `M̄` at that time, against the rate
with the second one decaying as `M̄`. -/
theorem rateAsymmetry_pairAmplitude (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hA : A ≠ 0) (ħ t₁ t₂ : ℝ) :
    let l := r / effectiveMatrix M Γ 0 1 * (Abar / A)
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    rateAsymmetry (pairAmplitude ħ M Γ A Abar 0 1 t₁ t₂) (pairAmplitude ħ M Γ A Abar 1 0 t₁ t₂)
      = mixingS l * Real.sin (Δm * (t₁ - t₂) / ħ)
        - mixingC l * Real.cos (Δm * (t₁ - t₂) / ħ) := by
  intro l Δm
  have h := norm_sq_pairAmplitude (Abar := Abar) hM hCPT hq hr hre hA ħ t₁ t₂
  rw [asymmetry_of_rates ?_ h.1 h.2, neg_sub]
  have : 0 < ‖A‖ := norm_pos_iff.2 hA
  positivity

/-- The difference of the two rates of a pair, as a function of the two times. -/
noncomputable def pairDifference (ħ : ℝ) (M Γ : Matrix (Fin 2) (Fin 2) ℂ) (A Abar : ℂ)
    (p : ℝ × ℝ) : ℝ :=
  ‖pairAmplitude ħ M Γ A Abar 1 0 p.1 p.2‖ ^ 2 - ‖pairAmplitude ħ M Γ A Abar 0 1 p.1 p.2‖ ^ 2

/-- **The order of the decays has to be measured**: for `C = 0` the difference of the rates of a
pair, integrated over both times, vanishes. -/
theorem integral_pairDifference_eq_zero (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1) (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hC : mixingC (r / effectiveMatrix M Γ 0 1 * (Abar / A)) = 0) (hħ : 0 < ħ)
    (hΓ : 0 < (Γ 0 0).re) :
    let μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
    Integrable (pairDifference ħ M Γ A Abar) μ ∧ ∫ p, pairDifference ħ M Γ A Abar p ∂μ = 0 := by
  intro μ
  have hA : A ≠ 0 := fun h => by simp [h, mixingC] at hC
  set l := r / effectiveMatrix M Γ 0 1 * (Abar / A) with hl
  set Δm := restEnergy (effectiveMatrix M Γ 0 0 - r)
    - restEnergy (effectiveMatrix M Γ 0 0 + r) with hΔm
  set γ := (Γ 0 0).re / ħ with hγ
  set K := ‖A‖ ^ 2 * ((1 + ‖l‖ ^ 2) / 2) * mixingS l with hK
  have hD : pairDifference ħ M Γ A Abar = fun p =>
      Real.exp (-γ * p.1) * Real.exp (-γ * p.2) * (K * Real.sin (Δm * (p.1 - p.2) / ħ)) := by
    funext p
    have h := norm_sq_pairAmplitude (Abar := Abar) hM hCPT hq hr hre hA ħ p.1 p.2
    have e : ∀ s : ℝ, Real.exp (-((Γ 0 0).re * s / ħ)) = Real.exp (-γ * s) := fun s => by
      congr 1
      rw [hγ]
      ring
    rw [pairDifference, h.1, h.2, ← hl, hC, ← hΔm, e, e, hK]
    ring
  have hint : Integrable (pairDifference ħ M Γ A Abar) μ := by
    have he : Integrable (fun s => Real.exp (-γ * s)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (div_pos hΓ hħ)
    rw [hD]
    refine (he.mul_prod he).mul_bdd (c := |K|) ?_ (ae_of_all _ fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨hint, ?_⟩
  have hswap : ∀ p : ℝ × ℝ,
      pairDifference ħ M Γ A Abar p.swap = -pairDifference ħ M Γ A Abar p := fun p => by
    have e : Δm * (p.2 - p.1) / ħ = -(Δm * (p.1 - p.2) / ħ) := by ring
    simp only [hD, Prod.fst_swap, Prod.snd_swap, e, Real.sin_neg]
    ring
  have h := integral_prod_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) (pairDifference ħ M Γ A Abar)
  simp only [hswap, integral_neg] at h
  exact neg_eq_self.1 h

end PhysicsMath.ParticlePhysics.CPViolatingDecays
