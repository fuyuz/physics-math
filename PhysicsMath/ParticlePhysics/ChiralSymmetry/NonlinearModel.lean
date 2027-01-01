module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.SqrtOneSubBound
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.ChiralGroup
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The nonlinear sigma model

If `σ` is very heavy, the fields stay on the sphere `σ² + π² = f²`. With `σ = √(f² - π²)` the
Lagrangian is `ℒ = ½ ∂σ·∂σ + ½ ∂π·∂π + f m² σ`; with `U = (σ + i π·τ)/f ∈ SU(2)` it is
`(f²/4) tr ∂U†∂U + (f² m²/4) tr (U + U†)`. To fourth order in the pion fields
`ℒ = f²m² + [½ ∂π·∂π - ½ m²π²] + [(π·∂π)²/(2f²) - m²(π²)²/(8f²)] + O(π⁶)`.

The Lagrangians are written as functions of the values of the fields and of their first derivatives
at a point: `dπ μ a = ∂_μ π_a`.

## Physical assumptions
The Lagrangian is an input that describes the system. Nothing is approximated in the identities;
the expansion is a Taylor expansion with a remainder.

## Main definitions
- `sigmaLagrangian f m p dp`, `unitaryLagrangian f m U dU`, `unitaryField f φ`
- `quadraticLagrangian m p dp`, `quarticLagrangian f m p dp`

## Main results
- `unitaryLagrangian_eq_sigmaLagrangian`: the two forms agree
- `partialDeriv_sigma`, `partialDeriv_unitaryField`: the jets used are the derivatives of fields
- `unitaryField_mem_specialUnitaryGroup`, `unitaryLagrangian_symmetry`, `unitaryLagrangian_vacuum`
- `sigmaLagrangian_expansion`: the expansion with a remainder of sixth order

## Not covered
Loops and the terms of higher order of chiral perturbation theory. The solitons of Skyrme are in
`ParticlePhysics/Skyrmions/`.

## References
- M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, Nuovo Cimento 16, 705 (1960)
- S. Coleman, J. Wess, B. Zumino, *Structure of Phenomenological Lagrangians. I*,
  Phys. Rev. 177, 2239 (1969)
- S. Weinberg, *Phenomenological Lagrangians*, Physica A 96, 327 (1979)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Complex Filter Asymptotics PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Topology

/-! ### The Lagrangian of `π` -/

/-- `σ = √(f² - π²)`. -/
noncomputable def sigmaField (f : ℝ) (p : Fin 3 → ℝ) : ℝ := √(f ^ 2 - ∑ a, p a ^ 2)

/-- The current `π_a ∂_μ π_a`. -/
def pionCurrent (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : FourVector :=
  fun μ => ∑ a, p a * dp μ a

/-- `∂_μ σ = -(π·∂_μ π)/σ`. -/
noncomputable def sigmaDeriv (f : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : FourVector :=
  fun μ => -pionCurrent p dp μ / sigmaField f p

/-- **The Lagrangian** `½ ∂σ·∂σ + ½ ∂π·∂π + f m² σ` with `σ = √(f² - π²)`. -/
noncomputable def sigmaLagrangian (f m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : ℝ :=
  minkowski (sigmaDeriv f p dp) (sigmaDeriv f p dp) / 2
    + (∑ a, minkowski (fun μ => dp μ a) (fun μ => dp μ a)) / 2 + f * m ^ 2 * sigmaField f p

/-! ### The form with a unitary matrix -/

/-- `U = (σ + i π·τ)/f` for the four fields `φ = (σ, π)`. -/
noncomputable def unitaryField (f : ℝ) (φ : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (f : ℂ)⁻¹ • sigmaMatrix φ

/-- **The Lagrangian** `(f²/4) tr ∂U†∂U + (f² m²/4) tr (U + U†)`; `dU μ = ∂_μ U`. -/
noncomputable def unitaryLagrangian (f m : ℝ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (dU : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  f ^ 2 / 4 * (∑ μ, metricSign μ * ((dU μ)ᴴ * dU μ).trace.re)
    + f ^ 2 * m ^ 2 / 4 * (U + Uᴴ).trace.re

theorem trace_conjTranspose_sigmaMatrix_mul (φ : Fin 4 → ℝ) :
    ((sigmaMatrix φ)ᴴ * sigmaMatrix φ).trace.re = 2 * fieldSq φ := by
  rw [sigmaMatrix_eq, fieldSq_eq, trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_sigmaMatrix_add_conjTranspose (φ : Fin 4 → ℝ) :
    (sigmaMatrix φ + (sigmaMatrix φ)ᴴ).trace.re = 4 * φ 0 := by
  rw [sigmaMatrix_eq, trace_fin_two]
  simp
  ring

/-- In the four fields: `ℒ = ½ ∑ ∂φ_i·∂φ_i + f m² σ`. -/
theorem unitaryLagrangian_unitaryField {f : ℝ} (hf : f ≠ 0) (m : ℝ) (φ : Fin 4 → ℝ)
    (dφ : Fin 4 → Fin 4 → ℝ) :
    unitaryLagrangian f m (unitaryField f φ) (fun μ => unitaryField f (dφ μ))
      = (∑ μ, metricSign μ * fieldSq (dφ μ)) / 2 + f * m ^ 2 * φ 0 := by
  have hs : star ((f : ℂ)⁻¹) = (f : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, conj_ofReal]
  have h1 : ∀ ψ : Fin 4 → ℝ, ((unitaryField f ψ)ᴴ * unitaryField f ψ).trace.re
      = (f⁻¹) ^ 2 * (2 * fieldSq ψ) := by
    intro ψ
    rw [unitaryField, conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      trace_smul, smul_eq_mul, ← ofReal_inv, ← ofReal_mul, re_ofReal_mul,
      trace_conjTranspose_sigmaMatrix_mul, pow_two]
  have h2 : (unitaryField f φ + (unitaryField f φ)ᴴ).trace.re = f⁻¹ * (4 * φ 0) := by
    rw [unitaryField, conjTranspose_smul, hs, ← smul_add, trace_smul, smul_eq_mul, ← ofReal_inv,
      re_ofReal_mul, trace_sigmaMatrix_add_conjTranspose]
  rw [unitaryLagrangian, h2]
  simp only [h1]
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ => ?_
    field_simp
    ring
  · field_simp

/-- **The two forms of the Lagrangian agree.** -/
theorem unitaryLagrangian_eq_sigmaLagrangian {f : ℝ} (hf : f ≠ 0) (m : ℝ) (p : Fin 3 → ℝ)
    (dp : Fin 4 → Fin 3 → ℝ) :
    unitaryLagrangian f m (unitaryField f (Fin.cons (sigmaField f p) p))
        (fun μ => unitaryField f (Fin.cons (sigmaDeriv f p dp μ) (dp μ)))
      = sigmaLagrangian f m p dp := by
  have h : ∀ μ, fieldSq (Fin.cons (sigmaDeriv f p dp μ) (dp μ))
      = sigmaDeriv f p dp μ ^ 2 + ∑ a, dp μ a ^ 2 := by
    intro μ
    rw [fieldSq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [unitaryLagrangian_unitaryField hf, sigmaLagrangian, Fin.cons_zero]
  simp only [h, minkowski_eq_sum, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- `U` is in `SU(2)` for `π² ≤ f²`. -/
theorem unitaryField_mem_specialUnitaryGroup {f : ℝ} (hf : f ≠ 0) {p : Fin 3 → ℝ}
    (hp : ∑ a, p a ^ 2 ≤ f ^ 2) :
    unitaryField f (Fin.cons (sigmaField f p) p) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  set φ : Fin 4 → ℝ := Fin.cons (sigmaField f p) p with hφ
  have hsq : fieldSq φ = f ^ 2 := by
    rw [fieldSq, Fin.sum_univ_succ]
    simp only [hφ, Fin.cons_zero, Fin.cons_succ]
    rw [sigmaField, Real.sq_sqrt (sub_nonneg.2 hp), sub_add_cancel]
  have hf' : (f : ℂ) ≠ 0 := ofReal_ne_zero.2 hf
  have hs : star ((f : ℂ)⁻¹) = (f : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, conj_ofReal]
  have h1 : sigmaMatrix φ * (sigmaMatrix φ)ᴴ = ((f : ℂ) ^ 2) • 1 := by
    rw [← adjugate_sigmaMatrix, mul_adjugate, det_sigmaMatrix, hsq, ofReal_pow]
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [unitaryField, star_eq_conjTranspose, conjTranspose_smul, hs, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, h1, smul_smul,
      show (f : ℂ)⁻¹ * (f : ℂ)⁻¹ * (f : ℂ) ^ 2 = 1 by field_simp, one_smul]
  · rw [unitaryField, det_smul, Fintype.card_fin, det_sigmaMatrix, hsq, ofReal_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hf')]

/-- **The symmetry** `U ↦ L U R†`: without a mass term for all unitary `L`, `R`; with a mass
term for `L = R`. -/
theorem unitaryLagrangian_symmetry {f m : ℝ} {L R : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L ∈ unitaryGroup (Fin 2) ℂ) (hR : R ∈ unitaryGroup (Fin 2) ℂ) (h : m = 0 ∨ L = R)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (dU : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryLagrangian f m (L * U * Rᴴ) (fun μ => L * dU μ * Rᴴ) = unitaryLagrangian f m U dU := by
  have hLu : Lᴴ * L = 1 := mem_unitaryGroup_iff'.1 hL
  have hRu : Rᴴ * R = 1 := mem_unitaryGroup_iff'.1 hR
  have hk : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ((L * X * Rᴴ)ᴴ * (L * X * Rᴴ)).trace = (Xᴴ * X).trace := by
    intro X
    have e : (L * X * Rᴴ)ᴴ * (L * X * Rᴴ) = R * (Xᴴ * X) * Rᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Lᴴ, hLu, Matrix.one_mul]
    rw [e, trace_mul_cycle, hRu, Matrix.one_mul]
  rw [unitaryLagrangian, unitaryLagrangian]
  simp only [hk]
  rcases h with rfl | rfl
  · rw [zero_pow two_ne_zero, mul_zero, zero_div, zero_mul, zero_mul]
  · have htr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (L * X * Lᴴ).trace = X.trace := fun X => by
      rw [trace_mul_cycle, hLu, Matrix.one_mul]
    have e : (L * U * Lᴴ)ᴴ = L * Uᴴ * Lᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, trace_add, htr, htr, ← trace_add]

/-- **The constant term**: at `π = 0` the Lagrangian is `f² m²`. -/
theorem unitaryLagrangian_vacuum (f m : ℝ) : unitaryLagrangian f m 1 0 = f ^ 2 * m ^ 2 := by
  have h : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1ᴴ).trace.re = 4 := by
    rw [conjTranspose_one, trace_add, trace_one, Fintype.card_fin]
    norm_num
  rw [unitaryLagrangian, h]
  simp

/-! ### The jets are the derivatives of fields -/

/-- `∂_μ σ = -(π·∂_μ π)/σ` for a differentiable field with `π² < f²`. -/
theorem partialDeriv_sigma {f : ℝ} {π : FourVector → Fin 3 → ℝ} {x : FourVector}
    (hπ : DifferentiableAt ℝ π x) (h : ∑ a, π x a ^ 2 < f ^ 2) (μ : Fin 4) :
    partialDeriv μ (fun y => sigmaField f (π y)) x
      = sigmaDeriv f (π x) (fun ν => partialDeriv ν π x) μ := by
  have ha : ∀ a, HasFDerivAt (fun y => π y a)
      ((ContinuousLinearMap.proj a).comp (fderiv ℝ π x)) x := fun a =>
    hasFDerivAt_pi'.1 hπ.hasFDerivAt a
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (ha a).pow 2
  have h0 : f ^ 2 - ∑ a, π x a ^ 2 ≠ 0 := (sub_pos.2 h).ne'
  have hs := (hsum.const_sub (f ^ 2)).sqrt h0
  unfold partialDeriv sigmaField
  rw [hs.fderiv]
  simp only [sigmaDeriv, pionCurrent, sigmaField, _root_.smul_apply,
    _root_.neg_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Fin.sum_univ_three]
  have hr : √(f ^ 2 - (π x 0 ^ 2 + π x 1 ^ 2 + π x 2 ^ 2)) ≠ 0 := by
    rw [← Fin.sum_univ_three fun a => π x a ^ 2]
    exact (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
  field_simp
  ring

/-- The derivatives of the entries of `U` are those of the fields. -/
theorem partialDeriv_unitaryField (f : ℝ) {φ : FourVector → Fin 4 → ℝ} {x : FourVector}
    (hφ : DifferentiableAt ℝ φ x) (μ : Fin 4) (i j : Fin 2) :
    partialDeriv μ (fun y => unitaryField f (φ y) i j) x
      = unitaryField f (partialDeriv μ φ x) i j := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => unitaryField f v i j
      map_add' := fun v w => by
        simp only [unitaryField, sigmaMatrix_add, smul_add, Matrix.add_apply]
      map_smul' := fun c v => by
        simp only [unitaryField, sigmaMatrix_smul, Matrix.smul_apply, RingHom.id_apply,
          smul_eq_mul, real_smul]
        ring }
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp x hφ.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv (Pi.single μ 1)

/-! ### The expansion in the pion field -/

/-- `ℒ₂ = ½ ∂π·∂π - ½ m² π²`. -/
noncomputable def quadraticLagrangian (m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (∑ a, minkowski (fun μ => dp μ a) (fun μ => dp μ a)) / 2 - m ^ 2 * (∑ a, p a ^ 2) / 2

/-- `ℒ₄ = (π·∂π)²/(2f²) - m² (π²)²/(8f²)`. -/
noncomputable def quarticLagrangian (f m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : ℝ :=
  minkowski (pionCurrent p dp) (pionCurrent p dp) / (2 * f ^ 2)
    - m ^ 2 * (∑ a, p a ^ 2) ^ 2 / (8 * f ^ 2)

/-- The exact difference of the Lagrangian and its terms up to fourth order. -/
theorem sigmaLagrangian_sub {f m : ℝ} (hf : 0 < f) {p : Fin 3 → ℝ} (dp : Fin 4 → Fin 3 → ℝ)
    (hp : ∑ a, p a ^ 2 < f ^ 2) :
    sigmaLagrangian f m p dp
        - (f ^ 2 * m ^ 2 + quadraticLagrangian m p dp + quarticLagrangian f m p dp)
      = minkowski (pionCurrent p dp) (pionCurrent p dp) * (∑ a, p a ^ 2)
          / (2 * f ^ 2 * (f ^ 2 - ∑ a, p a ^ 2))
        + f ^ 2 * m ^ 2 * (√(1 - (∑ a, p a ^ 2) / f ^ 2)
          - (1 - (∑ a, p a ^ 2) / f ^ 2 / 2 - ((∑ a, p a ^ 2) / f ^ 2) ^ 2 / 8)) := by
  set P := ∑ a, p a ^ 2 with hP
  have hD : 0 < f ^ 2 - P := sub_pos.2 hp
  have hs : sigmaDeriv f p dp = (-(sigmaField f p)⁻¹) • pionCurrent p dp := by
    funext μ
    rw [Pi.smul_apply, smul_eq_mul, sigmaDeriv]
    ring
  have hroot : sigmaField f p = f * √(1 - P / f ^ 2) := by
    have e : f ^ 2 - P = f ^ 2 * (1 - P / f ^ 2) := by field_simp
    rw [sigmaField, ← hP, e, Real.sqrt_mul (sq_nonneg f), Real.sqrt_sq hf.le]
  have hsq : sigmaField f p ^ 2 = f ^ 2 - P := Real.sq_sqrt hD.le
  have hm : minkowski (sigmaDeriv f p dp) (sigmaDeriv f p dp)
      = minkowski (pionCurrent p dp) (pionCurrent p dp) / (f ^ 2 - P) := by
    rw [hs]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, neg_mul_neg, ← mul_inv, ← pow_two, hsq, inv_mul_eq_div]
  rw [sigmaLagrangian, hm, hroot, quadraticLagrangian, quarticLagrangian, ← hP]
  field_simp
  ring

private theorem sum_sq_smul (ε : ℝ) (p : Fin 3 → ℝ) :
    ∑ a, (ε • p) a ^ 2 = ε ^ 2 * ∑ a, p a ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem minkowski_pionCurrent_smul (ε : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    minkowski (pionCurrent (ε • p) (ε • dp)) (pionCurrent (ε • p) (ε • dp))
      = ε ^ 4 * minkowski (pionCurrent p dp) (pionCurrent p dp) := by
  have h : pionCurrent (ε • p) (ε • dp) = ε ^ 2 • pionCurrent p dp := by
    funext μ
    simp only [pionCurrent, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem quadraticLagrangian_smul (m ε : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    quadraticLagrangian m (ε • p) (ε • dp) = ε ^ 2 * quadraticLagrangian m p dp := by
  simp only [quadraticLagrangian, minkowski_eq_sum, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private theorem quarticLagrangian_smul (f m ε : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    quarticLagrangian f m (ε • p) (ε • dp) = ε ^ 4 * quarticLagrangian f m p dp := by
  rw [quarticLagrangian, quarticLagrangian, minkowski_pionCurrent_smul, sum_sq_smul]
  ring

/-- `ε⁶` times a function that is continuous at `0` is `O(ε⁶)`. -/
private theorem isBigO_pow_six_mul {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    (fun ε => ε ^ 6 * g ε) =O[𝓝 0] fun ε => ε ^ 6 := by
  have h := (isBigO_refl (fun ε : ℝ => ε ^ 6) (𝓝 0)).mul (hg.tendsto.isBigO_one ℝ)
  simpa only [mul_one] using h

/-- **The expansion to fourth order**, along `ε π` with fields that may depend on `ε`: the
remainder is of sixth order. -/
theorem sigmaLagrangian_expansion_of_continuousAt {f : ℝ} (hf : 0 < f) (m : ℝ)
    {p : ℝ → Fin 3 → ℝ} {dp : ℝ → Fin 4 → Fin 3 → ℝ} (hp : ContinuousAt p 0)
    (hdp : ContinuousAt dp 0) :
    (fun ε : ℝ => sigmaLagrangian f m (ε • p ε) (ε • dp ε)
        - (f ^ 2 * m ^ 2 + ε ^ 2 * quadraticLagrangian m (p ε) (dp ε)
          + ε ^ 4 * quarticLagrangian f m (p ε) (dp ε)))
      =O[𝓝 0] fun ε => ε ^ 6 := by
  set P : ℝ → ℝ := fun ε => ∑ a, p ε a ^ 2 with hPdef
  set C : ℝ → ℝ := fun ε => minkowski (pionCurrent (p ε) (dp ε)) (pionCurrent (p ε) (dp ε))
    with hCdef
  have hpa : ∀ a, ContinuousAt (fun ε => p ε a) 0 := continuousAt_pi.1 hp
  have hdpa : ∀ μ a, ContinuousAt (fun ε => dp ε μ a) 0 := fun μ a =>
    continuousAt_pi.1 (continuousAt_pi.1 hdp μ) a
  have hP : ContinuousAt P 0 := by
    simp only [hPdef, Fin.sum_univ_three]
    fun_prop
  have hC : ContinuousAt C 0 := by
    simp only [hCdef, minkowski_eq_sum, pionCurrent, Fin.sum_univ_three, Fin.sum_univ_four]
    fun_prop
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ^ 2 * P ε < f ^ 2 := by
    have h : ContinuousAt (fun ε => ε ^ 2 * P ε) 0 := (continuousAt_id.pow 2).mul hP
    exact h.eventually_lt_const (by simpa using pow_pos hf 2)
  have hP2 : ∀ ε, ∑ a, (ε • p ε) a ^ 2 = ε ^ 2 * P ε := fun ε => sum_sq_smul ε (p ε)
  have hC2 : ∀ ε, minkowski (pionCurrent (ε • p ε) (ε • dp ε))
      (pionCurrent (ε • p ε) (ε • dp ε)) = ε ^ 4 * C ε := fun ε =>
    minkowski_pionCurrent_smul ε (p ε) (dp ε)
  have h2 : ∀ ε, quadraticLagrangian m (ε • p ε) (ε • dp ε)
      = ε ^ 2 * quadraticLagrangian m (p ε) (dp ε) := fun ε =>
    quadraticLagrangian_smul m ε (p ε) (dp ε)
  have h4 : ∀ ε, quarticLagrangian f m (ε • p ε) (ε • dp ε)
      = ε ^ 4 * quarticLagrangian f m (p ε) (dp ε) := fun ε =>
    quarticLagrangian_smul f m ε (p ε) (dp ε)
  -- the first part of the remainder
  have hA : (fun ε => ε ^ 4 * C ε * (ε ^ 2 * P ε) / (2 * f ^ 2 * (f ^ 2 - ε ^ 2 * P ε)))
      =O[𝓝 0] fun ε => ε ^ 6 := by
    have hg : ContinuousAt (fun ε => C ε * P ε / (2 * f ^ 2 * (f ^ 2 - ε ^ 2 * P ε))) 0 := by
      refine (hC.mul hP).div (continuousAt_const.mul
        (continuousAt_const.sub ((continuousAt_id.pow 2).mul hP))) ?_
      simp [hf.ne']
    refine (isBigO_pow_six_mul hg).congr_left fun ε => ?_
    ring
  have hB : (fun ε => f ^ 2 * m ^ 2 * (√(1 - ε ^ 2 * P ε / f ^ 2)
      - (1 - ε ^ 2 * P ε / f ^ 2 / 2 - (ε ^ 2 * P ε / f ^ 2) ^ 2 / 8)))
      =O[𝓝 0] fun ε => ε ^ 6 := by
    refine IsBigO.const_mul_left ?_ _
    have hbig : (fun ε => (ε ^ 2 * P ε / f ^ 2) ^ 3) =O[𝓝 0] fun ε => ε ^ 6 := by
      have hg : ContinuousAt (fun ε => (P ε / f ^ 2) ^ 3) 0 := (hP.div_const _).pow 3
      refine (isBigO_pow_six_mul hg).congr_left fun ε => ?_
      ring
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) hbig
    filter_upwards [hsmall] with ε hε
    have h0 : 0 ≤ ε ^ 2 * P ε / f ^ 2 := by
      have : 0 ≤ P ε := Finset.sum_nonneg fun a _ => sq_nonneg _
      positivity
    have h1 : ε ^ 2 * P ε / f ^ 2 ≤ 1 := (div_le_one (pow_pos hf 2)).2 hε.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg h0 3)]
    exact (abs_sqrt_one_sub_sub_le h0 h1).trans (by linarith [pow_nonneg h0 3])
  refine (hA.add hB).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsmall] with ε hε
  have h := sigmaLagrangian_sub (m := m) hf (p := ε • p ε) (ε • dp ε) (by rwa [hP2])
  rw [h2, h4, hC2, hP2] at h
  exact h.symm

/-- **The expansion of the Lagrangian** along `ε π`:
`ℒ = f²m² + ε² ℒ₂ + ε⁴ ℒ₄ + O(ε⁶)`. -/
theorem sigmaLagrangian_expansion {f : ℝ} (hf : 0 < f) (m : ℝ) (p : Fin 3 → ℝ)
    (dp : Fin 4 → Fin 3 → ℝ) :
    (fun ε : ℝ => sigmaLagrangian f m (ε • p) (ε • dp)
        - (f ^ 2 * m ^ 2 + ε ^ 2 * quadraticLagrangian m p dp
          + ε ^ 4 * quarticLagrangian f m p dp)) =O[𝓝 0] fun ε => ε ^ 6 :=
  sigmaLagrangian_expansion_of_continuousAt hf m continuousAt_const continuousAt_const

end PhysicsMath.ParticlePhysics.ChiralSymmetry
