module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Eady's problem: from the equations to the dimensionless form

A stratified rotating fluid between two plates at `x₃ = 0` and `x₃ = H`, with the buoyancy
frequency `N` and the Coriolis parameter `f` constant, carries the flow `Λ x₃` in the direction
`x₁`; by the thermal wind it goes with a temperature that falls towards `+x₂`. Small disturbances
obey the linear quasi-geostrophic equations for the stream function `ψ`:
`(∂ₜ + Λx₃∂₁)(∂₁²ψ + ∂₂²ψ + (f/N)² ∂₃²ψ) = 0` inside, `(∂ₜ + Λx₃∂₁) ∂₃ψ = Λ ∂₁ψ` at the
plates.

A mode `φ(x₃) e^{i(kx₁ + lx₂ − kct)}` with `Im c ≠ 0` becomes, in the variables `z = x₃/H`,
`ĉ = c/(ΛH)` and `μ = NH√(k² + l²)/f`: `φ'' = μ² φ`, `(z − ĉ) φ' = φ` at `z = 0, 1`.
`Eady.lean` solves this problem.

## Physical assumptions
The linear **quasi-geostrophic equations** between rigid plates without beta effect
(`IsEadyFlow`) are inputs that describe the system; they are not derived here.

## Main definitions
- `IsEadyFlow`, `eadyMode`, `IsEadyMode`

## Main results
- `isEadyFlow_eadyMode_iff`: a mode solves the equations iff `φ` solves the problem in `x₃`
- `eadyMode_conditions_iff`: the dimensionless form

## Not covered
Disturbances that do not have the form of a single mode, and the derivation of the equations.

## References
- E. T. Eady, *Long Waves and Cyclone Waves*, Tellus **1**, 33 (1949)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open Complex (I ofRealCLM)

namespace PhysicsMath.FluidDynamics.Rotating

/-- The **linear quasi-geostrophic equations of Eady**: disturbances `ψ` of the flow `Λ x₃` between
plates at `x₃ = 0` and `x₃ = H`. -/
structure IsEadyFlow (f N Λ H : ℝ) (ψ : Event → ℂ) : Prop where
  contDiff_stream : ContDiff ℝ 3 ψ
  /-- The potential vorticity of the disturbance is carried by the flow. -/
  interior : ∀ x : Event, x 3 ∈ Icc 0 H →
    let q := fun y => partialDeriv 1 (partialDeriv 1 ψ) y + partialDeriv 2 (partialDeriv 2 ψ) y
      + (f / N) ^ 2 • partialDeriv 3 (partialDeriv 3 ψ) y
    partialDeriv 0 q x + (Λ * x 3) • partialDeriv 1 q x = 0
  /-- No flow through the plates: the buoyancy is carried along them. -/
  plates : ∀ x : Event, x 3 = 0 ∨ x 3 = H →
    partialDeriv 0 (partialDeriv 3 ψ) x + (Λ * x 3) • partialDeriv 1 (partialDeriv 3 ψ) x
      = Λ • partialDeriv 1 ψ x

/-- The mode `φ(x₃) e^{i(kx₁ + lx₂ − kct)}` with a complex speed `c`. -/
noncomputable def eadyMode (k l : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Event → ℂ :=
  fun x => φ (x 3) * Complex.exp (I * (k * (x 1 : ℂ) + l * x 2 - k * c * x 0))

/-- The dimensionless problem of Eady: `φ'' = μ² φ` on `[0, 1]` and `(z − c) φ' = φ` at both
ends. -/
structure IsEadyMode (μ : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop where
  contDiff_amplitude : ContDiff ℝ 2 φ
  eq : ∀ z ∈ Icc (0 : ℝ) 1, deriv (deriv φ) z = μ ^ 2 * φ z
  lower : -c * deriv φ 0 = φ 0
  upper : (1 - c) * deriv φ 1 = φ 1

private theorem partialDeriv_eadyMode {k l : ℝ} {c : ℂ} {g g' : ℝ → ℂ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (κ : Fin 4) (x : Event) :
    partialDeriv κ (eadyMode k l c g) x
      = eadyMode k l c g' x * (Pi.single κ 1 : Event) 3
        + eadyMode k l c g x * (I * (k * ((Pi.single κ 1 : Event) 1 : ℂ)
          + l * (Pi.single κ 1 : Event) 2 - k * c * (Pi.single κ 1 : Event) 0)) := by
  have p : ∀ i : Fin 4, HasFDerivAt (fun y : Event => ((y i : ℝ) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)) x :=
    fun i => ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have h1 := (hg (x 3)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 x)
  have h2 := (((((p 1).const_mul (k : ℂ)).add ((p 2).const_mul (l : ℂ))).sub
    ((p 0).const_mul (k * c : ℂ))).const_mul I).cexp
  have h : HasFDerivAt (eadyMode k l c g) _ x := h1.mul h2
  rw [partialDeriv, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Pi.add_apply, Pi.sub_apply, Complex.real_smul,
    eadyMode]
  ring

private theorem contDiff_eadyMode {k l : ℝ} {c : ℂ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 3 (eadyMode k l c φ) := by
  have p : ∀ i : Fin 4, ContDiff ℝ 3 fun y : Event => ((y i : ℝ) : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
  exact (hφ.comp (contDiff_pi.1 contDiff_id 3)).mul
    ((contDiff_const.mul (((contDiff_const.mul (p 1)).add (contDiff_const.mul (p 2))).sub
      (contDiff_const.mul (p 0)))).cexp)

section
variable {k l : ℝ} {c : ℂ} {g g' : ℝ → ℂ}

private theorem partialDeriv_one_eadyMode (hg : ∀ z, HasDerivAt g (g' z) z) :
    partialDeriv 1 (eadyMode k l c g) = eadyMode k l c fun z => g z * (I * k) := by
  funext x
  rw [partialDeriv_eadyMode hg]
  simp [eadyMode]
  ring

private theorem partialDeriv_two_eadyMode (hg : ∀ z, HasDerivAt g (g' z) z) :
    partialDeriv 2 (eadyMode k l c g) = eadyMode k l c fun z => g z * (I * l) := by
  funext x
  rw [partialDeriv_eadyMode hg]
  simp [eadyMode]
  ring

private theorem partialDeriv_three_eadyMode (hg : ∀ z, HasDerivAt g (g' z) z) :
    partialDeriv 3 (eadyMode k l c g) = eadyMode k l c g' := by
  funext x
  rw [partialDeriv_eadyMode hg]
  simp [eadyMode]

private theorem partialDeriv_zero_eadyMode (hg : ∀ z, HasDerivAt g (g' z) z) (x : Event) :
    partialDeriv 0 (eadyMode k l c g) x = eadyMode k l c g x * (I * -(k * c)) := by
  rw [partialDeriv_eadyMode hg]
  simp

end

/-- **A mode solves the linear quasi-geostrophic equations** with `Im c ≠ 0` iff it solves
`(f/N)² φ'' = (k² + l²) φ` with `(Λx₃ − c) φ' = Λ φ` at the plates, for `k ≠ 0`. -/
theorem isEadyFlow_eadyMode_iff {f N Λ H k l : ℝ} (hk : k ≠ 0) {c : ℂ}
    (hc : c.im ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ) :
    IsEadyFlow f N Λ H (eadyMode k l c φ) ↔
      (∀ z ∈ Icc 0 H, ((f / N) ^ 2 : ℝ) * deriv (deriv φ) z = ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * φ z)
        ∧ -c * deriv φ 0 = Λ * φ 0 ∧ (Λ * H - c) * deriv φ H = Λ * φ H := by
  have φ2 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) φ from hφ)).2.2
  have φ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) (deriv φ) from φ2)).2.2
  have d0 : ∀ z, HasDerivAt φ (deriv φ z) z := fun z =>
    (hφ.differentiable (by norm_num) z).hasDerivAt
  have d1 : ∀ z, HasDerivAt (deriv φ) (deriv (deriv φ) z) z := fun z =>
    (φ2.differentiable two_ne_zero z).hasDerivAt
  have d2 : ∀ z, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z := fun z =>
    (φ1.differentiable one_ne_zero z).hasDerivAt
  set χ : ℝ → ℂ := fun z => ((f / N) ^ 2 : ℝ) * deriv (deriv φ) z
    - ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * φ z with hχ
  have dχ : ∀ z, HasDerivAt χ (((f / N) ^ 2 : ℝ) * deriv (deriv (deriv φ)) z
      - ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * deriv φ z) z := fun z =>
    ((d2 z).const_mul _).sub ((d0 z).const_mul _)
  have pv : (fun y => partialDeriv 1 (partialDeriv 1 (eadyMode k l c φ)) y
      + partialDeriv 2 (partialDeriv 2 (eadyMode k l c φ)) y
      + (f / N) ^ 2 • partialDeriv 3 (partialDeriv 3 (eadyMode k l c φ)) y)
      = eadyMode k l c χ := by
    funext y
    rw [partialDeriv_one_eadyMode d0, partialDeriv_one_eadyMode fun z => (d0 z).mul_const _,
      partialDeriv_two_eadyMode d0, partialDeriv_two_eadyMode fun z => (d0 z).mul_const _,
      partialDeriv_three_eadyMode d0, partialDeriv_three_eadyMode d1]
    simp only [eadyMode, hχ, Complex.real_smul]
    push_cast
    linear_combination (((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * φ (y 3)
      * Complex.exp (I * (k * (y 1 : ℂ) + l * y 2 - k * c * y 0))) * Complex.I_sq
  set E : Event → ℂ := fun x => Complex.exp (I * (k * (x 1 : ℂ) + l * x 2 - k * c * x 0)) with hE
  have ne : ∀ x, I * k * E x ≠ 0 := fun x =>
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hk))
      (Complex.exp_ne_zero _)
  have inner : ∀ x : Event, partialDeriv 0 (eadyMode k l c χ) x
      + (Λ * x 3) • partialDeriv 1 (eadyMode k l c χ) x
      = I * k * E x * (((Λ * x 3 : ℝ) - c) * χ (x 3)) := by
    intro x
    rw [partialDeriv_zero_eadyMode dχ, partialDeriv_one_eadyMode dχ, Complex.real_smul]
    simp only [eadyMode, hE]
    ring
  have wall : ∀ x : Event, partialDeriv 0 (partialDeriv 3 (eadyMode k l c φ)) x
      + (Λ * x 3) • partialDeriv 1 (partialDeriv 3 (eadyMode k l c φ)) x
      - Λ • partialDeriv 1 (eadyMode k l c φ) x
      = I * k * E x * (((Λ * x 3 : ℝ) - c) * deriv φ (x 3) - Λ * φ (x 3)) := by
    intro x
    rw [partialDeriv_three_eadyMode d0, partialDeriv_zero_eadyMode d1, partialDeriv_one_eadyMode d1,
      partialDeriv_one_eadyMode d0, Complex.real_smul, Complex.real_smul]
    simp only [eadyMode, hE]
    ring
  have nec : ∀ z : ℝ, ((Λ * z : ℝ) : ℂ) - c ≠ 0 := fun z e => hc (by
    have := congrArg Complex.im e
    simpa using this)
  constructor
  · intro h
    refine ⟨fun z hz => ?_, ?_, ?_⟩
    · have e := h.interior ![0, 0, 0, z] (by simpa using hz)
      simp only [pv, inner] at e
      have e' := (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (ne _))).resolve_left (nec _)
      simpa only [hχ, Matrix.cons_val, sub_eq_zero] using e'
    · have e := wall ![0, 0, 0, 0]
      rw [h.plates _ (Or.inl (by simp)), sub_self] at e
      have e' := (mul_eq_zero.1 e.symm).resolve_left (ne _)
      simpa [sub_eq_zero] using e'
    · have e := wall ![0, 0, 0, H]
      rw [h.plates _ (Or.inr (by simp)), sub_self] at e
      have e' := (mul_eq_zero.1 e.symm).resolve_left (ne _)
      simpa [sub_eq_zero] using e'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨contDiff_eadyMode hφ, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [pv, inner]
      rw [show χ (x 3) = 0 from sub_eq_zero.2 (h1 _ hx), mul_zero, mul_zero]
    · rw [← sub_eq_zero, wall]
      refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
      rcases hx with hx | hx <;> rw [hx]
      · simpa using h2
      · simpa using h3

/-- **The dimensionless form**: with `φ(x₃) = χ(x₃/H)`, `c = ΛH ĉ` and `μ = NH√(k² + l²)/f` the
conditions of `isEadyFlow_eadyMode_iff` are Eady's dimensionless problem. -/
theorem eadyMode_conditions_iff {f N Λ H k l : ℝ} (hf : f ≠ 0) (hN : N ≠ 0) (hΛ : Λ ≠ 0)
    (hH : 0 < H) {c : ℂ} {χ : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) :
    let μ := N * H * √(k ^ 2 + l ^ 2) / f
    let φ := fun x => χ (x / H)
    ((∀ z ∈ Icc 0 H, ((f / N) ^ 2 : ℝ) * deriv (deriv φ) z = ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * φ z)
        ∧ -(Λ * H * c) * deriv φ 0 = Λ * φ 0
        ∧ (Λ * H - Λ * H * c) * deriv φ H = Λ * φ H) ↔ IsEadyMode μ c χ := by
  intro μ φ
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hH.ne'
  have hΛ' : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΛ
  have χ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) χ from hχ)).2.2
  have s : ∀ {g g' : ℝ → ℂ}, (∀ z, HasDerivAt g (g' z) z) → ∀ z,
      HasDerivAt (fun x => g (x / H)) (g' (z / H) / H) z := fun {g g'} hg z => by
    refine ((hg _).scomp z ((hasDerivAt_id z).div_const H)).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    simp only [id_eq]
    ring_nf
  have dφ : deriv φ = fun z => deriv χ (z / H) / H :=
    funext fun z => (s (fun w => (hχ.differentiable two_ne_zero w).hasDerivAt) z).deriv
  have ddφ : ∀ z, deriv (deriv φ) z = deriv (deriv χ) (z / H) / H / H := fun z => by
    rw [dφ]
    exact ((s (fun w => (χ1.differentiable one_ne_zero w).hasDerivAt) z).div_const _).deriv
  have hμ : ((f / N) ^ 2 : ℝ) * (μ : ℝ) ^ 2 = H ^ 2 * (k ^ 2 + l ^ 2) := by
    simp only [μ, div_pow, mul_pow]
    rw [sq_sqrt (by positivity)]
    field_simp
  have hμ' : (((f / N) ^ 2 : ℝ) : ℂ) * (μ : ℂ) ^ 2 = (H : ℂ) ^ 2 * ((k ^ 2 + l ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hμ
  have hfN : (((f / N) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (div_ne_zero hf hN))
  have inner : ∀ z, (((f / N) ^ 2 : ℝ) * deriv (deriv φ) z = ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * φ z
      ↔ deriv (deriv χ) (z / H) = μ ^ 2 * χ (z / H)) := by
    intro z
    have e : ((k ^ 2 + l ^ 2 : ℝ) : ℂ) * φ z
        = (((f / N) ^ 2 : ℝ) : ℂ) * (μ ^ 2 * χ (z / H) / H / H) := by
      simp only [φ]
      field_simp
      push_cast at hμ' ⊢
      linear_combination (-χ (z / H)) * hμ'
    rw [ddφ, e, mul_right_inj' hfN, div_left_inj₀ hH', div_left_inj₀ hH']
  have lo : (-(Λ * H * c) * deriv φ 0 = Λ * φ 0 ↔ -c * deriv χ 0 = χ 0) := by
    have e : -(Λ * H * c) * deriv φ 0 = Λ * (-c * deriv χ 0) := by
      rw [dφ]
      simp only [zero_div]
      field_simp
    have e' : φ 0 = χ 0 := by simp [φ]
    rw [e, e', mul_right_inj' hΛ']
  have up : ((Λ * H - Λ * H * c) * deriv φ H = Λ * φ H ↔ (1 - c) * deriv χ 1 = χ 1) := by
    have e : (Λ * H - Λ * H * c) * deriv φ H = Λ * ((1 - c) * deriv χ 1) := by
      rw [dφ]
      simp only [div_self hH.ne']
      field_simp
    have e' : φ H = χ 1 := by simp [φ, hH.ne']
    rw [e, e', mul_right_inj' hΛ']
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hχ, fun z hz => ?_, lo.1 h2, up.1 h3⟩
    have m : H * z ∈ Icc 0 H :=
      ⟨mul_nonneg hH.le hz.1, mul_le_of_le_one_right hH.le hz.2⟩
    simpa [hH.ne'] using (inner _).1 (h1 _ m)
  · intro h
    refine ⟨fun z hz => (inner z).2 (h.eq _ ⟨div_nonneg hz.1 hH.le,
      div_le_one_of_le₀ hz.2 hH.le⟩), lo.2 h.lower, up.2 h.upper⟩

end PhysicsMath.FluidDynamics.Rotating
