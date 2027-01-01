module

public import PhysicsMath.Mathematics.TrigOfSquare
public import PhysicsMath.Optics.Layers.Crystal
public import PhysicsMath.Optics.TransformationOptics.Transformation

/-!
# Fine layers of two materials are a uniaxial crystal

A stack of layers of two materials with the permittivities `ε₁`, `ε₂` of **any sign** and `μ = 1`.
With the wave number `β` along the layers, the field in a layer is given by a pair `(u, v)` of
tangential components with `u' = iωw v`, `v' = i(κ/(ωw)) u`, `κ = εω² - β²`, where `w = 1` for the
electric field along the layers (`s`) and `w = ε` for the magnetic field along the layers (`p`).
A wave of Bloch with the wave number `K` across the layers has `cos Kd = Δ`, the half trace of the
transfer matrix of a period `d`. For `d → 0`, `2(1 - Δ)/d²` tends to `ε_∥ω² - β²` (`s`) and to
`ε_∥(ω² - β²/ε_⊥)` (`p`), with `ε_∥ = f₁ε₁ + f₂ε₂` and `1/ε_⊥ = f₁/ε₁ + f₂/ε₂`.

## Physical assumptions
- The macroscopic Maxwell equations at one frequency as in `TransformationOptics/`, with
  `ε` a real number in each layer and `μ = 1`: the materials are inputs that describe the system.
  Negative `ε` stands for a metal without losses.
- At the faces of the layers the tangential components of `E` and `H` are continuous, so `(u, v)`
  is continuous.

Not covered: losses, that every solution in a layer has this form, layers that are not fine
compared with the wavelength beyond the exact half trace, and the limit for fields (only the half
trace and the Bloch wave numbers converge here).

## Main definitions
- `layerWeight`, `layerKappa`, `layerTransfer`, `layerE`, `layerH`
- `layerHalfTrace`, `parallelPermittivity`, `inversePerpPermittivity`

## Main results
- `solvesMaterial_layer`: the fields of a pair `(u, v)` solve Maxwell's equations
- `hasDerivAt_layerTransfer`: the transfer matrix gives the pairs
- `trace_layerTransfer_mul`, `exists_bloch_iff`: `cos Kd = Δ`
- `halfTrace_eq_layerHalfTrace`: agreement with `Layers/` for `ε > 0`
- `tendsto_layerHalfTrace_s`, `tendsto_layerHalfTrace_p`

## References
- S. M. Rytov, *Electromagnetic properties of a finely stratified medium*, Sov. Phys. JETP **2**,
  466 (1956)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Optics.Layers PhysicsMath.Optics.TransformationOptics
open scoped Topology

namespace PhysicsMath.Optics.Metamaterials

variable {σ : Polarization} {ω β ε ε₁ ε₂ d₁ d₂ f₁ f₂ : ℝ}

/-- The weight `w`: `1` for `s` and `ε` for `p`. -/
def layerWeight (σ : Polarization) (ε : ℝ) : ℝ :=
  match σ with
  | .s => 1
  | .p => ε

/-- The square `κ = εω² - β²` of the wave number across a layer. It may be negative. -/
def layerKappa (ω β ε : ℝ) : ℝ := ε * ω ^ 2 - β ^ 2

/-- The matrix that takes `(u, v)` across a distance `t` in a layer. -/
noncomputable def layerTransfer (σ : Polarization) (ω β ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(cosOfSq (layerKappa ω β ε) t : ℂ),
      I * (ω * layerWeight σ ε : ℝ) * sinOfSq (layerKappa ω β ε) t;
    I * (layerKappa ω β ε / (ω * layerWeight σ ε) : ℝ) * sinOfSq (layerKappa ω β ε) t,
      (cosOfSq (layerKappa ω β ε) t : ℂ)]

theorem det_layerTransfer (hω : ω ≠ 0) (hw : layerWeight σ ε ≠ 0) (t : ℝ) :
    (layerTransfer σ ω β ε t).det = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (cosOfSq_sq_add (layerKappa ω β ε) t)
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hw' : (layerWeight σ ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  simp only [ofReal_add, ofReal_mul, ofReal_pow, ofReal_one] at h
  rw [layerTransfer, det_fin_two_of]
  push_cast
  field_simp
  rw [I_sq]
  linear_combination h

/-- **The transfer matrix gives solutions**: `u' = iωw v` and `v' = i(κ/(ωw)) u`. -/
theorem hasDerivAt_layerTransfer (hω : ω ≠ 0) (hw : layerWeight σ ε ≠ 0) (s : Fin 2 → ℂ)
    (z : ℝ) :
    HasDerivAt (fun z => (layerTransfer σ ω β ε z *ᵥ s) 0)
        (I * (ω * layerWeight σ ε : ℝ) * (layerTransfer σ ω β ε z *ᵥ s) 1) z ∧
      HasDerivAt (fun z => (layerTransfer σ ω β ε z *ᵥ s) 1)
        (I * (layerKappa ω β ε / (ω * layerWeight σ ε) : ℝ)
          * (layerTransfer σ ω β ε z *ᵥ s) 0) z := by
  have e0 : ∀ z, (layerTransfer σ ω β ε z *ᵥ s) 0
      = (cosOfSq (layerKappa ω β ε) z : ℂ) * s 0
        + I * (ω * layerWeight σ ε : ℝ) * sinOfSq (layerKappa ω β ε) z * s 1 := fun z => by
    simp [layerTransfer, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ∀ z, (layerTransfer σ ω β ε z *ᵥ s) 1
      = I * (layerKappa ω β ε / (ω * layerWeight σ ε) : ℝ) * sinOfSq (layerKappa ω β ε) z * s 0
        + (cosOfSq (layerKappa ω β ε) z : ℂ) * s 1 := fun z => by
    simp [layerTransfer, mulVec, dotProduct, Fin.sum_univ_two]
  have hC := (hasDerivAt_cosOfSq (layerKappa ω β ε) z).ofReal_comp
  have hS := (hasDerivAt_sinOfSq (layerKappa ω β ε) z).ofReal_comp
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hw' : (layerWeight σ ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  simp only [e0, e1]
  constructor
  · refine ((hC.mul_const (s 0)).add ((hS.const_mul _).mul_const (s 1))).congr_deriv ?_
    push_cast
    field_simp
    linear_combination (-(layerKappa ω β ε : ℂ) * sinOfSq (layerKappa ω β ε) z * s 0) * I_sq
  · refine (((hS.const_mul _).mul_const (s 0)).add (hC.mul_const (s 1))).congr_deriv ?_
    push_cast
    field_simp
    linear_combination (-(layerKappa ω β ε : ℂ) * ω * layerWeight σ ε
      * sinOfSq (layerKappa ω β ε) z * s 1) * I_sq

/-! ### The fields in a layer -/

/-- The electric field of the pair `(u, v)` with the wave number `β` along `x`; the layers are
the planes of constant `z`. For `s` it is `(0, u, 0)`, for `p` it is `(v, 0, -βu/(ωε))`. -/
noncomputable def layerE (σ : Polarization) (ω β ε : ℝ) (u v : ℝ → ℂ) (y : Space) : Fin 3 → ℂ :=
  match σ with
  | .s => ![0, u (y 2) * exp (I * β * y 0), 0]
  | .p => ![v (y 2) * exp (I * β * y 0), 0, -(β / (ω * ε) : ℝ) * u (y 2) * exp (I * β * y 0)]

/-- The magnetic field of the pair `(u, v)`. For `s` it is `(-v, 0, βu/ω)`, for `p` it is
`(0, u, 0)`. -/
noncomputable def layerH (σ : Polarization) (ω β : ℝ) (u v : ℝ → ℂ) (y : Space) : Fin 3 → ℂ :=
  match σ with
  | .s => ![-(v (y 2)) * exp (I * β * y 0), 0, (β / ω : ℝ) * u (y 2) * exp (I * β * y 0)]
  | .p => ![0, u (y 2) * exp (I * β * y 0), 0]

/-- The partial derivatives of a field `f(z) e^{iβx}`. -/
private theorem hasFDerivAt_profile {f : ℝ → ℂ} {f' : ℂ} {y : Space} (hf : HasDerivAt f f' (y 2)) :
    DifferentiableAt ℝ (fun y : Space => f (y 2) * exp (I * β * y 0)) y ∧
      partialDeriv 0 (fun y : Space => f (y 2) * exp (I * β * y 0)) y
        = I * β * (f (y 2) * exp (I * β * y 0)) ∧
      partialDeriv 1 (fun y : Space => f (y 2) * exp (I * β * y 0)) y = 0 ∧
      partialDeriv 2 (fun y : Space => f (y 2) * exp (I * β * y 0)) y
        = f' * exp (I * β * y 0) := by
  have h2 : HasFDerivAt (fun y : Space => f (y 2))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight f') y := by
    have h := hf.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) 2 y)
    exact h
  have h0 : HasFDerivAt (fun y : Space => exp (I * β * y 0))
      (exp (I * β * y 0) • (I * β) • ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)) y :=
    ((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
      ).hasFDerivAt.const_mul (I * β)).cexp
  have h : HasFDerivAt (fun y : Space => f (y 2) * exp (I * β * y 0)) _ y := h2.mul h0
  refine ⟨h.differentiableAt, ?_, ?_, ?_⟩ <;>
    rw [partialDeriv, h.fderiv] <;>
    simp <;> ring

/-- The layer with the electric field along it. -/
private theorem materialAt_layer_s (hω : ω ≠ 0) {u v : ℝ → ℂ} {y : Space}
    (hu : HasDerivAt u (I * (ω : ℝ) * v (y 2)) (y 2))
    (hv : HasDerivAt v (I * (layerKappa ω β ε / ω : ℝ) * u (y 2)) (y 2)) :
    MaterialAt ω (fun _ => diagonal fun _ => ε) (fun _ => diagonal fun _ => 1)
      (layerE .s ω β ε u v) (layerH .s ω β u v) y := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have z : DifferentiableAt ℝ (fun _ : Space => (0 : ℂ)) y := differentiableAt_const _
  obtain ⟨du, au, bu, cu⟩ := hasFDerivAt_profile (β := β) hu
  obtain ⟨dv, av, bv, -⟩ := hasFDerivAt_profile (β := β) hv.neg
  obtain ⟨dw, aw, bw, cw⟩ :=
    hasFDerivAt_profile (β := β) (hu.const_mul ((β / ω : ℝ) : ℂ))
  simp only [Pi.neg_apply, neg_mul _ (cexp _)] at av bv
  refine materialAt_diagonal (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · fin_cases i
    exacts [z, du, z]
  · fin_cases i
    exacts [dv, z, dw]
  · funext i
    fin_cases i <;> simp only [fieldCurl, layerE, layerH, neg_mul _ (cexp _), Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const, au, cu, Pi.smul_apply,
      smul_eq_mul]
    · push_cast
      ring
    · simp
    · push_cast
      field_simp
      ring
  · funext i
    have c := (hasFDerivAt_profile (β := β) hv.neg).2.2.2
    simp only [Pi.neg_apply, neg_mul _ (cexp _)] at c
    fin_cases i <;> simp only [fieldCurl, layerE, layerH, neg_mul _ (cexp _), Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const, bv, c, aw, bw,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    · simp
    · simp only [layerKappa]
      push_cast
      field_simp
      ring
    · simp
  · simp only [Fin.sum_univ_three, layerE, Matrix.cons_val, partialDeriv_const, bu, mul_zero,
      add_zero]
  · simp only [Fin.sum_univ_three, layerH, neg_mul _ (cexp _), Matrix.cons_val,
      partialDeriv_const, av, cw, mul_zero, add_zero]
    push_cast
    field_simp
    ring

/-- The layer with the magnetic field along it. -/
private theorem materialAt_layer_p (hω : ω ≠ 0) (hw : ε ≠ 0) {u v : ℝ → ℂ} {y : Space}
    (hu : HasDerivAt u (I * (ω * ε : ℝ) * v (y 2)) (y 2))
    (hv : HasDerivAt v (I * (layerKappa ω β ε / (ω * ε) : ℝ) * u (y 2)) (y 2)) :
    MaterialAt ω (fun _ => diagonal fun _ => ε) (fun _ => diagonal fun _ => 1)
      (layerE .p ω β ε u v) (layerH .p ω β u v) y := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have z : DifferentiableAt ℝ (fun _ : Space => (0 : ℂ)) y := differentiableAt_const _
  obtain ⟨du, au, bu, cu⟩ := hasFDerivAt_profile (β := β) hu
  obtain ⟨dv, av, bv, cv⟩ := hasFDerivAt_profile (β := β) hv
  have hε : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  obtain ⟨dw, aw, bw, cw⟩ :=
    hasFDerivAt_profile (β := β) (hu.const_mul (-((β / (ω * ε) : ℝ) : ℂ)))
  refine materialAt_diagonal (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · fin_cases i
    exacts [dv, z, dw]
  · fin_cases i
    exacts [z, du, z]
  · funext i
    fin_cases i <;> simp only [fieldCurl, layerE, layerH, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const, cv, bv, aw, bw,
      Pi.smul_apply, smul_eq_mul]
    · simp
    · simp only [layerKappa]
      push_cast
      field_simp
      ring
    · simp
  · funext i
    fin_cases i <;> simp only [fieldCurl, layerE, layerH, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const, au, cu,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    · push_cast
      ring
    · simp
    · push_cast
      field_simp
      ring
  · simp only [Fin.sum_univ_three, layerE, Matrix.cons_val, partialDeriv_const, av, cw, mul_zero,
      add_zero]
    push_cast
    field_simp
    ring
  · simp only [Fin.sum_univ_three, layerH, Matrix.cons_val, partialDeriv_const, bu, mul_zero,
      add_zero]

/-- **The fields of a solution of `u' = iωw v`, `v' = i(κ/(ωw)) u` solve Maxwell's equations** in
the layer `J` with the permittivity `ε` and `μ = 1`. -/
theorem solvesMaterial_layer (hω : ω ≠ 0) (hw : layerWeight σ ε ≠ 0) {J : Set ℝ}
    {u v : ℝ → ℂ} (hu : ∀ z ∈ J, HasDerivAt u (I * (ω * layerWeight σ ε : ℝ) * v z) z)
    (hv : ∀ z ∈ J, HasDerivAt v (I * (layerKappa ω β ε / (ω * layerWeight σ ε) : ℝ) * u z) z) :
    SolvesMaterial ω (fun _ => ε • 1) (fun _ => 1) {y | y 2 ∈ J} (layerE σ ω β ε u v)
      (layerH σ ω β u v) := by
  intro y hy
  rw [smul_one_eq_diagonal, ← diagonal_one]
  cases σ
  · simp only [layerWeight, mul_one] at hu hv
    exact materialAt_layer_s hω (hu _ hy) (hv _ hy)
  · exact materialAt_layer_p hω hw (hu _ hy) (hv _ hy)

/-- The half trace `C₁C₂ - ½(w₂κ₁/w₁ + w₁κ₂/w₂) S₁S₂` of the transfer matrix of a period with
two layers of thickness `d₁` and `d₂`. -/
noncomputable def layerHalfTrace (σ : Polarization) (ω β ε₁ ε₂ d₁ d₂ : ℝ) : ℝ :=
  cosOfSq (layerKappa ω β ε₁) d₁ * cosOfSq (layerKappa ω β ε₂) d₂
    - (layerWeight σ ε₂ / layerWeight σ ε₁ * layerKappa ω β ε₁
        + layerWeight σ ε₁ / layerWeight σ ε₂ * layerKappa ω β ε₂) / 2
      * (sinOfSq (layerKappa ω β ε₁) d₁ * sinOfSq (layerKappa ω β ε₂) d₂)

theorem trace_layerTransfer_mul (hω : ω ≠ 0) (h1 : layerWeight σ ε₁ ≠ 0)
    (h2 : layerWeight σ ε₂ ≠ 0) :
    (layerTransfer σ ω β ε₂ d₂ * layerTransfer σ ω β ε₁ d₁).trace
      = 2 * (layerHalfTrace σ ω β ε₁ ε₂ d₁ d₂ : ℂ) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have h1' : (layerWeight σ ε₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
  have h2' : (layerWeight σ ε₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h2
  simp only [layerTransfer, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, layerHalfTrace]
  push_cast
  field_simp
  rw [I_sq]
  ring

/-- **The waves of Bloch**: a pair at the beginning of a period that is multiplied by `e^{iKD}`
over the period exists exactly if `cos KD = Δ`. -/
theorem exists_bloch_iff (hω : ω ≠ 0) (h1 : layerWeight σ ε₁ ≠ 0)
    (h2 : layerWeight σ ε₂ ≠ 0) (K D : ℝ) :
    (∃ s : Fin 2 → ℂ, s ≠ 0 ∧ (layerTransfer σ ω β ε₂ d₂ * layerTransfer σ ω β ε₁ d₁) *ᵥ s
        = exp (I * (K * D : ℝ)) • s)
      ↔ Real.cos (K * D) = layerHalfTrace σ ω β ε₁ ε₂ d₁ d₂ := by
  set T := layerTransfer σ ω β ε₂ d₂ * layerTransfer σ ω β ε₁ d₁ with hT
  set l := exp (I * (K * D : ℝ)) with hl
  have hl0 : l ≠ 0 := exp_ne_zero _
  have hdet : T.det = 1 := by
    rw [hT, det_mul, det_layerTransfer hω h2, det_layerTransfer hω h1, one_mul]
  have htr : T.trace = 2 * (layerHalfTrace σ ω β ε₁ ε₂ d₁ d₂ : ℂ) :=
    trace_layerTransfer_mul hω h1 h2
  have hchar : (T - l • 1).det = l ^ 2 - T.trace * l + T.det := by
    simp [det_fin_two, trace_fin_two]
    ring
  have hsum : l + l⁻¹ = 2 * (Real.cos (K * D) : ℂ) := by
    rw [hl, ← exp_neg, ofReal_cos, two_cos, mul_comm I, neg_mul]
  have key : (T - l • 1).det = 0 ↔ Real.cos (K * D) = layerHalfTrace σ ω β ε₁ ε₂ d₁ d₂ := by
    have e : (T - l • 1).det = 2 * l * ((Real.cos (K * D) : ℂ)
        - (layerHalfTrace σ ω β ε₁ ε₂ d₁ d₂ : ℂ)) := by
      rw [hchar, htr, hdet]
      have h := congrArg (· * l) hsum
      simp only [add_mul, inv_mul_cancel₀ hl0] at h
      linear_combination h
    rw [e, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hl0), sub_eq_zero, ofReal_inj]
  rw [← key, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- **For `ε₁, ε₂ > 0` this is the half trace of `Layers/`.** -/
theorem halfTrace_eq_layerHalfTrace (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω β)
    (h1 : L₁.M.μ = 1) (h2 : L₂.M.μ = 1) :
    halfTrace σ L₁ L₂ = layerHalfTrace σ ω β L₁.M.ε L₂.M.ε L₁.d L₂.d := by
  have hk : ∀ L : Layer ω β, L.M.μ = 1 → L.p ^ 2 = (layerKappa ω β L.M.ε : ℂ) := by
    intro L hL
    have h := L.dispersion
    rw [hL, ofReal_one, mul_one] at h
    rw [layerKappa]
    push_cast
    linear_combination h
  have k1 := hk L₁ h1
  have k2 := hk L₂ h2
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hp1 := L₁.p_ne_zero
  have hp2 := L₂.p_ne_zero
  have e1 : (L₁.M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 L₁.M.ε_pos.ne'
  have e2 : (L₂.M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 L₂.M.ε_pos.ne'
  rw [halfTrace_eq hω, cos_mul_of_sq_eq k1, cos_mul_of_sq_eq k2, sin_mul_of_sq_eq k1 hp1,
    sin_mul_of_sq_eq k2 hp2, layerHalfTrace]
  cases σ <;> simp only [admittance, layerWeight, h1, h2, ofReal_one, mul_one] <;> push_cast <;>
    rw [← k1, ← k2] <;> field_simp

/-! ### Fine layers -/

/-- The permittivity `ε_∥ = f₁ε₁ + f₂ε₂` for fields along the layers. -/
def parallelPermittivity (f₁ f₂ ε₁ ε₂ : ℝ) : ℝ := f₁ * ε₁ + f₂ * ε₂

/-- The reciprocal `1/ε_⊥ = f₁/ε₁ + f₂/ε₂` of the permittivity across the layers. -/
noncomputable def inversePerpPermittivity (f₁ f₂ ε₁ ε₂ : ℝ) : ℝ := f₁ / ε₁ + f₂ / ε₂

/-- The limit of `2(1 - Δ)/d²` for layers of the thicknesses `f₁d`, `f₂d`. -/
private theorem tendsto_layerHalfTrace (σ : Polarization) (ω β ε₁ ε₂ f₁ f₂ : ℝ) :
    Tendsto (fun d => 2 * (1 - layerHalfTrace σ ω β ε₁ ε₂ (f₁ * d) (f₂ * d)) / d ^ 2) (𝓝[≠] 0)
      (𝓝 (layerKappa ω β ε₁ * f₁ ^ 2 + layerKappa ω β ε₂ * f₂ ^ 2
        + (layerWeight σ ε₂ / layerWeight σ ε₁ * layerKappa ω β ε₁
          + layerWeight σ ε₁ / layerWeight σ ε₂ * layerKappa ω β ε₂) * (f₁ * f₂))) := by
  set κ₁ := layerKappa ω β ε₁ with hκ1
  set κ₂ := layerKappa ω β ε₂ with hκ2
  set c := layerWeight σ ε₂ / layerWeight σ ε₁ * κ₁ + layerWeight σ ε₁ / layerWeight σ ε₂ * κ₂
    with hc
  have half : ∀ κ f : ℝ, Tendsto (fun d => sinOfSq κ (f * d / 2) / d) (𝓝[≠] 0) (𝓝 (f / 2)) := by
    intro κ f
    refine (tendsto_sinOfSq_mul_div κ (f / 2)).congr fun d => ?_
    rw [div_mul_eq_mul_div]
  have A := half κ₁ f₁
  have B := half κ₂ f₂
  have S1 := tendsto_sinOfSq_mul_div κ₁ f₁
  have S2 := tendsto_sinOfSq_mul_div κ₂ f₂
  have Bz : Tendsto (fun d => sinOfSq κ₂ (f₂ * d / 2)) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun d => sinOfSq κ₂ (f₂ * d / 2) :=
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_sinOfSq κ₂ t).continuousAt).comp
        ((continuous_const.mul continuous_id).div_const 2)
    have h0 := h.tendsto 0
    simp only [mul_zero, zero_div, sinOfSq_zero_right] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h := ((((A.pow 2).const_mul (4 * κ₁)).add ((B.pow 2).const_mul (4 * κ₂))).sub
    (((A.pow 2).mul (Bz.pow 2)).const_mul (8 * κ₁ * κ₂))).add ((S1.mul S2).const_mul c)
  have e : 4 * κ₁ * (f₁ / 2) ^ 2 + 4 * κ₂ * (f₂ / 2) ^ 2
      - 8 * κ₁ * κ₂ * ((f₁ / 2) ^ 2 * 0 ^ 2) + c * (f₁ * f₂)
      = κ₁ * f₁ ^ 2 + κ₂ * f₂ ^ 2 + c * (f₁ * f₂) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : d ≠ 0)
  rw [layerHalfTrace, ← hκ1, ← hκ2, ← hc, cosOfSq_eq_one_sub κ₁, cosOfSq_eq_one_sub κ₂]
  clear_value c κ₁ κ₂
  field_simp
  ring

/-- **Electric field along the layers**: `2(1 - Δ)/d² → ε_∥ω² - β²`. -/
theorem tendsto_layerHalfTrace_s (ω β ε₁ ε₂ : ℝ) (hf : f₁ + f₂ = 1) :
    Tendsto (fun d => 2 * (1 - layerHalfTrace .s ω β ε₁ ε₂ (f₁ * d) (f₂ * d)) / d ^ 2) (𝓝[≠] 0)
      (𝓝 (parallelPermittivity f₁ f₂ ε₁ ε₂ * ω ^ 2 - β ^ 2)) := by
  have e : parallelPermittivity f₁ f₂ ε₁ ε₂ * ω ^ 2 - β ^ 2
      = layerKappa ω β ε₁ * f₁ ^ 2 + layerKappa ω β ε₂ * f₂ ^ 2
        + (layerWeight .s ε₂ / layerWeight .s ε₁ * layerKappa ω β ε₁
          + layerWeight .s ε₁ / layerWeight .s ε₂ * layerKappa ω β ε₂) * (f₁ * f₂) := by
    obtain rfl : f₂ = 1 - f₁ := by linear_combination hf
    simp only [parallelPermittivity, layerKappa, layerWeight, div_one, one_mul]
    ring
  rw [e]
  exact tendsto_layerHalfTrace _ _ _ _ _ _ _

/-- **Magnetic field along the layers**: `2(1 - Δ)/d² → ε_∥(ω² - β²/ε_⊥)`. -/
theorem tendsto_layerHalfTrace_p (ω β : ℝ) (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) (hf : f₁ + f₂ = 1) :
    Tendsto (fun d => 2 * (1 - layerHalfTrace .p ω β ε₁ ε₂ (f₁ * d) (f₂ * d)) / d ^ 2) (𝓝[≠] 0)
      (𝓝 (parallelPermittivity f₁ f₂ ε₁ ε₂
        * (ω ^ 2 - β ^ 2 * inversePerpPermittivity f₁ f₂ ε₁ ε₂))) := by
  have e : parallelPermittivity f₁ f₂ ε₁ ε₂
        * (ω ^ 2 - β ^ 2 * inversePerpPermittivity f₁ f₂ ε₁ ε₂)
      = layerKappa ω β ε₁ * f₁ ^ 2 + layerKappa ω β ε₂ * f₂ ^ 2
        + (layerWeight .p ε₂ / layerWeight .p ε₁ * layerKappa ω β ε₁
          + layerWeight .p ε₁ / layerWeight .p ε₂ * layerKappa ω β ε₂) * (f₁ * f₂) := by
    obtain rfl : f₂ = 1 - f₁ := by linear_combination hf
    simp only [parallelPermittivity, inversePerpPermittivity, layerKappa, layerWeight]
    field_simp
    ring
  rw [e]
  exact tendsto_layerHalfTrace _ _ _ _ _ _ _

end PhysicsMath.Optics.Metamaterials
