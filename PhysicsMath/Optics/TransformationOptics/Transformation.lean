module

public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.PiolaTransforms
public import PhysicsMath.Optics.Interfaces.Postulates

/-!
# A deformation of space is a material

Maxwell's equations in matter keep their form under a change of coordinates `y = F x` if the
fields and the material constants are transformed as below. Read actively, this says that the
deformation `F` can be built as a material: if `(E, H)` solves the equations in `ε, μ`, then
`E' = (J⁻ᵀE)∘F⁻¹`, `H' = (J⁻ᵀH)∘F⁻¹` solves them in `ε' = (J ε Jᵀ/det J)∘F⁻¹`,
`μ' = (J μ Jᵀ/det J)∘F⁻¹`, with `J = DF`. The same holds for the static conduction equation
`∇·(σ∇u) = 0`.

Fields of one frequency `ω` are written as their complex amplitudes, with the time dependence
`e^{-iωt}`: `∇×E = iωB`, `∇×H = -iωD`, `∇·D = ∇·B = 0`, `D = εE`, `B = μH`, in Heaviside–Lorentz
units with `c = 1`.

## Physical assumptions
The macroscopic Maxwell equations without free charges and currents, as in `Optics/Interfaces/`
(`materialAt_iff_maxwellAt`). The **material** is an input that describes the system: real
matrices `ε(x)`, `μ(x)`, or a matrix of conductivities `σ(x)`.

Not covered: dispersion and losses, magnetoelectric materials, changes of coordinates that mix
space and time, sources.

## Main definitions
- `MaterialAt`, `SolvesMaterial`: Maxwell's equations in a material
- `transformMaterial`, `Deformation`
- `ConductionAt`, `conductionEnergy`

## Main results
- `MaterialAt.transform`, `Deformation.solvesMaterial_iff`: the equations keep their form
- `Deformation.invFun_pullCovector_apply`: `E'(F x) = J⁻ᵀ E(x)`
- `transformMaterial_one`: vacuum becomes `J Jᵀ/det J`; `transformMaterial_of_rigid`
- `ConductionAt.transform_two`, `ConductionAt.transform_three`
- `Deformation.conductionEnergy_image`: the energy is unchanged

## References
- U. Leonhardt, *Optical conformal mapping*, Science **312**, 1777 (2006)
- J. B. Pendry, D. Schurig, D. R. Smith, *Controlling electromagnetic fields*, Science **312**,
  1780 (2006)
-/

@[expose] public section

open Complex Matrix Filter MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Mathematics.PseudoRiemannian PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Optics.TransformationOptics

variable {n : ℕ} {ω : ℝ} {ε μ ε₂ μ₂ : Space → Matrix (Fin 3) (Fin 3) ℝ}
  {E H E₂ H₂ : Space → Fin 3 → ℂ} {x y : Space}

/-- **Maxwell's equations in a material** for the amplitudes of fields of the frequency `ω`, at
the point `x`: `D = εE` and `B = μH`. -/
structure MaterialAt (ω : ℝ) (ε μ : Space → Matrix (Fin 3) (Fin 3) ℝ) (E H : Space → Fin 3 → ℂ)
    (x : Space) : Prop where
  differentiable_E : DifferentiableAt ℝ E x
  differentiable_H : DifferentiableAt ℝ H x
  differentiable_D : DifferentiableAt ℝ (fun y => matVec (ε y) (E y)) x
  differentiable_B : DifferentiableAt ℝ (fun y => matVec (μ y) (H y)) x
  /-- Faraday's law `∇ × E = iωB`. -/
  faraday : fieldCurl E x = (I * ω) • matVec (μ x) (H x)
  /-- The law of Ampère and Maxwell `∇ × H = -iωD`. -/
  ampere : fieldCurl H x = -((I * ω) • matVec (ε x) (E x))
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : fieldDiv (fun y => matVec (ε y) (E y)) x = 0
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : fieldDiv (fun y => matVec (μ y) (H y)) x = 0

/-- The equations hold at every point of `Ω`. -/
def SolvesMaterial (ω : ℝ) (ε μ : Space → Matrix (Fin 3) (Fin 3) ℝ) (Ω : Set Space)
    (E H : Space → Fin 3 → ℂ) : Prop :=
  ∀ x ∈ Ω, MaterialAt ω ε μ E H x

/-- The equations only see the fields and the material near the point. -/
theorem MaterialAt.congr (h : MaterialAt ω ε μ E H x) (hε : ε₂ =ᶠ[𝓝 x] ε) (hμ : μ₂ =ᶠ[𝓝 x] μ)
    (hE : E₂ =ᶠ[𝓝 x] E) (hH : H₂ =ᶠ[𝓝 x] H) : MaterialAt ω ε₂ μ₂ E₂ H₂ x := by
  have hD : (fun y => matVec (ε₂ y) (E₂ y)) =ᶠ[𝓝 x] fun y => matVec (ε y) (E y) := by
    filter_upwards [hε, hE] with z h1 h2
    rw [h1, h2]
  have hB : (fun y => matVec (μ₂ y) (H₂ y)) =ᶠ[𝓝 x] fun y => matVec (μ y) (H y) := by
    filter_upwards [hμ, hH] with z h1 h2
    rw [h1, h2]
  have curl : ∀ {F G : Space → Fin 3 → ℂ}, F =ᶠ[𝓝 x] G → fieldCurl F x = fieldCurl G x := by
    intro F G hFG
    have key : ∀ i j : Fin 3, partialDeriv j (fun y => F y i) x
        = partialDeriv j (fun y => G y i) x := fun i j => by
      have : (fun y => F y i) =ᶠ[𝓝 x] fun y => G y i := hFG.fun_comp (· i)
      rw [partialDeriv, partialDeriv, this.fderiv_eq]
    simp only [fieldCurl, key]
  have div : ∀ {F G : Space → Fin 3 → ℂ}, F =ᶠ[𝓝 x] G → fieldDiv F x = fieldDiv G x := by
    intro F G hFG
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun y => F y i) =ᶠ[𝓝 x] fun y => G y i := hFG.fun_comp (· i)
    rw [partialDeriv, partialDeriv, this.fderiv_eq]
  refine ⟨h.differentiable_E.congr_of_eventuallyEq hE, h.differentiable_H.congr_of_eventuallyEq hH,
    h.differentiable_D.congr_of_eventuallyEq hD, h.differentiable_B.congr_of_eventuallyEq hB,
    ?_, ?_, (div hD).trans h.gauss, (div hB).trans h.gauss_magnetism⟩
  · rw [curl hE, h.faraday, hμ.self_of_nhds, hH.self_of_nhds]
  · rw [curl hH, h.ampere, hε.self_of_nhds, hE.self_of_nhds]

/-! ### The equations in spacetime -/

/-- The field `E(r) e^{-iωt}` on spacetime with the amplitude `E`. -/
noncomputable def monochromatic (ω : ℝ) (E : Space → Fin 3 → ℂ) : VectorField ℂ :=
  fun z i => E (spatial z) i * exp (-(I * ω * z 0))

private theorem partialDeriv_monochromatic (ω : ℝ) {E : Space → Fin 3 → ℂ} {z : FourVector}
    (hE : DifferentiableAt ℝ E (spatial z)) (i : Fin 3) :
    (∀ j : Fin 3, partialDeriv j.succ (fun w => monochromatic ω E w i) z
        = partialDeriv j (fun y => E y i) (spatial z) * exp (-(I * ω * z 0))) ∧
      partialDeriv 0 (fun w => monochromatic ω E w i) z
        = -(I * ω) * monochromatic ω E z i := by
  have hEi := differentiableAt_pi.1 hE i
  have h1 : HasFDerivAt (fun w : FourVector => E (spatial w) i)
      ((fderiv ℝ (fun y => E y i) (spatial z)).comp spatial) z :=
    hEi.hasFDerivAt.comp z spatial.hasFDerivAt
  set L : FourVector →L[ℝ] ℂ :=
    (-(I * ω)) • (ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) with hL
  have h2 : HasFDerivAt (fun w : FourVector => exp (-(I * ω * w 0)))
      (exp (-(I * ω * z 0)) • L) z := by
    have e : (fun w : FourVector => -(I * ω * (w 0 : ℂ))) = L := by
      funext w
      simp [hL, neg_mul]
    have hd : HasFDerivAt (fun w : FourVector => -(I * ω * (w 0 : ℂ))) L z := by
      rw [e]
      exact L.hasFDerivAt
    exact hd.cexp
  have h : HasFDerivAt (fun w => monochromatic ω E w i) _ z := h1.mul h2
  have hs : ∀ j : Fin 3, spatial (Pi.single j.succ 1) = Pi.single j 1 := fun j => by
    funext k
    simp [Pi.single_apply, Fin.succ_inj]
  have h0 : spatial (Pi.single 0 1) = 0 := by
    funext k
    simp [Fin.succ_ne_zero]
  refine ⟨fun j => ?_, ?_⟩
  · rw [partialDeriv, h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, hs, hL,
      ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, map_zero,
      smul_eq_mul, mul_zero, zero_add, partialDeriv]
    rw [mul_comm]
  · rw [partialDeriv, h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, h0, hL,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, map_zero, smul_eq_mul, mul_zero, add_zero,
      ofRealCLM_apply, ofReal_one, mul_one, monochromatic]
    ring

private theorem matVec_smul_one (c : ℝ) (v : Fin 3 → ℂ) :
    matVec (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v = (c : ℂ) • v := by
  rw [matVec_smul, matVec_one]
  funext i
  simp

/-- **For a homogeneous isotropic medium these are Maxwell's equations** of `Optics/Interfaces/`
for the fields `E e^{-iωt}` and `B = μH e^{-iωt}`. -/
theorem materialAt_iff_maxwellAt (M : Medium) {z : FourVector}
    (hE : DifferentiableAt ℝ E (spatial z)) (hH : DifferentiableAt ℝ H (spatial z)) :
    MaterialAt ω (fun _ => M.ε • 1) (fun _ => M.μ • 1) E H (spatial z) ↔
      MaxwellAt M (monochromatic ω E) (monochromatic ω fun y => (M.μ : ℂ) • H y) z := by
  set B : Space → Fin 3 → ℂ := fun y => (M.μ : ℂ) • H y with hBd
  have hB : DifferentiableAt ℝ B (spatial z) := hH.const_smul (M.μ : ℂ)
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have he : exp (-(I * ω * z 0)) ≠ 0 := exp_ne_zero _
  have dE := partialDeriv_monochromatic ω hE
  have dB := partialDeriv_monochromatic ω hB
  have hD : (fun y => matVec (M.ε • 1) (E y)) = fun y => (M.ε : ℂ) • E y :=
    funext fun y => matVec_smul_one _ _
  have hB' : (fun y => matVec (M.μ • 1) (H y)) = B := funext fun y => matVec_smul_one _ _
  have dv : ∀ F : Space → Fin 3 → ℂ, DifferentiableAt ℝ F (spatial z) →
      spatialDiv (monochromatic ω F) z = fieldDiv F (spatial z) * exp (-(I * ω * z 0)) := by
    intro F hF
    rw [spatialDiv, fieldDiv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (partialDeriv_monochromatic ω hF i).1 i
  have cl : ∀ F : Space → Fin 3 → ℂ, DifferentiableAt ℝ F (spatial z) → ∀ i,
      spatialCurl (monochromatic ω F) z i = fieldCurl F (spatial z) i * exp (-(I * ω * z 0)) := by
    intro F hF i
    have d := fun i => (partialDeriv_monochromatic ω hF i).1
    have d1 : ∀ i, partialDeriv 1 (fun w => monochromatic ω F w i) z
        = partialDeriv 0 (fun y => F y i) (spatial z) * exp (-(I * ω * z 0)) := fun i => d i 0
    have d2 : ∀ i, partialDeriv 2 (fun w => monochromatic ω F w i) z
        = partialDeriv 1 (fun y => F y i) (spatial z) * exp (-(I * ω * z 0)) := fun i => d i 1
    have d3 : ∀ i, partialDeriv 3 (fun w => monochromatic ω F w i) z
        = partialDeriv 2 (fun y => F y i) (spatial z) * exp (-(I * ω * z 0)) := fun i => d i 2
    fin_cases i <;> simp [spatialCurl, fieldCurl, d1, d2, d3] <;> ring
  have dvD : fieldDiv (fun y => (M.ε : ℂ) • E y) (spatial z)
      = (M.ε : ℂ) * fieldDiv E (spatial z) := by
    rw [fieldDiv, fieldDiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [partialDeriv, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_const_mul (differentiableAt_pi.1 hE i), _root_.smul_apply, smul_eq_mul]
  have dvB : fieldDiv B (spatial z) = 0 ↔ spatialDiv (monochromatic ω B) z = 0 := by
    rw [dv B hB, mul_eq_zero, or_iff_left he]
  have gE : fieldDiv (fun y => (M.ε : ℂ) • E y) (spatial z) = 0
      ↔ M.ε • spatialDiv (monochromatic ω E) z = 0 := by
    rw [dvD, dv E hE, smul_eq_zero_iff_right M.ε_pos.ne', mul_eq_zero, mul_eq_zero,
      or_iff_left he, or_iff_right (ofReal_ne_zero.2 M.ε_pos.ne')]
  have far : fieldCurl E (spatial z) = (I * ω) • B (spatial z) ↔ ∀ i,
      spatialCurl (monochromatic ω E) z i
        = -partialDeriv 0 (fun w => monochromatic ω B w i) z := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [cl E hE, (dB i).2, ← mul_left_inj' he]
    refine Eq.congr_right ?_
    simp only [monochromatic, Pi.smul_apply, smul_eq_mul]
    ring
  have amp : fieldCurl H (spatial z) = -((I * ω) • ((M.ε : ℂ) • E (spatial z))) ↔ ∀ i,
      M.μ⁻¹ • spatialCurl (monochromatic ω B) z i
        = M.ε • partialDeriv 0 (fun w => monochromatic ω E w i) z := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    have hc : fieldCurl B (spatial z) i = (M.μ : ℂ) * fieldCurl H (spatial z) i := by
      have d : ∀ a j : Fin 3, partialDeriv j (fun y => B y a) (spatial z)
          = (M.μ : ℂ) * partialDeriv j (fun y => H y a) (spatial z) := fun a j => by
        simp only [hBd, partialDeriv, Pi.smul_apply, smul_eq_mul]
        rw [fderiv_const_mul (differentiableAt_pi.1 hH a), _root_.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [fieldCurl, d, mul_sub]
    have e1 : M.μ⁻¹ • spatialCurl (monochromatic ω B) z i
        = fieldCurl H (spatial z) i * exp (-(I * ω * z 0)) := by
      rw [cl B hB, hc, real_smul, ofReal_inv, mul_assoc, inv_mul_cancel_left₀ hμ]
    rw [e1, (dE i).2, ← mul_left_inj' he]
    refine Eq.congr_right ?_
    simp only [monochromatic, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, real_smul]
    ring
  constructor
  · intro h
    have hf := h.faraday
    have ha := h.ampere
    have hg := h.gauss
    have hm := h.gauss_magnetism
    simp only [matVec_smul_one] at hf ha hg hm
    exact ⟨gE.1 hg, amp.1 ha, dvB.1 hm, far.1 hf⟩
  · intro h
    refine ⟨hE, hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hD]
      exact hE.const_smul (M.ε : ℂ)
    · rw [hB']
      exact hB
    · rw [matVec_smul_one]
      exact far.2 h.faraday
    · rw [matVec_smul_one]
      exact amp.2 h.ampere
    · rw [hD]
      exact gE.2 h.gauss
    · rw [hB']
      exact dvB.2 h.gauss_magnetism

/-! ### The change of coordinates -/

/-- The material `(J ε Jᵀ/det J)∘F⁻¹` into which the deformation `F` with the inverse `G` takes the
material `ε`. -/
noncomputable def transformMaterial (F G : (Fin n → ℝ) → Fin n → ℝ)
    (ε : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobian F (G y)).det⁻¹ • (jacobian F (G y) * ε (G y) * (jacobian F (G y))ᵀ)

/-- `F` is a change of coordinates with the inverse `G` near the point `y`: near `y`, `F ∘ G` is
the identity, both are differentiable and `det DF ≠ 0`, and `G` is `C²` at `y`. -/
structure IsChangeAt (F G : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 G y
  eventually : ∀ᶠ z in 𝓝 y, F (G z) = z ∧ DifferentiableAt ℝ F (G z) ∧ DifferentiableAt ℝ G z ∧
    (jacobian F (G z)).det ≠ 0

variable {F G : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ}
  {κ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

/-- `adj DG = DF/det DF`, with `DF` taken at `G z`. -/
private theorem adjugate_jacobian_inverse (h : ∀ᶠ w in 𝓝 z, F (G w) = w)
    (hF : DifferentiableAt ℝ F (G z)) (hG : DifferentiableAt ℝ G z) :
    (jacobian G z).adjugate = (jacobian F (G z)).det⁻¹ • jacobian F (G z) := by
  have h1 := jacobian_mul_jacobian_of_inverse h hF hG
  have h2 : jacobian G z * jacobian F (G z) = 1 := mul_eq_one_comm.1 h1
  have hd : (jacobian G z).det = (jacobian F (G z)).det⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, ← det_mul, h1, det_one]
  rw [← hd]
  calc (jacobian G z).adjugate
      = (jacobian G z).adjugate * (jacobian G z * jacobian F (G z)) := by rw [h2, Matrix.mul_one]
    _ = (jacobian G z).det • jacobian F (G z) := by
      rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The transformed material acting on the transformed field gives the transformed flux density. -/
theorem matVec_transformMaterial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v : (Fin n → ℝ) → Fin n → V)
    (h : ∀ᶠ w in 𝓝 z, F (G w) = w) (hF : DifferentiableAt ℝ F (G z))
    (hG : DifferentiableAt ℝ G z) :
    matVec (transformMaterial F G κ z) (pullCovector G v z)
      = pullDensity G (fun w => matVec (κ w) (v w)) z := by
  have h1 := jacobian_mul_jacobian_of_inverse h hF hG
  rw [pullCovector, pullDensity, transformMaterial, ← matVec_mul, ← matVec_mul,
    adjugate_jacobian_inverse h hF hG, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← transpose_mul, mul_eq_one_comm.1 h1, transpose_one, Matrix.mul_one]

private theorem IsChangeAt.eventually_matVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : IsChangeAt F G z) (κ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin n → ℝ) → Fin n → V) :
    (fun w => matVec (transformMaterial F G κ w) (pullCovector G v w))
      =ᶠ[𝓝 z] pullDensity G fun w => matVec (κ w) (v w) := by
  filter_upwards [c.eventually.eventually_nhds] with w hw
  exact matVec_transformMaterial κ v (hw.mono fun _ h => h.1) hw.self_of_nhds.2.1
    hw.self_of_nhds.2.2.1

/-- **Maxwell's equations keep their form** under a change of coordinates. -/
theorem MaterialAt.transform {F G : Space → Space} (c : IsChangeAt F G y)
    (h : MaterialAt ω ε μ E H (G y)) :
    MaterialAt ω (transformMaterial F G ε) (transformMaterial F G μ) (pullCovector G E)
      (pullCovector G H) y := by
  have hG := c.contDiffAt.differentiableAt two_ne_zero
  have hD := c.eventually_matVec ε E
  have hB := c.eventually_matVec μ H
  have div : ∀ {D₁ D₂ : Space → Fin 3 → ℂ}, D₁ =ᶠ[𝓝 y] D₂ → fieldDiv D₁ y = fieldDiv D₂ y := by
    intro D₁ D₂ hD
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun w => D₁ w i) =ᶠ[𝓝 y] fun w => D₂ w i := hD.fun_comp (· i)
    rw [partialDeriv, partialDeriv, this.fderiv_eq]
  have smul : ∀ (a : ℂ) (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ),
      matVec M (a • v) = a • matVec M v := by
    intro a M v
    funext i
    simp only [matVec, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have neg : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ), matVec M (-v) = -matVec M v := by
    intro M v
    funext i
    simp [matVec]
  refine ⟨differentiableAt_pullCovector c.contDiffAt h.differentiable_E,
    differentiableAt_pullCovector c.contDiffAt h.differentiable_H,
    (differentiableAt_pullDensity_three c.contDiffAt h.differentiable_D).congr_of_eventuallyEq hD,
    (differentiableAt_pullDensity_three c.contDiffAt h.differentiable_B).congr_of_eventuallyEq hB,
    ?_, ?_, ?_, ?_⟩
  · rw [fieldCurl_pullCovector c.contDiffAt h.differentiable_E, h.faraday, smul]
    exact congrArg _ hB.self_of_nhds.symm
  · rw [fieldCurl_pullCovector c.contDiffAt h.differentiable_H, h.ampere, neg, smul]
    exact congrArg (fun v => -((I * ω) • v)) hD.self_of_nhds.symm
  · rw [div hD, fieldDiv_pullDensity_three c.contDiffAt h.differentiable_D, h.gauss, smul_zero]
  · rw [div hB, fieldDiv_pullDensity_three c.contDiffAt h.differentiable_B, h.gauss_magnetism,
      smul_zero]

/-- A deformation of the open set `Ω` onto the open set `Ω'`: a `C²` diffeomorphism. -/
structure Deformation (Ω Ω' : Set (Fin n → ℝ)) where
  /-- The map `F`. -/
  toFun : (Fin n → ℝ) → Fin n → ℝ
  /-- Its inverse `F⁻¹`. -/
  invFun : (Fin n → ℝ) → Fin n → ℝ
  isOpen_source : IsOpen Ω
  isOpen_target : IsOpen Ω'
  contDiffAt_toFun : ∀ x ∈ Ω, ContDiffAt ℝ 2 toFun x
  contDiffAt_invFun : ∀ y ∈ Ω', ContDiffAt ℝ 2 invFun y
  mapsTo : Set.MapsTo toFun Ω Ω'
  mapsTo_inv : Set.MapsTo invFun Ω' Ω
  left_inv : ∀ x ∈ Ω, invFun (toFun x) = x
  right_inv : ∀ y ∈ Ω', toFun (invFun y) = y

namespace Deformation

variable {Ω Ω' : Set (Fin n → ℝ)} (d : Deformation Ω Ω') {w : Fin n → ℝ}

/-- The inverse deformation. -/
def symm : Deformation Ω' Ω :=
  ⟨d.invFun, d.toFun, d.isOpen_target, d.isOpen_source, d.contDiffAt_invFun, d.contDiffAt_toFun,
    d.mapsTo_inv, d.mapsTo, d.right_inv, d.left_inv⟩

theorem jacobian_mul_jacobian (hw : w ∈ Ω') :
    jacobian d.toFun (d.invFun w) * jacobian d.invFun w = 1 :=
  jacobian_mul_jacobian_of_inverse
    (Filter.eventually_of_mem (d.isOpen_target.mem_nhds hw) d.right_inv)
    ((d.contDiffAt_toFun _ (d.mapsTo_inv hw)).differentiableAt two_ne_zero)
    ((d.contDiffAt_invFun w hw).differentiableAt two_ne_zero)

theorem det_jacobian_ne_zero (hw : w ∈ Ω') : (jacobian d.toFun (d.invFun w)).det ≠ 0 := by
  have h := congrArg Matrix.det (d.jacobian_mul_jacobian hw)
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem isChangeAt (hw : w ∈ Ω') : IsChangeAt d.toFun d.invFun w := by
  refine ⟨d.contDiffAt_invFun w hw,
    Filter.eventually_of_mem (d.isOpen_target.mem_nhds hw) fun z hz => ⟨d.right_inv z hz, ?_, ?_,
      d.det_jacobian_ne_zero hz⟩⟩
  · exact (d.contDiffAt_toFun _ (d.mapsTo_inv hz)).differentiableAt two_ne_zero
  · exact (d.contDiffAt_invFun z hz).differentiableAt two_ne_zero

/-- The transformed field is `J⁻ᵀE` at the image point. -/
theorem invFun_pullCovector_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : (Fin n → ℝ) → Fin n → V) (hw : w ∈ Ω) :
    pullCovector d.invFun v (d.toFun w) = matVec ((jacobian d.toFun w)⁻¹)ᵀ (v w) := by
  have h := d.jacobian_mul_jacobian (d.mapsTo hw)
  rw [d.left_inv w hw] at h
  rw [pullCovector, d.left_inv w hw, inv_eq_right_inv h]

/-- **The equations in `Ω` and the equations in `F(Ω)` are equivalent.** -/
theorem solvesMaterial_iff {Ω Ω' : Set Space} (d : Deformation Ω Ω') :
    SolvesMaterial ω ε μ Ω E H ↔
      SolvesMaterial ω (transformMaterial d.toFun d.invFun ε)
        (transformMaterial d.toFun d.invFun μ) Ω' (pullCovector d.invFun E)
        (pullCovector d.invFun H) := by
  constructor
  · intro h w hw
    exact (h _ (d.mapsTo_inv hw)).transform (d.isChangeAt hw)
  · intro h z hz
    have c : IsChangeAt d.invFun d.toFun z := d.symm.isChangeAt hz
    have hb := (h _ (d.mapsTo hz)).transform c
    have hnhds : ∀ᶠ w in 𝓝 z, w ∈ Ω := d.isOpen_source.mem_nhds hz
    have hM : ∀ κ : Space → Matrix (Fin 3) (Fin 3) ℝ,
        κ =ᶠ[𝓝 z] transformMaterial d.invFun d.toFun
          (transformMaterial d.toFun d.invFun κ) := by
      intro κ
      filter_upwards [hnhds] with w hw
      have h1 := d.jacobian_mul_jacobian (d.mapsTo hw)
      rw [d.left_inv w hw] at h1
      have h2 : jacobian d.invFun (d.toFun w) * jacobian d.toFun w = 1 := mul_eq_one_comm.1 h1
      have hd : (jacobian d.invFun (d.toFun w)).det * (jacobian d.toFun w).det = 1 := by
        rw [← det_mul, h2, det_one]
      have e : jacobian d.invFun (d.toFun w)
            * (jacobian d.toFun w * κ w * (jacobian d.toFun w)ᵀ)
            * (jacobian d.invFun (d.toFun w))ᵀ = κ w := by
        rw [Matrix.mul_assoc (jacobian d.toFun w), ← Matrix.mul_assoc (jacobian d.invFun _), h2,
          Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, h2, transpose_one, Matrix.mul_one]
      rw [transformMaterial, transformMaterial, d.left_inv w hw, Matrix.mul_smul, Matrix.smul_mul,
        e, smul_smul, ← mul_inv, hd, inv_one, one_smul]
    have hv : ∀ v : Space → Fin 3 → ℂ,
        v =ᶠ[𝓝 z] pullCovector d.toFun (pullCovector d.invFun v) := by
      intro v
      filter_upwards [hnhds] with w hw
      refine (pullCovector_pullCovector v ?_ ?_ ?_).symm
      · exact Filter.eventually_of_mem (d.isOpen_source.mem_nhds hw) d.left_inv
      · exact (d.contDiffAt_invFun _ (d.mapsTo hw)).differentiableAt two_ne_zero
      · exact (d.contDiffAt_toFun w hw).differentiableAt two_ne_zero
    exact hb.congr (hM ε) (hM μ) (hv E) (hv H)

end Deformation

/-- Vacuum becomes the material `J Jᵀ/det J`, for `ε` and for `μ` alike. -/
theorem transformMaterial_one (F G : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    transformMaterial F G (fun _ => 1) y
      = (jacobian F (G y)).det⁻¹ • (jacobian F (G y) * (jacobian F (G y))ᵀ) := by
  rw [transformMaterial, Matrix.mul_one]

/-- **Rigid motions give nothing new**: a rotation only turns the material, and vacuum stays
vacuum. -/
theorem transformMaterial_of_rigid {F G : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (ho : jacobian F (G y) * (jacobian F (G y))ᵀ = 1) (hd : (jacobian F (G y)).det = 1) :
    transformMaterial F G κ y = jacobian F (G y) * κ (G y) * (jacobian F (G y))ᵀ ∧
      transformMaterial F G (fun _ => 1) y = 1 := by
  refine ⟨?_, ?_⟩
  · rw [transformMaterial, hd, inv_one, one_smul]
  · rw [transformMaterial_one, hd, ho, inv_one, one_smul]

/-! ### Static fields -/

/-- The current density `σ∇u` for the potential `u`, up to the sign. -/
noncomputable def conductionFlux (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  matVec (σ x) fun i => partialDeriv i u x

/-- **The conduction equation** `∇·(σ∇u) = 0` at the point `x`. -/
structure ConductionAt (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Prop where
  differentiable_u : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ u z
  differentiable_flux : DifferentiableAt ℝ (conductionFlux σ u) x
  div_flux : fieldDiv (conductionFlux σ u) x = 0

variable {σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u : (Fin n → ℝ) → ℝ}

/-- The flux of the transformed potential is the transformed flux. -/
theorem eventually_conductionFlux (c : IsChangeAt F G z)
    (hu : ∀ᶠ w in 𝓝 (G z), DifferentiableAt ℝ u w) :
    conductionFlux (transformMaterial F G σ) (fun w => u (G w))
      =ᶠ[𝓝 z] pullDensity G (conductionFlux σ u) := by
  have hG : Tendsto G (𝓝 z) (𝓝 (G z)) := c.contDiffAt.continuousAt
  filter_upwards [c.eventually.eventually_nhds, hG.eventually hu] with w hw huw
  have hGw := hw.self_of_nhds.2.2.1
  have hg : (fun i => partialDeriv i (fun v => u (G v)) w)
      = pullCovector G (fun v i => partialDeriv i u v) w := by
    funext i
    exact partialDeriv_comp_map huw hGw i
  rw [conductionFlux, hg]
  exact matVec_transformMaterial σ (fun v i => partialDeriv i u v) (hw.mono fun _ h => h.1)
    hw.self_of_nhds.2.1 hGw

private theorem ConductionAt.transform (c : IsChangeAt F G z) (h : ConductionAt σ u (G z))
    (hdiff : DifferentiableAt ℝ (pullDensity G (conductionFlux σ u)) z)
    (hdiv : fieldDiv (pullDensity G (conductionFlux σ u)) z
      = (jacobian G z).det • fieldDiv (conductionFlux σ u) (G z)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) z := by
  have he := eventually_conductionFlux (σ := σ) c h.differentiable_u
  have hG : Tendsto G (𝓝 z) (𝓝 (G z)) := c.contDiffAt.continuousAt
  refine ⟨?_, hdiff.congr_of_eventuallyEq he, ?_⟩
  · filter_upwards [c.eventually, hG.eventually h.differentiable_u] with w hw huw
    exact huw.comp w hw.2.2.1
  · have : fieldDiv (conductionFlux (transformMaterial F G σ) fun w => u (G w)) z
        = fieldDiv (pullDensity G (conductionFlux σ u)) z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := he.fun_comp (· i)
      simp only [Function.comp_def] at hi
      rw [partialDeriv, partialDeriv, hi.fderiv_eq]
    rw [this, hdiv, h.div_flux, smul_zero]

/-- **The conduction equation keeps its form** under a change of coordinates of the plane. -/
theorem ConductionAt.transform_two {F G : (Fin 2 → ℝ) → Fin 2 → ℝ} {y : Fin 2 → ℝ}
    {σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {u : (Fin 2 → ℝ) → ℝ} (c : IsChangeAt F G y)
    (h : ConductionAt σ u (G y)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) y :=
  ConductionAt.transform c h
    (differentiableAt_pullDensity_two c.contDiffAt h.differentiable_flux)
    (fieldDiv_pullDensity_two c.contDiffAt h.differentiable_flux)

/-- **The conduction equation keeps its form** under a change of coordinates of space. -/
theorem ConductionAt.transform_three {F G : Space → Space} {σ : Space → Matrix (Fin 3) (Fin 3) ℝ}
    {u : Space → ℝ} (c : IsChangeAt F G y) (h : ConductionAt σ u (G y)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) y :=
  ConductionAt.transform c h
    (differentiableAt_pullDensity_three c.contDiffAt h.differentiable_flux)
    (fieldDiv_pullDensity_three c.contDiffAt h.differentiable_flux)

/-- The energy `∫ ⟨σ∇u, ∇u⟩` in `Ω`, the power of the currents. -/
noncomputable def conductionEnergy (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  ∫ x in Ω, conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x

/-- **The energy is unchanged** by a deformation that preserves the orientation, and the integral
for one side converges exactly if that for the other does. -/
theorem Deformation.conductionEnergy_image {Ω Ω' : Set (Fin n → ℝ)} (d : Deformation Ω Ω')
    (hpos : ∀ x ∈ Ω, 0 < (jacobian d.toFun x).det) (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    conductionEnergy (transformMaterial d.toFun d.invFun σ) (fun w => u (d.invFun w)) Ω'
        = conductionEnergy σ u Ω ∧
      (IntegrableOn (fun y => conductionFlux (transformMaterial d.toFun d.invFun σ)
            (fun w => u (d.invFun w)) y ⬝ᵥ fun i => partialDeriv i (fun w => u (d.invFun w)) y) Ω'
        ↔ IntegrableOn (fun x => conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x) Ω) := by
  have himage : d.toFun '' Ω = Ω' :=
    Set.Subset.antisymm (Set.image_subset_iff.2 d.mapsTo) fun w hw =>
      ⟨d.invFun w, d.mapsTo_inv hw, d.right_inv w hw⟩
  have hf : ∀ x ∈ Ω, HasFDerivWithinAt d.toFun (fderiv ℝ d.toFun x) Ω x := fun x hx =>
    ((d.contDiffAt_toFun x hx).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn d.toFun Ω := Set.LeftInvOn.injOn d.left_inv
  have hmeas := d.isOpen_source.measurableSet
  set g : (Fin n → ℝ) → ℝ := fun y =>
    conductionFlux (transformMaterial d.toFun d.invFun σ) (fun w => u (d.invFun w)) y
      ⬝ᵥ fun i => partialDeriv i (fun w => u (d.invFun w)) y with hg
  have key : Set.EqOn (fun x => |(fderiv ℝ d.toFun x).det| • g (d.toFun x))
      (fun x => conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x) Ω := by
    intro x hx
    have hy := d.mapsTo hx
    have c := d.isChangeAt hy
    have hxy := d.left_inv x hx
    have hFd := (d.contDiffAt_toFun x hx).differentiableAt two_ne_zero
    have hGd := (d.contDiffAt_invFun _ hy).differentiableAt two_ne_zero
    have hleft : ∀ᶠ w in 𝓝 (d.toFun x), d.toFun (d.invFun w) = w :=
      c.eventually.mono fun _ h => h.1
    have hF' : DifferentiableAt ℝ d.toFun (d.invFun (d.toFun x)) := by rwa [hxy]
    have h1 := jacobian_mul_jacobian_of_inverse hleft hF' hGd
    have hgrad : (fun i => partialDeriv i (fun w => u (d.invFun w)) (d.toFun x))
        = pullCovector d.invFun (fun v i => partialDeriv i u v) (d.toFun x) := by
      funext i
      exact partialDeriv_comp_map (by rw [hxy]; exact hu x hx) hGd i
    have hm := matVec_transformMaterial (F := d.toFun) (G := d.invFun) σ
      (fun v i => partialDeriv i u v) hleft hF' hGd
    have hpd : pullDensity d.invFun
          (fun w => matVec (σ w) fun i => partialDeriv i u w) (d.toFun x)
        = (jacobian d.toFun x).det⁻¹ • matVec (jacobian d.toFun x) (conductionFlux σ u x) := by
      rw [pullDensity, adjugate_jacobian_inverse hleft hF' hGd, matVec_smul, hxy, conductionFlux]
    have hflux : conductionFlux (transformMaterial d.toFun d.invFun σ)
          (fun w => u (d.invFun w)) (d.toFun x)
        = (jacobian d.toFun x).det⁻¹ • matVec (jacobian d.toFun x) (conductionFlux σ u x) := by
      rw [conductionFlux, hgrad, hm, hpd]
    have hmv : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), matVec M v = M *ᵥ v :=
      fun _ _ => rfl
    have hdet := hpos x hx
    rw [hxy] at h1
    simp only [hg, hflux, hgrad, pullCovector, hxy, hmv]
    rw [det_jacobian hFd, abs_of_pos hdet, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hdet.ne', dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      mul_eq_one_comm.1 h1, one_mulVec]
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hf hinj g
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas hf hinj g
  rw [himage] at hint hiff
  exact ⟨hint.trans (setIntegral_congr_fun hmeas key),
    hiff.trans (integrableOn_congr_fun key hmeas)⟩

end PhysicsMath.Optics.TransformationOptics
