module

public import PhysicsMath.Electromagnetism.Maxwell.Gauge
public import PhysicsMath.ParticlePhysics.DiracEquation.Algebra

/-!
# The Dirac equation in an electromagnetic field

`i γ^μ (∂_μ + i q A_μ) ψ = m ψ` for a field `ψ` with values in `ℂ^m` on Minkowski space, and what
follows from it alone: gauge covariance, the squared equation with the coupling
`(q/2) σ^μν F_μν` of the spin to the field, and for a free field the Klein–Gordon equation. This is
the equation for a classical (c-number) field, or the wave function of one particle.

## Physical assumptions
The equation `SolvesDirac` itself. It follows from stationary action
(`StationaryAction.lean`).

## Conventions
`ħ = c = 1`, signature `(+, -, -, -)`, Heaviside–Lorentz units as in `Electromagnetism/Maxwell`.
The potential has covariant components `A_μ = (φ, -A)`, `q` is the charge of the particle, and
the covariant derivative is `D_μ = ∂_μ + i q A_μ`. With this sign, `i ∂_μ` is replaced by
`i ∂_μ - q A_μ` (minimal coupling) and the coupling to the potential in the action is
`-J^μ A_μ` with `J^μ = q ψ̄ γ^μ ψ`, as in `Maxwell/Basic.lean`.

## Main definitions
- `covD q A ψ x μ`: `D_μ ψ`
- `diracResidual γ M q A ψ`: `i γ^μ D_μ ψ - M ψ`
- `SolvesDirac γ M q A ψ`: the Dirac equation for the mass `M`
- `sigmaGamma γ μ ν`: `σ^μν = (i/2) [γ^μ, γ^ν]`

## Main results
- `covD_gauge`, `SolvesDirac.gauge`: `ψ → e^{-i q χ} ψ`, `A → A + ∂χ`
- `covD_commutator`: `[D_μ, D_ν] ψ = i q F_μν ψ`
- `SolvesDirac.squared`: `(D^μ D_μ + (q/2) σ^μν F_μν + M²) ψ = 0`
- `SolvesDirac.klein_gordon`: for `A = 0`, every component satisfies `(□ + M²) ψ = 0`

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. A 117, 610 (1928)
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1, 4
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

variable {m : Type*} [Fintype m]

/-- A spinor field: a vector in `ℂ^m` at every event. -/
abbrev SpinorField (m : Type*) := FourVector → (m → ℂ)

/-- The covariant derivative `D_μ ψ = ∂_μ ψ + i q A_μ ψ` for the charge `q`. -/
noncomputable def covD (q : ℝ) (A : Potential) (ψ : SpinorField m) (x : FourVector)
    (μ : Fin 4) : m → ℂ :=
  partialDeriv μ ψ x + (I * (q * A x μ : ℝ)) • ψ x

/-- `i γ^μ D_μ ψ - M ψ`, the difference of the two sides of the Dirac equation. -/
noncomputable def diracResidual (γ : Fin 4 → Matrix m m ℂ) (M q : ℝ) (A : Potential)
    (ψ : SpinorField m) (x : FourVector) : m → ℂ :=
  I • ∑ μ, γ μ *ᵥ covD q A ψ x μ - (M : ℂ) • ψ x

/-- **The Dirac equation** `i γ^μ (∂_μ + i q A_μ) ψ = M ψ` for a differentiable field. -/
structure SolvesDirac (γ : Fin 4 → Matrix m m ℂ) (M q : ℝ) (A : Potential)
    (ψ : SpinorField m) : Prop where
  differentiable : Differentiable ℝ ψ
  equation : ∀ x, diracResidual γ M q A ψ x = 0

/-- `σ^μν = (i/2) [γ^μ, γ^ν]`. -/
noncomputable def sigmaGamma (γ : Fin 4 → Matrix m m ℂ) (μ ν : Fin 4) : Matrix m m ℂ :=
  (I / 2) • (γ μ * γ ν - γ ν * γ μ)

variable {γ : Fin 4 → Matrix m m ℂ} {M q : ℝ} {A : Potential} {ψ : SpinorField m}
  {x : FourVector}

@[simp]
theorem covD_zero (q : ℝ) (ψ : SpinorField m) (x : FourVector) (μ : Fin 4) :
    covD q 0 ψ x μ = partialDeriv μ ψ x := by
  simp [covD]

/-- The equation solved for the derivative term: `γ^μ D_μ ψ = -i M ψ`. -/
theorem SolvesDirac.sum_gamma_covD (h : SolvesDirac γ M q A ψ) (x : FourVector) :
    ∑ μ, γ μ *ᵥ covD q A ψ x μ = (-(I * M)) • ψ x := by
  have h1 := h.equation x
  rw [diracResidual, sub_eq_zero] at h1
  have h2 := congrArg (fun v => (-I) • v) h1
  simp only [smul_smul] at h2
  rw [neg_mul, I_mul_I, neg_neg, one_smul] at h2
  rw [h2, neg_mul]

/-- The equation solved for the ordinary derivatives. -/
theorem SolvesDirac.sum_gamma_partialDeriv (h : SolvesDirac γ M q A ψ) (x : FourVector) :
    ∑ μ, γ μ *ᵥ partialDeriv μ ψ x
      = (-(I * M)) • ψ x - ∑ μ, (I * (q * A x μ : ℝ)) • (γ μ *ᵥ ψ x) := by
  rw [eq_sub_iff_add_eq, ← h.sum_gamma_covD x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [covD, mulVec_add, mulVec_smul]

/-! ### Gauge covariance -/

/-- The phase `e^{-i q χ}` of a gauge transformation. -/
noncomputable def gaugePhase (q : ℝ) (χ : FourVector → ℝ) (x : FourVector) : ℂ :=
  Complex.exp (-(I * (q * χ x : ℝ)))

theorem hasFDerivAt_gaugePhase {χ : FourVector → ℝ} (hχ : DifferentiableAt ℝ χ x) (q : ℝ) :
    HasFDerivAt (gaugePhase q χ)
      (gaugePhase q χ x • (-(I * q)) • Complex.ofRealCLM.comp (fderiv ℝ χ x)) x := by
  have h1 : HasFDerivAt (fun y => ((χ y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt
  have h2 := (h1.const_mul (-(I * q))).cexp
  have he : gaugePhase q χ = fun y => Complex.exp (-(I * q) * (χ y : ℂ)) := by
    funext y
    rw [gaugePhase, ofReal_mul, neg_mul, mul_assoc]
  rw [he]
  exact h2

/-- **Gauge covariance**: the covariant derivative with `A + ∂χ` of `e^{-i q χ} ψ` is
`e^{-i q χ}` times the covariant derivative with `A` of `ψ`. -/
theorem covD_gauge {χ : FourVector → ℝ} (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) (A : Potential) (μ : Fin 4) :
    covD q (A + gradient χ) (fun y => gaugePhase q χ y • ψ y) x μ
      = gaugePhase q χ x • covD q A ψ x μ := by
  have h := (hasFDerivAt_gaugePhase hχ q).smul hψ.hasFDerivAt
  have hd : partialDeriv μ (fun y => gaugePhase q χ y • ψ y) x
      = gaugePhase q χ x • partialDeriv μ ψ x
        + (gaugePhase q χ x * (-(I * q) * ((partialDeriv μ χ x : ℝ) : ℂ))) • ψ x := by
    rw [partialDeriv, show (fun y => gaugePhase q χ y • ψ y) = gaugePhase q χ • ψ from rfl,
      h.fderiv]
    simp [partialDeriv, smul_smul, mul_assoc]
  have ha : (A + gradient χ) x μ = A x μ + partialDeriv μ χ x := by
    rw [Pi.add_apply, Pi.add_apply, gradient]
  rw [covD, covD, hd, ha]
  push_cast
  module

/-- A gauge transform of a solution solves the equation in the transformed potential. -/
theorem SolvesDirac.gauge {χ : FourVector → ℝ} (h : SolvesDirac γ M q A ψ)
    (hχ : Differentiable ℝ χ) :
    SolvesDirac γ M q (A + gradient χ) (fun y => gaugePhase q χ y • ψ y) := by
  refine ⟨fun x => ((hasFDerivAt_gaugePhase (hχ x) q).smul
    (h.differentiable x).hasFDerivAt).differentiableAt, fun x => ?_⟩
  have he : diracResidual γ M q (A + gradient χ) (fun y => gaugePhase q χ y • ψ y) x
      = gaugePhase q χ x • diracResidual γ M q A ψ x := by
    simp only [diracResidual, covD_gauge (h.differentiable x) (hχ x), mulVec_smul,
      ← Finset.smul_sum]
    module
  rw [he, h.equation, smul_zero]

/-! ### The squared equation -/

private theorem differentiable_potential (hA : Differentiable ℝ A) (ν : Fin 4) :
    Differentiable ℝ fun y => A y ν :=
  differentiable_pi.1 hA ν

private theorem hasFDerivAt_coupling (hA : Differentiable ℝ A) (q : ℝ) (ν : Fin 4)
    (x : FourVector) :
    HasFDerivAt (fun y => I * (q * A y ν : ℝ))
      ((I * q) • Complex.ofRealCLM.comp (fderiv ℝ (fun y => A y ν) x)) x := by
  have h1 : HasFDerivAt (fun y => ((A y ν : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y => A y ν) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (differentiable_potential hA ν x).hasFDerivAt
  have he : (fun y => I * (q * A y ν : ℝ)) = fun y => (I * q) * (A y ν : ℂ) := by
    funext y
    rw [ofReal_mul, mul_assoc]
  rw [he]
  exact h1.const_mul (I * q)

private theorem differentiable_covD (hψ : ContDiff ℝ 2 ψ) (hA : Differentiable ℝ A)
    (ν : Fin 4) : Differentiable ℝ fun y => covD q A ψ y ν := by
  intro x
  have h1 : DifferentiableAt ℝ (partialDeriv ν ψ) x :=
    (contDiff_partialDeriv (n := 1) hψ).differentiable one_ne_zero x
  exact h1.add ((hasFDerivAt_coupling hA q ν x).differentiableAt.smul
    (hψ.differentiable two_ne_zero x))

private theorem covD_covD (hψ : ContDiff ℝ 2 ψ) (hA : Differentiable ℝ A) (μ ν : Fin 4) :
    covD q A (fun y => covD q A ψ y ν) x μ
      = partialDeriv μ (partialDeriv ν ψ) x
        + (I * (q * partialDeriv μ (fun y => A y ν) x : ℝ)) • ψ x
        + (I * (q * A x ν : ℝ)) • partialDeriv μ ψ x
        + (I * (q * A x μ : ℝ)) • partialDeriv ν ψ x
        + ((I * (q * A x μ : ℝ)) * (I * (q * A x ν : ℝ))) • ψ x := by
  have h1 : DifferentiableAt ℝ (partialDeriv ν ψ) x :=
    (contDiff_partialDeriv (n := 1) hψ).differentiable one_ne_zero x
  have hψx := hψ.differentiable two_ne_zero x
  have hc := hasFDerivAt_coupling hA q ν x
  have hd : partialDeriv μ (fun y => (I * (q * A y ν : ℝ)) • ψ y) x
      = (I * (q * A x ν : ℝ)) • partialDeriv μ ψ x
        + (I * (q * partialDeriv μ (fun y => A y ν) x : ℝ)) • ψ x := by
    have h := hc.smul hψx.hasFDerivAt
    rw [partialDeriv, show (fun y => (I * (q * A y ν : ℝ)) • ψ y)
      = (fun y => I * (q * A y ν : ℝ)) • ψ from rfl, h.fderiv]
    simp [partialDeriv, mul_assoc]
  have hsum : partialDeriv μ (fun y => covD q A ψ y ν) x
      = partialDeriv μ (partialDeriv ν ψ) x
        + partialDeriv μ (fun y => (I * (q * A y ν : ℝ)) • ψ y) x :=
    partialDeriv_add h1 (hc.differentiableAt.smul hψx)
  rw [covD, hsum, hd, covD]
  module

/-- **The commutator of covariant derivatives** is the field strength:
`D_μ D_ν ψ - D_ν D_μ ψ = i q F_μν ψ`. -/
theorem covD_commutator (hψ : ContDiff ℝ 2 ψ) (hA : Differentiable ℝ A) (μ ν : Fin 4) :
    covD q A (fun y => covD q A ψ y ν) x μ - covD q A (fun y => covD q A ψ y μ) x ν
      = (I * (q * fieldStrength A x μ ν : ℝ)) • ψ x := by
  rw [covD_covD hψ hA, covD_covD hψ hA, partialDeriv_comm hψ ν μ, fieldStrength]
  push_cast
  module

/-- `γ^μ γ^ν v_μν = η^μμ v_μμ + ½ γ^μ γ^ν (v_μν - v_νμ)`. -/
theorem IsClifford.sum_gamma_gamma [DecidableEq m] (h : IsClifford γ)
    (v : Fin 4 → Fin 4 → (m → ℂ)) :
    ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ v μ ν
      = ∑ μ, (metricSign μ : ℂ) • v μ μ
        + (2 : ℂ)⁻¹ • ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ (v μ ν - v ν μ) := by
  set S := ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ v μ ν with hS
  set T := ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ v ν μ with hT
  have hsum : S + T = (2 : ℂ) • ∑ μ, (metricSign μ : ℂ) • v μ μ := by
    have hT' : T = ∑ μ, ∑ ν, (γ ν * γ μ) *ᵥ v μ ν := by rw [hT, Finset.sum_comm]
    rw [hS, hT', ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← add_mulVec, h.anticomm]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by
      rw [ite_eq_right (Ne.symm hν), mul_zero, ofReal_zero, zero_smul, zero_mulVec]) (by simp),
      ite_eq_left rfl, smul_mulVec, one_mulVec, ofReal_mul, ofReal_ofNat, mul_smul]
  have hdiff : ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ (v μ ν - v ν μ) = S - T := by
    simp only [mulVec_sub, Finset.sum_sub_distrib, hS, hT]
  rw [hdiff, eq_sub_of_add_eq' hsum]
  module

/-- For an antisymmetric `F_μν`, `F_μν σ^μν = i F_μν γ^μ γ^ν`. -/
theorem sum_smul_sigmaGamma (F : Fin 4 → Fin 4 → ℂ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    ∑ μ, ∑ ν, F μ ν • sigmaGamma γ μ ν = I • ∑ μ, ∑ ν, F μ ν • (γ μ * γ ν) := by
  set S := ∑ μ, ∑ ν, F μ ν • (γ μ * γ ν) with hS
  have hswap : ∑ μ, ∑ ν, F μ ν • (γ ν * γ μ) = -S := by
    rw [hS, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by rw [hF, neg_smul]
  have h : ∑ μ, ∑ ν, F μ ν • sigmaGamma γ μ ν
      = (I / 2) • (S - ∑ μ, ∑ ν, F μ ν • (γ ν * γ μ)) := by
    simp only [sigmaGamma, smul_comm (F _ _) (I / 2), ← Finset.smul_sum, smul_sub,
      Finset.sum_sub_distrib, hS]
  rw [h, hswap]
  module

/-- **The squared Dirac equation**:
`D^μ D_μ ψ + (q/2) σ^μν F_μν ψ + M² ψ = 0`. The second term couples the spin to the field. -/
theorem SolvesDirac.squared [DecidableEq m] (h : SolvesDirac γ M q A ψ) (hγ : IsClifford γ)
    (hψ : ContDiff ℝ 2 ψ) (hA : Differentiable ℝ A) (x : FourVector) :
    ∑ μ, (metricSign μ : ℂ) • covD q A (fun y => covD q A ψ y μ) x μ
      + ((q / 2 : ℝ) : ℂ) • ∑ μ, ∑ ν, (fieldStrength A x μ ν : ℂ) • (sigmaGamma γ μ ν *ᵥ ψ x)
      + ((M ^ 2 : ℝ) : ℂ) • ψ x = 0 := by
  have hd : ∀ ν, DifferentiableAt ℝ (fun y => covD q A ψ y ν) x := fun ν =>
    differentiable_covD hψ hA ν x
  have hD : ∀ μ, ∑ ν, γ ν *ᵥ covD q A (fun y => covD q A ψ y ν) x μ
      = (-(I * M)) • covD q A ψ x μ := by
    intro μ
    have h1 : partialDeriv μ (fun y => ∑ ν, γ ν *ᵥ covD q A ψ y ν) x
        = (-(I * M)) • partialDeriv μ ψ x := by
      have h2 : (fun y => ∑ ν, γ ν *ᵥ covD q A ψ y ν) = fun y => (-(I * M)) • ψ y :=
        funext h.sum_gamma_covD
      rw [h2, partialDeriv,
        show (fun y => (-(I * M)) • ψ y) = (-(I * M)) • ψ from rfl,
        fderiv_const_smul (h.differentiable x), partialDeriv, _root_.smul_apply]
    rw [partialDeriv_sum (fun ν _ => differentiableAt_mulVec_const (γ ν) (hd ν))] at h1
    simp only [partialDeriv_mulVec_const _ (hd _)] at h1
    have h3 := congrArg (fun v => (I * (q * A x μ : ℝ)) • v) (h.sum_gamma_covD x)
    simp only [covD, mulVec_add, mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      at h1 h3 ⊢
    rw [h1, h3]
    module
  have hsq : ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ covD q A (fun y => covD q A ψ y ν) x μ
      = -(((M ^ 2 : ℝ) : ℂ) • ψ x) := by
    simp only [← mulVec_mulVec, ← mulVec_sum, hD, mulVec_smul]
    simp only [← Finset.smul_sum]
    rw [h.sum_gamma_covD, smul_smul, neg_mul_neg, mul_mul_mul_comm, I_mul_I, ← neg_smul]
    congr 1
    push_cast
    ring
  have hcomm : ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ (covD q A (fun y => covD q A ψ y ν) x μ
        - covD q A (fun y => covD q A ψ y μ) x ν)
      = (q : ℂ) • ∑ μ, ∑ ν, (fieldStrength A x μ ν : ℂ) • (sigmaGamma γ μ ν *ᵥ ψ x) := by
    have hs := congrArg (fun X : Matrix m m ℂ => X *ᵥ ψ x)
      (sum_smul_sigmaGamma (γ := γ) (fun μ ν => (fieldStrength A x μ ν : ℂ)) fun μ ν => by
        rw [fieldStrength_antisymm, ofReal_neg])
    simp only [sum_mulVec, smul_mulVec] at hs
    rw [hs]
    simp only [covD_commutator hψ hA, mulVec_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    push_cast
    ring
  rw [hγ.sum_gamma_gamma, hcomm, smul_smul] at hsq
  have hq : ((q / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ * q := by
    push_cast
    ring
  rw [hq, hsq, neg_add_cancel]

/-- **The Klein–Gordon equation**: a twice differentiable solution of the free Dirac equation
satisfies `(□ + M²) ψ = 0`. -/
theorem SolvesDirac.klein_gordon [DecidableEq m] (h : SolvesDirac γ M q 0 ψ)
    (hγ : IsClifford γ) (hψ : ContDiff ℝ 2 ψ) (x : FourVector) :
    ∑ μ, (metricSign μ : ℂ) • partialDeriv μ (partialDeriv μ ψ) x
      + ((M ^ 2 : ℝ) : ℂ) • ψ x = 0 := by
  have h1 := h.squared hγ hψ (differentiable_const 0) x
  have h0 : ∀ μ ν, fieldStrength 0 x μ ν = 0 := fun μ ν => by
    simp [fieldStrength]
  simp only [covD_zero, h0, ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero,
    add_zero] at h1
  exact h1

/-- Every component of a solution of the free Dirac equation is a solution of the Klein–Gordon
equation. -/
theorem SolvesDirac.klein_gordon_apply [DecidableEq m] (h : SolvesDirac γ M q 0 ψ)
    (hγ : IsClifford γ) (hψ : ContDiff ℝ 2 ψ) (x : FourVector) (a : m) :
    ∑ μ, (metricSign μ : ℂ) * partialDeriv μ (partialDeriv μ fun y => ψ y a) x
      + ((M ^ 2 : ℝ) : ℂ) * ψ x a = 0 := by
  have happ : ∀ (f : SpinorField m), Differentiable ℝ f → ∀ μ,
      partialDeriv μ (fun y => f y a) = fun y => partialDeriv μ f y a := by
    intro f hf μ
    funext y
    have h1 := (hasFDerivAt_pi'.1 (hf y).hasFDerivAt) a
    rw [partialDeriv, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      partialDeriv]
  have h2 : ∀ μ, partialDeriv μ (partialDeriv μ fun y => ψ y a) x
      = partialDeriv μ (partialDeriv μ ψ) x a := by
    intro μ
    rw [happ ψ h.differentiable, happ (partialDeriv μ ψ)
      ((contDiff_partialDeriv (n := 1) hψ).differentiable one_ne_zero)]
  have h3 := congrFun (h.klein_gordon hγ hψ x) a
  simpa only [h2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    using h3

end PhysicsMath.ParticlePhysics.DiracEquation
