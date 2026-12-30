module

public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.Mathematics.SpinorHarmonics
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.RadialEquation
public import PhysicsMath.ParticlePhysics.DiracEquation.Pauli

/-!
# The Dirac atom: from Dirac's equation to the radial equations

An electron in the field of a point charge `Z e`, which is at rest, has the potential energy
`q A_0 = -ζ/|x|` with `ζ = Z α`. A stationary wave `e^{-iEt} u(x)` solves Dirac's equation where
`x ≠ 0` exactly if `(α·p + β M - ζ/|x|) u = E u`. With a spinor harmonic `Φ` of degree `l`
(`Mathematics/SpinorHarmonics.lean`, so `j = l + 1/2`) the ansatz

- `κ = -(l + 1)`: `u = (G/r · Φ/r^l, -i F/r · (σ·x̂) Φ/r^l)`,
- `κ = l + 1`: `u = (G/r · (σ·x̂) Φ/r^l, -i F/r · Φ/r^l)`

solves this equation on a sphere of radius `r` exactly if `G`, `F` solve the radial equations of
`RadialEquation.lean` at `r`. Neither spherical coordinates nor the theory of angular momentum is
used.

## Physical assumptions
The Dirac equation, `diracResidual` with minimal coupling. The potential of the nucleus, the
Coulomb field of a charge at rest (`Electrostatics/Coulomb.lean`), is an input that describes the
system; the field of the electron on itself and the motion of the nucleus are neglected.

## Conventions
`ħ = c = 1`, Heaviside–Lorentz units, the standard representation `diracGamma`. The electron has
the charge `q = -e`, the nucleus `Q = Z e`, and `ζ = -q Q/4π = Z α`.

## Main definitions
- `diracCoulombHamiltonian M ζ u`: `(α·p + β M - ζ/|x|) u` with `p = -i∇`
- `spinorWave g f a b`: `(g(r) a(x), -i f(r) b(x))`
- `minusWave l p G F`, `plusWave l p G F`: the two ansatzes, `κ = ∓(l + 1)`

## Main results
- `diracResidual_coulomb_eq`: only the product of the charges enters
- `diracResidual_stationaryWave_eq_zero_iff`: the stationary equation
- `hamiltonian_minusWave_eq`, `hamiltonian_plusWave_eq`: the radial residuals
- `minusWave_solves_iff`, `plusWave_solves_iff`: for `Φ ≠ 0` the ansatz solves the equation on the
  sphere of radius `r` exactly if the radial equations hold at `r`

## What is not covered
That the functions of these two forms, for all spinor harmonics, are complete: that every state of
the atom is a sum of them is not proved.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A 117, 610 (1928)
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
-/

@[expose] public section

open Matrix Complex MvPolynomial

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism.Maxwell
open PhysicsMath.Electromagnetism.Electrostatics (staticPotential coulombPotential Space spatial)

variable {M ζ E : ℝ}

/-- **The Hamiltonian** `α·p + β M - ζ/|x|` of an electron in the field of a point charge, with
`p = -i∇`, `β = γ⁰` and `αᵢ = γ⁰ γⁱ`. It has this meaning where `u` is differentiable and
`x ≠ 0`. -/
noncomputable def diracCoulombHamiltonian (M ζ : ℝ) (u : Space → SpinorIndex → ℂ) (y : Space) :
    SpinorIndex → ℂ :=
  (∑ i, (diracGamma 0 * spatialGamma i) *ᵥ ((-I) • partialDeriv i u y))
    + (M : ℂ) • (diracGamma 0 *ᵥ u y) - ((ζ / radius y : ℝ) : ℂ) • u y

theorem diracCoulombHamiltonian_add {u v : Space → SpinorIndex → ℂ} {y : Space}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    diracCoulombHamiltonian M ζ (u + v) y
      = diracCoulombHamiltonian M ζ u y + diracCoulombHamiltonian M ζ v y := by
  have h : ∀ i, partialDeriv i (u + v) y = partialDeriv i u y + partialDeriv i v y := fun i =>
    partialDeriv_add hu hv
  simp only [diracCoulombHamiltonian, h, Pi.add_apply, smul_add, mulVec_add,
    Finset.sum_add_distrib]
  abel

theorem diracCoulombHamiltonian_const_smul {u : Space → SpinorIndex → ℂ} {y : Space}
    (hu : DifferentiableAt ℝ u y) (c : ℂ) :
    diracCoulombHamiltonian M ζ (c • u) y = c • diracCoulombHamiltonian M ζ u y := by
  have h : ∀ i, partialDeriv i (c • u) y = c • partialDeriv i u y := fun i => by
    rw [partialDeriv, fderiv_const_smul hu, _root_.smul_apply, partialDeriv]
  simp only [diracCoulombHamiltonian, h, Pi.smul_apply, smul_comm _ c, mulVec_smul,
    ← Finset.smul_sum, smul_sub, smul_add]

/-- The Dirac equation in the Coulomb field depends on the charges only through their product:
`q Q = -4π ζ`, for the electron and a nucleus of charge `Z e` this is `ζ = Z e²/4π = Z α`. -/
theorem diracResidual_coulomb_eq {m : Type*} [Fintype m] (γ : Fin 4 → Matrix m m ℂ) {q Q : ℝ}
    (hq : q * Q = -(4 * Real.pi * ζ)) (ψ : SpinorField m) (x : FourVector) :
    diracResidual γ M q (staticPotential (coulombPotential Q) 0) ψ x
      = diracResidual γ M (-1) (staticPotential (coulombPotential (4 * Real.pi * ζ)) 0) ψ x := by
  have h : ∀ μ, q * staticPotential (coulombPotential Q) 0 x μ
      = -1 * staticPotential (coulombPotential (4 * Real.pi * ζ)) 0 x μ := by
    intro μ
    cases μ using Fin.cases with
    | zero =>
      simp only [staticPotential, Fin.cons_zero,
        PhysicsMath.Electromagnetism.Electrostatics.coulombPotential_eq]
      rw [← mul_div_assoc, ← mul_div_assoc, hq, neg_one_mul]
    | succ i => simp [staticPotential]
  simp only [diracResidual, covD, h]

private theorem partialDeriv_stationaryWave {w : Space → SpinorIndex → ℂ} {x : FourVector}
    (hw : DifferentiableAt ℝ w (spatial x)) (E : ℝ) :
    partialDeriv 0 (stationaryWave E w) x
        = (-(I * E)) • (Complex.exp (-(I * (E * x 0 : ℝ))) • w (spatial x)) ∧
      ∀ i : Fin 3, partialDeriv i.succ (stationaryWave E w) x
        = Complex.exp (-(I * (E * x 0 : ℝ))) • partialDeriv i w (spatial x) := by
  have h1 : HasFDerivAt (fun y : FourVector => ((y 0 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0))
      x :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
      0)).hasFDerivAt
  have h2 := (h1.const_mul (-(I * E))).cexp
  have he : ∀ y : FourVector, Complex.exp (-(I * E) * (y 0 : ℂ))
      = Complex.exp (-(I * (E * y 0 : ℝ))) := fun y => by
    rw [ofReal_mul, neg_mul, mul_assoc]
  have h3 := h2.smul (hw.hasFDerivAt.comp x spatial.hasFDerivAt)
  have hf : stationaryWave E w
      = (fun y : FourVector => Complex.exp (-(I * E) * (y 0 : ℂ))) • (w ∘ spatial) := by
    funext y
    rw [Pi.smul_apply', he]
    rfl
  have h0 : spatial (Pi.single 0 1) = 0 := by
    funext l
    simp [Fin.succ_ne_zero]
  have hi : ∀ i : Fin 3, spatial (Pi.single i.succ 1) = Pi.single i 1 := fun i => by
    funext l
    simp [Pi.single_apply]
  rw [he] at h3
  constructor
  · rw [partialDeriv, hf, h3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, h0, map_zero,
      smul_zero, zero_add, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Complex.ofRealCLM_apply, ofReal_one, smul_eq_mul, mul_one, smul_smul,
      Function.comp_apply]
    rw [mul_comm (-(I * E))]
  · intro i
    rw [partialDeriv, hf, h3.fderiv]
    simp [hi, partialDeriv, (Fin.succ_ne_zero i).symm]

/-- For a stationary wave `e^{-iEt} u(x)` the left side of Dirac's equation minus the right one is
`e^{-iEt} β (E u - H u)`. -/
theorem diracResidual_stationaryWave_coulomb {u : Space → SpinorIndex → ℂ} {x : FourVector}
    (hu : DifferentiableAt ℝ u (spatial x)) :
    diracResidual diracGamma M (-1) (staticPotential (coulombPotential (4 * Real.pi * ζ)) 0)
        (stationaryWave E u) x
      = Complex.exp (-(I * (E * x 0 : ℝ))) • (diracGamma 0 *ᵥ
          ((E : ℂ) • u (spatial x) - diracCoulombHamiltonian M ζ u (spatial x))) := by
  set y := spatial x with hy
  set e := Complex.exp (-(I * (E * x 0 : ℝ))) with he
  have hd := partialDeriv_stationaryWave hu E
  have hval : stationaryWave E u x = e • u y := rfl
  have hA0 : staticPotential (coulombPotential (4 * Real.pi * ζ)) 0 x 0 = ζ / radius y := by
    rw [staticPotential, Fin.cons_zero,
      PhysicsMath.Electromagnetism.Electrostatics.coulombPotential_eq, ← hy,
      mul_div_mul_left _ _ (by positivity : (4 : ℝ) * Real.pi ≠ 0)]
  have hAi : ∀ i : Fin 3,
      staticPotential (coulombPotential (4 * Real.pi * ζ)) 0 x i.succ = 0 := fun i => by
    simp [staticPotential]
  have hD0 : covD (-1) (staticPotential (coulombPotential (4 * Real.pi * ζ)) 0)
      (stationaryWave E u) x 0 = (-(I * (E + ζ / radius y : ℝ)) * e) • u y := by
    rw [covD, hd.1, hA0, hval, ← he, ← hy]
    push_cast
    module
  have hDi : ∀ i : Fin 3, covD (-1) (staticPotential (coulombPotential (4 * Real.pi * ζ)) 0)
      (stationaryWave E u) x i.succ = e • partialDeriv i u y := fun i => by
    rw [covD, hd.2 i, hAi, mul_zero, ofReal_zero, mul_zero, zero_smul, add_zero]
  have h00 : diracGamma 0 * diracGamma 0 = 1 :=
    isGammaFamily_diracGamma.toIsClifford.gamma_zero_mul_self
  have hI : ∀ i : Fin 3, diracGamma 0 *ᵥ ((diracGamma 0 * spatialGamma i)
      *ᵥ ((-I) • partialDeriv i u y)) = (-I) • (spatialGamma i *ᵥ partialDeriv i u y) := by
    intro i
    rw [mulVec_mulVec, ← Matrix.mul_assoc, h00, Matrix.one_mul, mulVec_smul]
  have hR : diracGamma 0 *ᵥ ((E : ℂ) • u y - diracCoulombHamiltonian M ζ u y)
      = ((E + ζ / radius y : ℝ) : ℂ) • (diracGamma 0 *ᵥ u y)
        + I • (∑ i, spatialGamma i *ᵥ partialDeriv i u y) - (M : ℂ) • u y := by
    rw [diracCoulombHamiltonian, mulVec_sub, mulVec_sub, mulVec_add, mulVec_sum]
    simp only [hI]
    simp only [mulVec_smul, mulVec_mulVec _ (diracGamma 0) (diracGamma 0), h00, one_mulVec,
      ← Finset.smul_sum, ofReal_add]
    module
  rw [hR, diracResidual, Fin.sum_univ_succ, hD0, hval]
  simp only [hDi, diracGamma_succ, mulVec_smul, ← Finset.smul_sum]
  have h1 : I * (-(I * (E + ζ / radius y : ℝ)) * e) = e * (E + ζ / radius y : ℝ) := by
    linear_combination (-((E + ζ / radius y : ℝ) : ℂ) * e) * I_mul_I
  rw [smul_add, smul_smul, h1]
  module

/-- **The stationary Dirac equation**: at an event where `u` is differentiable, `e^{-iEt} u(x)`
solves Dirac's equation in the Coulomb field exactly if `(α·p + β M - ζ/|x|) u = E u` there. -/
theorem diracResidual_stationaryWave_eq_zero_iff {u : Space → SpinorIndex → ℂ} {x : FourVector}
    (hu : DifferentiableAt ℝ u (spatial x)) :
    diracResidual diracGamma M (-1) (staticPotential (coulombPotential (4 * Real.pi * ζ)) 0)
        (stationaryWave E u) x = 0
      ↔ diracCoulombHamiltonian M ζ u (spatial x) = (E : ℂ) • u (spatial x) := by
  have h00 : diracGamma 0 * diracGamma 0 = 1 :=
    isGammaFamily_diracGamma.toIsClifford.gamma_zero_mul_self
  rw [diracResidual_stationaryWave_coulomb hu, smul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _)]
  constructor
  · intro h
    have h1 := congrArg (diracGamma 0 *ᵥ ·) h
    simp only [mulVec_mulVec, h00, one_mulVec, mulVec_zero] at h1
    exact (sub_eq_zero.1 h1).symm
  · intro h
    rw [h, sub_self, mulVec_zero]

/-! ### Functions of the radius times polynomials -/

/-- The four-component function `(g(r) a(x), -i f(r) b(x))` with `r = |x|`. -/
noncomputable def spinorWave (g f : ℝ → ℝ) (a b : SpinorPoly) (y : Space) : SpinorIndex → ℂ :=
  Sum.elim ((g (radius y) : ℂ) • spinorEval a y) ((-I * f (radius y)) • spinorEval b y)

private theorem differentiableAt_radial_smul {g : ℝ → ℝ} {g' : ℝ} {y : Space} (hy : y ≠ 0)
    (hg : HasDerivAt g g' (radius y)) (a : SpinorPoly) :
    DifferentiableAt ℝ (fun z => (g (radius z) : ℂ) • spinorEval a z) y := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp y
    (hg.comp_hasFDerivAt y (hasFDerivAt_radius hy)))
  exact h.differentiableAt.smul (differentiable_spinorEval a y)

private theorem partialDeriv_radial_smul {g : ℝ → ℝ} {g' : ℝ} {y : Space} (hy : y ≠ 0)
    (hg : HasDerivAt g g' (radius y)) (a : SpinorPoly) (i : Fin 3) :
    partialDeriv i (fun z => (g (radius z) : ℂ) • spinorEval a z) y
      = (g (radius y) : ℂ) • partialDeriv i (spinorEval a) y
        + ((g' / radius y : ℝ) : ℂ) • ((y i : ℂ) • spinorEval a y) := by
  have h1 : HasFDerivAt (fun z => (g (radius z) : ℂ)) _ y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (hg.comp_hasFDerivAt y (hasFDerivAt_radius hy))
  have h2 := h1.fun_smul (differentiable_spinorEval a y).hasFDerivAt
  rw [partialDeriv, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Complex.ofRealCLM_apply, partialDeriv]
  rw [smul_smul]
  congr 2
  push_cast
  ring

/-- `σ·∇ (g(r) a) = g(r) σ·∇ a + (g'(r)/r) (σ·x) a`. -/
private theorem sum_pauliSigma_partialDeriv_radial_smul {g : ℝ → ℝ} {g' : ℝ} {y : Space}
    (hy : y ≠ 0) (hg : HasDerivAt g g' (radius y)) (a : SpinorPoly) :
    ∑ i, pauliSigma i *ᵥ partialDeriv i (fun z => (g (radius z) : ℂ) • spinorEval a z) y
      = (g (radius y) : ℂ) • spinorEval (sigmaGradPoly a) y
        + ((g' / radius y : ℝ) : ℂ) • (sigmaDot y *ᵥ spinorEval a y) := by
  simp only [partialDeriv_radial_smul hy hg, mulVec_add, mulVec_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, sum_pauliSigma_mulVec_partialDeriv_spinorEval]
  rw [sigmaDot, sum_mulVec]
  simp only [smul_mulVec]

section Wave

variable {g f : ℝ → ℝ} {g' f' : ℝ} {y : Space} {a b : SpinorPoly}

theorem differentiableAt_spinorWave (hy : y ≠ 0) (hg : HasDerivAt g g' (radius y))
    (hf : HasDerivAt f f' (radius y)) : DifferentiableAt ℝ (spinorWave g f a b) y := by
  refine differentiableAt_pi.2 fun c => ?_
  rcases c with c | c
  · exact differentiableAt_pi.1 (differentiableAt_radial_smul hy hg a) c
  · have h := (differentiableAt_radial_smul hy hf b).const_smul (-I)
    have h' := differentiableAt_pi.1 h c
    have he : (fun z => spinorWave g f a b z (Sum.inr c))
        = fun z => ((-I) • (f (radius z) : ℂ) • spinorEval b z) c := by
      funext z
      simp [spinorWave, mul_assoc]
    rw [he]
    exact h'

/-- The two pairs of components of `H (g a, -i f b)`. -/
private theorem hamiltonian_spinorWave (hy : y ≠ 0) (hg : HasDerivAt g g' (radius y))
    (hf : HasDerivAt f f' (radius y)) :
    diracCoulombHamiltonian M ζ (spinorWave g f a b) y
      = Sum.elim
        (-((f (radius y) : ℂ) • spinorEval (sigmaGradPoly b) y
            + ((f' / radius y : ℝ) : ℂ) • (sigmaDot y *ᵥ spinorEval b y))
          + (((M - ζ / radius y) * g (radius y) : ℝ) : ℂ) • spinorEval a y)
        ((-I) • ((g (radius y) : ℂ) • spinorEval (sigmaGradPoly a) y
            + ((g' / radius y : ℝ) : ℂ) • (sigmaDot y *ᵥ spinorEval a y))
          + (I * (((M + ζ / radius y) * f (radius y) : ℝ) : ℂ)) • spinorEval b y) := by
  set w := spinorWave g f a b with hw
  have hdw : DifferentiableAt ℝ w y := differentiableAt_spinorWave hy hg hf
  have hcomp : ∀ (i : Fin 3) (r : Fin 2 → SpinorIndex),
      partialDeriv i w y ∘ r = partialDeriv i (fun z => w z ∘ r) y := by
    intro i r
    set L : (SpinorIndex → ℂ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinorIndex => ℂ) (r j) with hL
    exact (partialDeriv_clm_comp L hdw i).symm
  have hu : (fun z => w z ∘ Sum.inl) = fun z => (g (radius z) : ℂ) • spinorEval a z := by
    funext z
    rfl
  have hl : (fun z => w z ∘ Sum.inr)
      = fun z => (-I) • ((f (radius z) : ℂ) • spinorEval b z) := by
    funext z
    rw [smul_smul]
    rfl
  have hdl : ∀ i, partialDeriv i w y ∘ Sum.inr
      = (-I) • partialDeriv i (fun z => (f (radius z) : ℂ) • spinorEval b z) y := by
    intro i
    rw [hcomp, hl, partialDeriv, show (fun z => (-I) • ((f (radius z) : ℂ) • spinorEval b z))
      = (-I) • (fun z => (f (radius z) : ℂ) • spinorEval b z) from rfl,
      fderiv_const_smul (differentiableAt_radial_smul hy hf b), _root_.smul_apply, partialDeriv]
  have hdu : ∀ i, partialDeriv i w y ∘ Sum.inl
      = partialDeriv i (fun z => (g (radius z) : ℂ) • spinorEval a z) y := fun i => by
    rw [hcomp, hu]
  have hmat : ∀ i : Fin 3, diracGamma 0 * spatialGamma i
      = fromBlocks 0 (pauliSigma i) (pauliSigma i) 0 := fun i => by
    simp [spatialGamma, fromBlocks_multiply]
  have hsum : ∑ i, (diracGamma 0 * spatialGamma i) *ᵥ ((-I) • partialDeriv i w y)
      = Sum.elim
        ((-I) • ∑ i, pauliSigma i *ᵥ (partialDeriv i w y ∘ Sum.inr))
        ((-I) • ∑ i, pauliSigma i *ᵥ (partialDeriv i w y ∘ Sum.inl)) := by
    simp only [hmat, mulVec_smul, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero,
      ← Finset.smul_sum]
    funext c
    rcases c with c | c <;> simp [Finset.sum_apply]
  have hbeta : diracGamma 0 *ᵥ w y = Sum.elim (w y ∘ Sum.inl) (-(w y ∘ Sum.inr)) := by
    rw [diracGamma_zero, fromBlocks_mulVec]
    simp [neg_mulVec]
  rw [diracCoulombHamiltonian, hsum, hbeta]
  simp only [hdl, hdu, mulVec_smul, ← Finset.smul_sum,
    sum_pauliSigma_partialDeriv_radial_smul hy hg,
    sum_pauliSigma_partialDeriv_radial_smul hy hf]
  have hI : ∀ v : Fin 2 → ℂ, (-I) • (-I) • v = -v := fun v => by
    rw [smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]
  rw [hI]
  funext c
  rcases c with c | c <;>
    simp only [hw, spinorWave, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, Function.comp_apply, smul_eq_mul] <;>
    push_cast <;> ring

end Wave

/-! ### The two ansatzes -/

/-- The state with `κ = -(l + 1)`: `(G/r · Φ/r^l, -i F/r · (σ·x̂) Φ/r^l)`. -/
noncomputable def minusWave (l : ℕ) (p : SpinorPoly) (G F : ℝ → ℝ) : Space → SpinorIndex → ℂ :=
  spinorWave (fun r => G r / r ^ (l + 1)) (fun r => F r / r ^ (l + 2)) p (sigmaMulPoly p)

/-- The state with `κ = l + 1`: `(G/r · (σ·x̂) Φ/r^l, -i F/r · Φ/r^l)`. -/
noncomputable def plusWave (l : ℕ) (p : SpinorPoly) (G F : ℝ → ℝ) : Space → SpinorIndex → ℂ :=
  spinorWave (fun r => G r / r ^ (l + 2)) (fun r => F r / r ^ (l + 1)) (sigmaMulPoly p) p

section Ansatz

variable {l : ℕ} {p : SpinorPoly} {G F : ℝ → ℝ} {G' F' : ℝ} {y : Space}

private theorem hasDerivAt_div_pow {H : ℝ → ℝ} {H' r : ℝ} (hH : HasDerivAt H H' r) (hr : r ≠ 0)
    (n : ℕ) : HasDerivAt (fun r => H r / r ^ n) ((H' - n * H r / r) / r ^ n) r := by
  refine (hH.div (hasDerivAt_pow n r) (pow_ne_zero n hr)).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    field_simp
    ring

theorem differentiableAt_minusWave (hy : y ≠ 0) (hG : HasDerivAt G G' (radius y))
    (hF : HasDerivAt F F' (radius y)) : DifferentiableAt ℝ (minusWave l p G F) y :=
  differentiableAt_spinorWave hy (hasDerivAt_div_pow hG (radius_pos hy).ne' _)
    (hasDerivAt_div_pow hF (radius_pos hy).ne' _)

theorem differentiableAt_plusWave (hy : y ≠ 0) (hG : HasDerivAt G G' (radius y))
    (hF : HasDerivAt F F' (radius y)) : DifferentiableAt ℝ (plusWave l p G F) y :=
  differentiableAt_spinorWave hy (hasDerivAt_div_pow hG (radius_pos hy).ne' _)
    (hasDerivAt_div_pow hF (radius_pos hy).ne' _)

/-- **The radial residuals for `κ = -(l + 1)`**: `H u - E u` consists of the differences of the two
sides of the radial equations. -/
theorem hamiltonian_minusWave_eq (hp : IsSpinorHarmonic l p) (hy : y ≠ 0)
    (hG : HasDerivAt G G' (radius y)) (hF : HasDerivAt F F' (radius y)) :
    diracCoulombHamiltonian M ζ (minusWave l p G F) y - (E : ℂ) • minusWave l p G F y
      = Sum.elim
        (((-(F' - (-(l + 1 : ℝ) / radius y * F (radius y)
            + (M - E - ζ / radius y) * G (radius y))) / radius y ^ (l + 1) : ℝ) : ℂ)
          • spinorEval p y)
        ((-I * ((G' - (-(-(l + 1 : ℝ) / radius y) * G (radius y)
            + (E + M + ζ / radius y) * F (radius y))) / radius y ^ (l + 2) : ℝ))
          • spinorEval (sigmaMulPoly p) y) := by
  have hr := (radius_pos hy).ne'
  rw [minusWave, hamiltonian_spinorWave hy (hasDerivAt_div_pow hG hr _)
    (hasDerivAt_div_pow hF hr _), hp.sigmaGradPoly_sigmaMulPoly, hp.sigmaGrad_eq_zero]
  have h0 : spinorEval 0 y = 0 := by
    funext c
    simp [spinorEval]
  have h1 : spinorEval ((2 * l + 3 : ℂ) • p) y = (2 * l + 3 : ℂ) • spinorEval p y := by
    funext c
    simp [spinorEval, smul_eq_C_mul]
  rw [h0, h1, spinorEval_sigmaMulPoly, sigmaDot_mulVec_sigmaDot, ← radius_sq]
  funext c
  rcases c with c | c <;>
    simp only [spinorWave, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, spinorEval_sigmaMulPoly] <;>
    push_cast <;> field_simp <;> ring

/-- **The radial residuals for `κ = l + 1`**. -/
theorem hamiltonian_plusWave_eq (hp : IsSpinorHarmonic l p) (hy : y ≠ 0)
    (hG : HasDerivAt G G' (radius y)) (hF : HasDerivAt F F' (radius y)) :
    diracCoulombHamiltonian M ζ (plusWave l p G F) y - (E : ℂ) • plusWave l p G F y
      = Sum.elim
        (((-(F' - ((l + 1 : ℝ) / radius y * F (radius y)
            + (M - E - ζ / radius y) * G (radius y))) / radius y ^ (l + 2) : ℝ) : ℂ)
          • spinorEval (sigmaMulPoly p) y)
        ((-I * ((G' - (-((l + 1 : ℝ) / radius y) * G (radius y)
            + (E + M + ζ / radius y) * F (radius y))) / radius y ^ (l + 1) : ℝ))
          • spinorEval p y) := by
  have hr := (radius_pos hy).ne'
  rw [plusWave, hamiltonian_spinorWave hy (hasDerivAt_div_pow hG hr _)
    (hasDerivAt_div_pow hF hr _), hp.sigmaGradPoly_sigmaMulPoly, hp.sigmaGrad_eq_zero]
  have h0 : spinorEval 0 y = 0 := by
    funext c
    simp [spinorEval]
  have h1 : spinorEval ((2 * l + 3 : ℂ) • p) y = (2 * l + 3 : ℂ) • spinorEval p y := by
    funext c
    simp [spinorEval, smul_eq_C_mul]
  rw [h0, h1, spinorEval_sigmaMulPoly, sigmaDot_mulVec_sigmaDot, ← radius_sq]
  funext c
  rcases c with c | c <;>
    simp only [spinorWave, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, spinorEval_sigmaMulPoly] <;>
    push_cast <;> field_simp <;> ring

end Ansatz

/-- On every sphere there is a point where `Φ` and `(σ·x) Φ` do not vanish. -/
private theorem exists_spinorEval_ne_zero {l : ℕ} {p : SpinorPoly}
    (hp : ∀ a, (p a).IsHomogeneous l) (h0 : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ y : Space, radius y = r ∧ spinorEval p y ≠ 0 ∧ spinorEval (sigmaMulPoly p) y ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h0 (eq_zero_of_spinorEval_sphere hp hr fun y hy => ?_)
  by_contra h1
  have h2 := hc y hy h1
  rw [spinorEval_sigmaMulPoly] at h2
  have h3 := sigmaDot_mulVec_sigmaDot y (spinorEval p y)
  rw [h2, mulVec_zero, eq_comm, smul_eq_zero, ofReal_eq_zero, ← radius_sq, hy] at h3
  exact h1 (h3.resolve_left (pow_ne_zero 2 hr.ne'))

private theorem coeff_eq_zero_of_elim {c d : ℂ} {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (Sum.elim (c • v) (d • w) : SpinorIndex → ℂ) = 0) : c = 0 ∧ d = 0 := by
  have h1 : c • v = 0 := funext fun i => congrFun h (Sum.inl i)
  have h2 : d • w = 0 := funext fun i => congrFun h (Sum.inr i)
  exact ⟨(smul_eq_zero.1 h1).resolve_right hv, (smul_eq_zero.1 h2).resolve_right hw⟩

section Iff

variable {l : ℕ} {p : SpinorPoly} {G F : ℝ → ℝ} {G' F' r : ℝ}

/-- **The reduction for `κ = -(l + 1)`**: for a spinor harmonic `Φ ≠ 0` of degree `l`, the ansatz
solves `H u = E u` on the sphere of radius `r > 0` exactly if `G`, `F` obey the radial equations
at `r`. -/
theorem minusWave_solves_iff (hp : IsSpinorHarmonic l p) (h0 : p ≠ 0) (hr : 0 < r)
    (hG : HasDerivAt G G' r) (hF : HasDerivAt F F' r) :
    (∀ y : Space, radius y = r → diracCoulombHamiltonian M ζ (minusWave l p G F) y
        = (E : ℂ) • minusWave l p G F y) ↔
      G' = -(-(l + 1 : ℝ) / r) * G r + (E + M + ζ / r) * F r ∧
        F' = -(l + 1 : ℝ) / r * F r + (M - E - ζ / r) * G r := by
  have key : ∀ y : Space, radius y = r → _ := fun y hy =>
    hamiltonian_minusWave_eq (M := M) (ζ := ζ) (E := E) (G' := G') (F' := F') hp
      (show y ≠ 0 from fun h => hr.ne' (by rw [← hy, h, radius_zero]))
      (hy ▸ hG) (hy ▸ hF)
  constructor
  · intro h
    obtain ⟨y, hy, h1, h2⟩ := exists_spinorEval_ne_zero hp.isHomogeneous h0 hr
    have h3 := key y hy
    rw [h y hy, sub_self, hy, eq_comm] at h3
    obtain ⟨h4, h5⟩ := coeff_eq_zero_of_elim h1 h2 h3
    rw [ofReal_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hr.ne'), neg_eq_zero,
      sub_eq_zero] at h4
    rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 I_ne_zero), ofReal_eq_zero, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ hr.ne'), sub_eq_zero] at h5
    exact ⟨h5, h4⟩
  · rintro ⟨h1, h2⟩ y hy
    have h3 := key y hy
    rw [hy, ← h1, ← h2] at h3
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h3
    rw [← sub_eq_zero, h3]
    funext c
    rcases c with c | c <;> rfl

/-- **The reduction for `κ = l + 1`**. -/
theorem plusWave_solves_iff (hp : IsSpinorHarmonic l p) (h0 : p ≠ 0) (hr : 0 < r)
    (hG : HasDerivAt G G' r) (hF : HasDerivAt F F' r) :
    (∀ y : Space, radius y = r → diracCoulombHamiltonian M ζ (plusWave l p G F) y
        = (E : ℂ) • plusWave l p G F y) ↔
      G' = -((l + 1 : ℝ) / r) * G r + (E + M + ζ / r) * F r ∧
        F' = (l + 1 : ℝ) / r * F r + (M - E - ζ / r) * G r := by
  have key : ∀ y : Space, radius y = r → _ := fun y hy =>
    hamiltonian_plusWave_eq (M := M) (ζ := ζ) (E := E) (G' := G') (F' := F') hp
      (show y ≠ 0 from fun h => hr.ne' (by rw [← hy, h, radius_zero]))
      (hy ▸ hG) (hy ▸ hF)
  constructor
  · intro h
    obtain ⟨y, hy, h1, h2⟩ := exists_spinorEval_ne_zero hp.isHomogeneous h0 hr
    have h3 := key y hy
    rw [h y hy, sub_self, hy, eq_comm] at h3
    obtain ⟨h4, h5⟩ := coeff_eq_zero_of_elim h2 h1 h3
    rw [ofReal_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hr.ne'), neg_eq_zero,
      sub_eq_zero] at h4
    rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 I_ne_zero), ofReal_eq_zero, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ hr.ne'), sub_eq_zero] at h5
    exact ⟨h5, h4⟩
  · rintro ⟨h1, h2⟩ y hy
    have h3 := key y hy
    rw [hy, ← h1, ← h2] at h3
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h3
    rw [← sub_eq_zero, h3]
    funext c
    rcases c with c | c <;> rfl

end Iff

end PhysicsMath.ParticlePhysics.DiracEquation
