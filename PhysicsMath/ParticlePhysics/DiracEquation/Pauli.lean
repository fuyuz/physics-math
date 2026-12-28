module

public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations

/-!
# The magnetic moment of the electron: `g = 2`

For a static magnetic field `B = ∇ × a` and no electric potential, the upper two components `φ` of
a stationary solution with energy `E` satisfy exactly

`(1/2M) (π² - q σ·B) φ = ((E² - M²)/2M) φ`,  `π = -i∇ - q a`.

This is Pauli's equation: with the spin `S = σ/2` the term `-(q/2M) σ·B` is
`-g (q/2M) S·B` with **`g = 2`**. Nothing about the magnetic moment is put in. For `E = M + ε` the
right hand side is `(ε + ε²/2M) φ`, so it tends to `ε φ` for energies small compared with the mass.

## Physical assumptions
The Dirac equation `SolvesDirac` with minimal coupling.

## Conventions
`ħ = c = 1`, Heaviside–Lorentz units, `q` is the charge. The vector potential `a` has the
components `a^i`, so the covariant potential is `A_μ = (0, -a)`. The standard representation
`diracGamma` is used.

## Main definitions
- `kineticMomentum q a i`: `π_i = -i ∂_i - q a_i`
- `sigmaPi q a`: `σ·π`
- `curl a`
- `staticPotential a`, `stationaryWave E w = e^{-iEt} w(x)`

## Main results
- `sigmaPi_sigmaPi`: `(σ·π)² = π² - q σ·B`
- `solvesDirac_stationaryWave_iff`: the stationary equations for the two pairs of components
- `sq_kineticMomentum_eq`, `pauli_equation`: Pauli's equation with `g = 2`
- `solvesDirac_of_pauli`: conversely, for `E ≠ -M` every solution of Pauli's equation gives a
  solution of the Dirac equation

## What is not covered
The corrections `g - 2` of quantum electrodynamics; electric fields, spin-orbit coupling and the
hydrogen atom; a systematic expansion in `1/c`.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. A 117, 610 (1928)
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1, 4
- J. J. Sakurai, *Advanced Quantum Mechanics*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell

variable {k : Type*} [Fintype k]

/-- The kinetic momentum `π_i f = -i ∂_i f - q a_i f` in the vector potential `a`. -/
noncomputable def kineticMomentum (q : ℝ) (a : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (i : Fin 3)
    (f : (Fin 3 → ℝ) → (k → ℂ)) (x : Fin 3 → ℝ) : k → ℂ :=
  (-I) • partialDeriv i f x - ((q * a x i : ℝ) : ℂ) • f x

/-- The operator `σ·π` on two-component functions. -/
noncomputable def sigmaPi (q : ℝ) (a : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ∑ i, pauliSigma i *ᵥ kineticMomentum q a i f x

/-- The magnetic field `∇ × a`. -/
noncomputable def curl (a : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun y => a y 2) x - partialDeriv 2 (fun y => a y 1) x,
    partialDeriv 2 (fun y => a y 0) x - partialDeriv 0 (fun y => a y 2) x,
    partialDeriv 0 (fun y => a y 1) x - partialDeriv 1 (fun y => a y 0) x]

variable {q M E : ℝ} {a : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

private theorem hasFDerivAt_potential_mul (ha : Differentiable ℝ a) (q : ℝ) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y => ((q * a y i : ℝ) : ℂ))
      ((q : ℂ) • Complex.ofRealCLM.comp (fderiv ℝ (fun y => a y i) x)) x := by
  have h1 : HasFDerivAt (fun y => ((a y i : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y => a y i) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (differentiable_pi.1 ha i x).hasFDerivAt
  have he : (fun y => ((q * a y i : ℝ) : ℂ)) = fun y => (q : ℂ) * (a y i : ℂ) := by
    funext y
    rw [ofReal_mul]
  rw [he]
  exact h1.const_mul (q : ℂ)

theorem differentiable_kineticMomentum {f : (Fin 3 → ℝ) → (k → ℂ)} (ha : Differentiable ℝ a)
    (hf : ContDiff ℝ 2 f) (i : Fin 3) : Differentiable ℝ (kineticMomentum q a i f) := by
  intro x
  have h1 : DifferentiableAt ℝ (partialDeriv i f) x :=
    (contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero x
  exact (h1.const_smul (-I)).sub ((hasFDerivAt_potential_mul ha q i x).differentiableAt.smul
    (hf.differentiable two_ne_zero x))

private theorem kineticMomentum_kineticMomentum {f : (Fin 3 → ℝ) → (k → ℂ)}
    (ha : Differentiable ℝ a) (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Fin 3 → ℝ) :
    kineticMomentum q a i (kineticMomentum q a j f) x
      = -partialDeriv i (partialDeriv j f) x
        + (I * (q * partialDeriv i (fun y => a y j) x : ℝ)) • f x
        + (I * (q * a x j : ℝ)) • partialDeriv i f x
        + (I * (q * a x i : ℝ)) • partialDeriv j f x
        + (((q * a x i : ℝ) : ℂ) * ((q * a x j : ℝ) : ℂ)) • f x := by
  have h1 : DifferentiableAt ℝ (partialDeriv j f) x :=
    (contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero x
  have hfx := hf.differentiable two_ne_zero x
  have hc := hasFDerivAt_potential_mul ha q j x
  have hd : partialDeriv i (fun y => ((q * a y j : ℝ) : ℂ) • f y) x
      = ((q * a x j : ℝ) : ℂ) • partialDeriv i f x
        + ((q * partialDeriv i (fun y => a y j) x : ℝ) : ℂ) • f x := by
    have h := hc.smul hfx.hasFDerivAt
    rw [partialDeriv, show (fun y => ((q * a y j : ℝ) : ℂ) • f y)
      = (fun y => ((q * a y j : ℝ) : ℂ)) • f from rfl, h.fderiv]
    simp [partialDeriv]
  have hsum : partialDeriv i (kineticMomentum q a j f) x
      = (-I) • partialDeriv i (partialDeriv j f) x
        - partialDeriv i (fun y => ((q * a y j : ℝ) : ℂ) • f y) x := by
    have h2 : partialDeriv i (fun y => (-I) • partialDeriv j f y) x
        = (-I) • partialDeriv i (partialDeriv j f) x := by
      rw [partialDeriv, show (fun y => (-I) • partialDeriv j f y)
        = (-I) • partialDeriv j f from rfl, fderiv_const_smul h1, _root_.smul_apply, partialDeriv]
    refine (partialDeriv_sub (f := fun y => (-I) • partialDeriv j f y)
      (g := fun y => ((q * a y j : ℝ) : ℂ) • f y) (h1.const_smul (-I))
      (hc.differentiableAt.smul hfx)).trans ?_
    rw [h2]
  rw [kineticMomentum, hsum, hd, kineticMomentum]
  simp only [smul_sub, smul_add, smul_smul, neg_mul, mul_neg, I_mul_I, neg_neg]
  module

/-- `[π_i, π_j] f = i q (∂_i a_j - ∂_j a_i) f`. -/
theorem kineticMomentum_commutator {f : (Fin 3 → ℝ) → (k → ℂ)} (ha : Differentiable ℝ a)
    (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Fin 3 → ℝ) :
    kineticMomentum q a i (kineticMomentum q a j f) x
      - kineticMomentum q a j (kineticMomentum q a i f) x
      = (I * (q * (partialDeriv i (fun y => a y j) x
          - partialDeriv j (fun y => a y i) x) : ℝ)) • f x := by
  rw [kineticMomentum_kineticMomentum ha hf, kineticMomentum_kineticMomentum ha hf,
    partialDeriv_comm hf j i]
  push_cast
  module

private theorem kineticMomentum_sum_mulVec {ι : Type*} [Fintype ι] {l : Type*} [Fintype l]
    (N : ι → Matrix k l ℂ) {g : ι → (Fin 3 → ℝ) → (l → ℂ)} (hg : ∀ j, Differentiable ℝ (g j))
    (i : Fin 3) (x : Fin 3 → ℝ) :
    kineticMomentum q a i (fun y => ∑ j, N j *ᵥ g j y) x
      = ∑ j, N j *ᵥ kineticMomentum q a i (g j) x := by
  rw [kineticMomentum, partialDeriv_sum fun j _ => differentiableAt_mulVec_const (N j) (hg j x)]
  simp only [partialDeriv_mulVec_const _ (hg _ x), kineticMomentum, mulVec_sub, mulVec_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- **`(σ·π)² = π² - q σ·B`** with `π = -i∇ - q a` and `B = ∇ × a`. -/
theorem sigmaPi_sigmaPi {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} (ha : Differentiable ℝ a)
    (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) :
    sigmaPi q a (sigmaPi q a f) x
      = ∑ i, kineticMomentum q a i (kineticMomentum q a i f) x
        - (q : ℂ) • ∑ i, (curl a x i : ℂ) • (pauliSigma i *ᵥ f x) := by
  set v := fun i j => kineticMomentum q a i (kineticMomentum q a j f) x with hv
  have h1 : sigmaPi q a (sigmaPi q a f) x = ∑ i, ∑ j, (pauliSigma i * pauliSigma j) *ᵥ v i j := by
    rw [sigmaPi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show sigmaPi q a f = fun y => ∑ j, pauliSigma j *ᵥ kineticMomentum q a j f y from rfl,
      kineticMomentum_sum_mulVec _ fun j => differentiable_kineticMomentum ha hf j, mulVec_sum]
    simp only [mulVec_mulVec, hv]
  have hc : ∀ i j, v j i = v i j - (I * (q * (partialDeriv i (fun y => a y j) x
      - partialDeriv j (fun y => a y i) x) : ℝ)) • f x := fun i j => by
    rw [← kineticMomentum_commutator ha hf i j x, sub_sub_cancel]
  have h2 : ∑ i, kineticMomentum q a i (kineticMomentum q a i f) x = ∑ i, v i i := by
    simp only [hv]
  rw [h1, h2]
  simp only [curl, cons_val, Fin.sum_univ_three, pauliSigma_mul_self, one_mulVec,
    pauliSigma_zero_mul_one,
    pauliSigma_one_mul_zero, pauliSigma_one_mul_two, pauliSigma_two_mul_one,
    pauliSigma_two_mul_zero, pauliSigma_zero_mul_two, neg_mulVec, smul_mulVec]
  rw [hc 0 1, hc 1 2, hc 2 0]
  simp only [mulVec_sub, mulVec_smul]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring

/-! ### Stationary states in a static magnetic field -/

/-- The covariant potential `A_μ = (0, -a)` of a static magnetic field. -/
def staticPotential (a : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Potential :=
  fun x => Fin.cons 0 fun i => -a (fun j => x j.succ) i

/-- The stationary wave `e^{-iEt} w(x)` with energy `E`. -/
noncomputable def stationaryWave (E : ℝ) (w : (Fin 3 → ℝ) → (k → ℂ)) : SpinorField k :=
  fun x => Complex.exp (-(I * (E * x 0 : ℝ))) • w fun j => x j.succ

/-- The magnetic field of `staticPotential a` is `∇ × a`. -/
theorem magneticField_staticPotential (ha : Differentiable ℝ a) (x : FourVector) :
    magneticField (staticPotential a) x = curl a fun j => x j.succ := by
  set P : FourVector →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ with hP
  have hd : ∀ (i j : Fin 3), partialDeriv i.succ (fun y => staticPotential a y j.succ) x
      = -partialDeriv i (fun z => a z j) fun l => x l.succ := by
    intro i j
    have h := ((differentiable_pi.1 ha j (P x)).hasFDerivAt.comp x P.hasFDerivAt).neg
    have he : (fun y => staticPotential a y j.succ) = -((fun z => a z j) ∘ P) := by
      funext y
      simp [staticPotential, hP, Function.comp_def, ContinuousLinearMap.proj]
    have hb : P (Pi.single i.succ 1) = Pi.single i 1 := by
      funext l
      simp [hP, Pi.single_apply]
    rw [partialDeriv, he, h.fderiv, _root_.neg_apply, ContinuousLinearMap.comp_apply, hb,
      partialDeriv]
    simp only [hP, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  funext i
  fin_cases i <;>
    simp only [magneticField, curl, PhysicsMath.Electromagnetism.Maxwell.fieldStrength, h1, h2, h3,
      hd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> ring

private theorem hasFDerivAt_stationaryWave {w : (Fin 3 → ℝ) → (k → ℂ)} (hw : Differentiable ℝ w)
    (E : ℝ) (x : FourVector) :
    HasFDerivAt (stationaryWave E w)
      (Complex.exp (-(I * (E * x 0 : ℝ))) • ((fderiv ℝ w fun j => x j.succ).comp
          (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) j.succ))
        + (Complex.exp (-(I * (E * x 0 : ℝ))) • (-(I * E)) • Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)).smulRight
          (w fun j => x j.succ)) x := by
  set P : FourVector →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ with hP
  have h1 : HasFDerivAt (fun y : FourVector => ((y 0 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)) x :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
      0)).hasFDerivAt
  have h2 := (h1.const_mul (-(I * E))).cexp
  have he : (fun y : FourVector => Complex.exp (-(I * (E * y 0 : ℝ))))
      = fun y => Complex.exp (-(I * E) * (y 0 : ℂ)) := by
    funext y
    rw [ofReal_mul, neg_mul, mul_assoc]
  have hx : -(I * E) * (x 0 : ℂ) = -(I * (E * x 0 : ℝ)) := by
    rw [ofReal_mul, neg_mul, mul_assoc]
  rw [← he, hx] at h2
  exact h2.smul ((hw (P x)).hasFDerivAt.comp x P.hasFDerivAt)

private theorem diracResidual_stationaryWave {w : (Fin 3 → ℝ) → (SpinorIndex → ℂ)}
    (hw : Differentiable ℝ w) (x : FourVector) :
    diracResidual diracGamma M q (staticPotential a) (stationaryWave E w) x
      = Complex.exp (-(I * (E * x 0 : ℝ))) •
        ((E : ℂ) • (diracGamma 0 *ᵥ w fun j => x j.succ)
          - ∑ i, spatialGamma i *ᵥ kineticMomentum q a i w (fun j => x j.succ)
          - (M : ℂ) • w fun j => x j.succ) := by
  set y : Fin 3 → ℝ := fun j => x j.succ with hy
  set e := Complex.exp (-(I * (E * x 0 : ℝ))) with he
  have hval : stationaryWave E w x = e • w y := by
    rw [stationaryWave]
  have hD0 : covD q (staticPotential a) (stationaryWave E w) x 0
      = (-(I * E)) • (e • w y) := by
    have hd : partialDeriv 0 (stationaryWave E w) x = (-(I * E)) • (e • w y) := by
      have hb : (ContinuousLinearMap.pi fun j : Fin 3 =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ)
            (Pi.single 0 1) = 0 := by
        funext l
        simp [Fin.succ_ne_zero]
      rw [partialDeriv, (hasFDerivAt_stationaryWave hw E x).fderiv, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply, hb, map_zero, smul_zero, zero_add,
        ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Complex.ofRealCLM_apply, ofReal_one, ← he, smul_eq_mul, smul_eq_mul, mul_one, smul_smul,
        mul_comm e]
    have h0 : staticPotential a x 0 = 0 := by
      rw [staticPotential, Fin.cons_zero]
    rw [covD, hd, h0, mul_zero, ofReal_zero, mul_zero, zero_smul, add_zero]
  have hDi : ∀ i : Fin 3, covD q (staticPotential a) (stationaryWave E w) x i.succ
      = (I * e) • kineticMomentum q a i w y := by
    intro i
    have hd : partialDeriv i.succ (stationaryWave E w) x = e • partialDeriv i w y := by
      have hb : (ContinuousLinearMap.pi fun j : Fin 3 =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ)
            (Pi.single i.succ 1) = Pi.single i 1 := by
        funext l
        simp [Pi.single_apply]
      rw [partialDeriv, (hasFDerivAt_stationaryWave hw E x).fderiv, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply, hb,
        ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, map_zero, smul_zero, smul_zero, zero_smul,
        add_zero, partialDeriv]
    have hA : staticPotential a x i.succ = -a y i := by
      rw [staticPotential, Fin.cons_succ]
    rw [covD, hd, hA, hval, kineticMomentum]
    match_scalars
    all_goals ring_nf
    rw [I_sq, neg_one_mul, neg_neg]
  rw [diracResidual, Fin.sum_univ_succ, hD0, hval]
  simp only [hDi, diracGamma_succ, mulVec_smul, ← Finset.smul_sum, smul_add, smul_sub,
    smul_smul]
  have h1 : I * (-(I * E) * e) = e * E := by
    rw [neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, I_mul_I, neg_one_mul, neg_mul, neg_neg,
      mul_comm]
  have h2 : I * (I * e) = -e := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [h1, h2, neg_smul, ← sub_eq_add_neg, mul_comm (M : ℂ)]

private theorem kineticMomentum_comp {l : Type*} [Fintype l] (r : l → k)
    {w : (Fin 3 → ℝ) → (k → ℂ)} (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    kineticMomentum q a i (fun y => w y ∘ r) x = kineticMomentum q a i w x ∘ r := by
  have hd : partialDeriv i (fun y => w y ∘ r) x = partialDeriv i w x ∘ r := by
    have h := (ContinuousLinearMap.pi fun j : l =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k => ℂ) (r j)).hasFDerivAt.comp x
        hw.hasFDerivAt
    have he : (fun y => w y ∘ r) = (ContinuousLinearMap.pi fun j : l =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k => ℂ) (r j)) ∘ w := by
      funext y j
      simp
    rw [partialDeriv, he, h.fderiv]
    funext j
    simp [partialDeriv]
  funext j
  simp [kineticMomentum, hd]

/-- **The stationary Dirac equation** in a static magnetic field, for the upper components `φ` and
the lower components `χ`: `σ·π χ = (E - M) φ` and `σ·π φ = (E + M) χ`. -/
theorem solvesDirac_stationaryWave_iff {w : (Fin 3 → ℝ) → (SpinorIndex → ℂ)}
    (hw : Differentiable ℝ w) :
    SolvesDirac diracGamma M q (staticPotential a) (stationaryWave E w) ↔
      ∀ y, sigmaPi q a (fun z => w z ∘ Sum.inr) y = ((E - M : ℝ) : ℂ) • (w y ∘ Sum.inl)
        ∧ sigmaPi q a (fun z => w z ∘ Sum.inl) y = ((E + M : ℝ) : ℂ) • (w y ∘ Sum.inr) := by
  have key : ∀ y : Fin 3 → ℝ,
      (E : ℂ) • (diracGamma 0 *ᵥ w y)
          - ∑ i, spatialGamma i *ᵥ kineticMomentum q a i w y - (M : ℂ) • w y
        = Sum.elim
          (((E - M : ℝ) : ℂ) • (w y ∘ Sum.inl) - sigmaPi q a (fun z => w z ∘ Sum.inr) y)
          (sigmaPi q a (fun z => w z ∘ Sum.inl) y - ((E + M : ℝ) : ℂ) • (w y ∘ Sum.inr)) := by
    intro y
    funext b
    simp only [sigmaPi, kineticMomentum_comp _ (hw y), diracGamma_zero, spatialGamma,
      fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add, add_zero, neg_mulVec, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply]
    rcases b with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        Finset.sum_apply, Function.comp_apply, Finset.sum_neg_distrib, smul_eq_mul] <;>
      push_cast <;> ring
  have hd : Differentiable ℝ (stationaryWave E w) := fun x =>
    (hasFDerivAt_stationaryWave hw E x).differentiableAt
  constructor
  · intro h y
    have h1 := h.equation (Fin.cons 0 y)
    rw [diracResidual_stationaryWave hw, smul_eq_zero] at h1
    have h2 := h1.resolve_left (Complex.exp_ne_zero _)
    simp only [Fin.cons_succ] at h2
    rw [key] at h2
    exact ⟨(sub_eq_zero.1 (funext fun b => congrFun h2 (Sum.inl b))).symm,
      sub_eq_zero.1 (funext fun b => congrFun h2 (Sum.inr b))⟩
  · intro h
    refine ⟨hd, fun x => ?_⟩
    rw [diracResidual_stationaryWave hw, key, (h _).1, (h _).2, sub_self, sub_self]
    have h0 : (Sum.elim 0 0 : SpinorIndex → ℂ) = 0 := by
      funext b
      rcases b with b | b <;> rfl
    rw [h0, smul_zero]

private theorem sigmaPi_const_smul {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} (hf : Differentiable ℝ f)
    (c : ℂ) (x : Fin 3 → ℝ) : sigmaPi q a (fun y => c • f y) x = c • sigmaPi q a f x := by
  rw [sigmaPi, sigmaPi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : partialDeriv i (fun y => c • f y) x = c • partialDeriv i f x := by
    rw [partialDeriv, show (fun y => c • f y) = c • f from rfl, fderiv_const_smul (hf x),
      _root_.smul_apply, partialDeriv]
  rw [← mulVec_smul, kineticMomentum, kineticMomentum, hd]
  congr 1
  module

/-- The upper components `φ` of a stationary solution of energy `E` in a static magnetic field
satisfy `(π² - q σ·B) φ = (E² - M²) φ`, for every mass. -/
theorem sq_kineticMomentum_eq {w : (Fin 3 → ℝ) → (SpinorIndex → ℂ)} (hw : ContDiff ℝ 2 w)
    (ha : Differentiable ℝ a)
    (h : SolvesDirac diracGamma M q (staticPotential a) (stationaryWave E w)) (y : Fin 3 → ℝ) :
    ∑ i, kineticMomentum q a i (kineticMomentum q a i fun z => w z ∘ Sum.inl) y
        - (q : ℂ) • ∑ i, (curl a y i : ℂ) • (pauliSigma i *ᵥ (w y ∘ Sum.inl))
      = ((E ^ 2 - M ^ 2 : ℝ) : ℂ) • (w y ∘ Sum.inl) := by
  have hcomp : ∀ r : Fin 2 → SpinorIndex, ContDiff ℝ 2 fun z => w z ∘ r := fun r =>
    contDiff_pi.2 fun j => contDiff_pi.1 hw (r j)
  have h1 := (solvesDirac_stationaryWave_iff (hw.differentiable two_ne_zero)).1 h
  have h2 : sigmaPi q a (sigmaPi q a fun z => w z ∘ Sum.inl) y
      = (((E + M) * (E - M) : ℝ) : ℂ) • (w y ∘ Sum.inl) := by
    have h3 : (sigmaPi q a fun z => w z ∘ Sum.inl)
        = fun z => ((E + M : ℝ) : ℂ) • (w z ∘ Sum.inr) := funext fun z => (h1 z).2
    rw [h3, sigmaPi_const_smul ((hcomp Sum.inr).differentiable two_ne_zero), (h1 y).1, smul_smul,
      ← ofReal_mul]
  rw [← sigmaPi_sigmaPi ha (hcomp Sum.inl), h2]
  congr 2
  ring

/-- **Pauli's equation with `g = 2`**: the upper components `φ` of a stationary solution of energy
`E` in a static magnetic field satisfy
`(1/2M)(π² - q σ·B) φ = ((E² - M²)/2M) φ`. It has this meaning for a mass `M ≠ 0`. -/
theorem pauli_equation {w : (Fin 3 → ℝ) → (SpinorIndex → ℂ)} (hw : ContDiff ℝ 2 w)
    (ha : Differentiable ℝ a)
    (h : SolvesDirac diracGamma M q (staticPotential a) (stationaryWave E w)) (y : Fin 3 → ℝ) :
    ((2 * M : ℝ) : ℂ)⁻¹ •
        (∑ i, kineticMomentum q a i (kineticMomentum q a i fun z => w z ∘ Sum.inl) y
          - (q : ℂ) • ∑ i, (curl a y i : ℂ) • (pauliSigma i *ᵥ (w y ∘ Sum.inl)))
      = (((E ^ 2 - M ^ 2) / (2 * M) : ℝ) : ℂ) • (w y ∘ Sum.inl) := by
  rw [sq_kineticMomentum_eq hw ha h, smul_smul, ← ofReal_inv, ← ofReal_mul,
    ← div_eq_inv_mul]

/-- **Conversely**, for `E ≠ -M` a solution `φ` of Pauli's equation, completed by the lower
components `χ = σ·π φ / (E + M)`, gives a stationary solution of the Dirac equation. -/
theorem solvesDirac_of_pauli {φ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} (hφ : ContDiff ℝ 2 φ)
    (ha : Differentiable ℝ a) (hE : E + M ≠ 0)
    (h : ∀ y, ∑ i, kineticMomentum q a i (kineticMomentum q a i φ) y
        - (q : ℂ) • ∑ i, (curl a y i : ℂ) • (pauliSigma i *ᵥ φ y)
      = ((E ^ 2 - M ^ 2 : ℝ) : ℂ) • φ y) :
    SolvesDirac diracGamma M q (staticPotential a) (stationaryWave E fun y =>
      Sum.elim (φ y) (((E + M : ℝ) : ℂ)⁻¹ • sigmaPi q a φ y)) := by
  have hσ : Differentiable ℝ (sigmaPi q a φ) := by
    intro x
    exact DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_mulVec_const _ (differentiable_kineticMomentum ha hφ i x)
  have hc : ((E + M : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hE
  have hw : Differentiable ℝ fun y =>
      (Sum.elim (φ y) (((E + M : ℝ) : ℂ)⁻¹ • sigmaPi q a φ y) : SpinorIndex → ℂ) := by
    refine differentiable_pi.2 fun b => ?_
    rcases b with b | b
    · exact differentiable_pi.1 (hφ.differentiable two_ne_zero) b
    · exact differentiable_pi.1 (hσ.const_smul (((E + M : ℝ) : ℂ)⁻¹)) b
  refine (solvesDirac_stationaryWave_iff hw).2 fun y => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨?_, (smul_inv_smul₀ hc _).symm⟩
  rw [sigmaPi_const_smul hσ, sigmaPi_sigmaPi ha hφ, h, smul_smul]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ hc, ← ofReal_mul]
  congr 1
  ring

end PhysicsMath.ParticlePhysics.DiracEquation
