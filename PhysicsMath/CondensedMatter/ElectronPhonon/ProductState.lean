module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PhysicsMath.CondensedMatter.ElectronPhonon.Transformation

/-!
# Why Pekar's functional: product states of electron and lattice

For strong coupling one expects the lattice to follow the electron. In a product state
`F(x) = φ(x) χ` of a normalized electron function `φ` and a state `χ` of the vibrations, the energy
for Fröhlich's Hamiltonian (`ħ = m = 1`) is that of the vibrations with the linear coupling
`g_j = v_j ρ̄_j`, `ρ_j = ∫ φ² e^{ik_j·x}`, plus the kinetic energy of the electron. Its lowest value
over `χ` is taken at a coherent vector and is

`½ ∫ |∇φ|² - ∑ v_j² |ρ_j|²/ω_j`,

the electron attracting itself. For the continuum of the optical modes of an ionic crystal the sum
is the Coulomb energy of `Pekar.lean` (that limit is not covered).

## Physical input
Fröhlich's Hamiltonian with finitely many modes (an input). The product ansatz is an approximation:
the value is an upper bound for the ground state energy, not the ground state energy. `φ` is a real
Schwartz function. No new postulate.

## Main definitions
- `densityTransform φ q`: `ρ(q) = ∫ φ² e^{iq·x}`
- `positionProduct φ χ`, `froehlichExpectation k ω v F`: `∫ ∑_n F̄_n (H F)_n`

## Main results
- `froehlichExpectation_positionProduct`
- `isLeast_froehlichExpectation_positionProduct`: **the best product state has the energy
  `½ ∫ |∇φ|² - ∑ v² |ρ|²/ω`**

## Not covered
Complex `φ`, the continuum limit of the modes, how close this is to the ground state energy.

## References
- T. D. Lee, F. E. Low, D. Pines, *The Motion of Slow Electrons in a Polar Crystal*,
  Phys. Rev. 90, 297 (1953)
- H. Fröhlich, *Electrons in lattice fields*, Adv. Phys. 3, 325 (1954)
-/

@[expose] public section

open MeasureTheory SchwartzMap LineDeriv
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  (k : κ → EuclideanSpace ℝ ι) (ω v : κ → ℝ) (φ : 𝓢(EuclideanSpace ℝ ι, ℝ))

/-- `ρ(q) = ∫ φ² e^{iq·x}`, the Fourier transform of the density of the electron. -/
noncomputable def densityTransform (q : EuclideanSpace ℝ ι) : ℂ :=
  ∫ x, ((φ x ^ 2 : ℝ) : ℂ) * Complex.exp ((⟪q, x⟫_ℝ : ℝ) * Complex.I)

/-- The **product state** `F(x) = φ(x) χ`. -/
noncomputable def positionProduct (χ : rapidStates κ) (x : EuclideanSpace ℝ ι) : rapidStates κ :=
  (φ x : ℂ) • χ

/-- The energy `⟨F, H F⟩ = ∫ ∑_n F̄_n(x) (H F)_n(x) dx` of a state of electron and lattice for
Fröhlich's Hamiltonian with `m = 1`. -/
noncomputable def froehlichExpectation (F : EuclideanSpace ℝ ι → rapidStates κ) : ℂ :=
  ∫ x, ∑' n, conj ((F x : lp (fun _ : κ → ℕ => ℂ) 2) n) * froehlichAction k 1 ω v F x n

omit [DecidableEq ι] in
private theorem integrable_mul_schwartz (f g : 𝓢(EuclideanSpace ℝ ι, ℝ)) :
    Integrable fun x => f x * g x :=
  (pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- The second derivative in the direction `e`. -/
private noncomputable def secondDeriv (e : EuclideanSpace ℝ ι) : 𝓢(EuclideanSpace ℝ ι, ℝ) :=
  ∂_{e} (∂_{e} φ : 𝓢(EuclideanSpace ℝ ι, ℝ))

omit [DecidableEq ι] in
private theorem iteratedDeriv_line (x e : EuclideanSpace ℝ ι) (c : ℂ) :
    iteratedDeriv 2 (fun s : ℝ => (φ (x + s • e) : ℂ) * c) 0 = (secondDeriv φ e x : ℂ) * c := by
  have hd : ∀ (f : 𝓢(EuclideanSpace ℝ ι, ℝ)),
      deriv (fun s : ℝ => (f (x + s • e) : ℂ) * c)
        = fun s : ℝ => (∂_{e} f (x + s • e) : ℂ) * c := by
    intro f
    funext s
    have h1 : HasDerivAt (fun r : ℝ => x + r • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    have h2 := (((f.hasFDerivAt (x + s • e)).comp_hasDerivAt s h1).ofReal_comp).mul_const c
    exact h2.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, hd]
  simp only [zero_smul, add_zero, secondDeriv]

/-- The vector `H F (x)` for a product state. -/
private noncomputable def actionVector (χ : rapidStates κ) (x : EuclideanSpace ℝ ι) :
    rapidStates κ :=
  (φ x : ℂ) • (∑ j, (ω j : ℂ) • raiseState j (lowerState j χ)
      + ∑ j, (v j : ℂ) • (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) • lowerState j χ
        + Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I) • raiseState j χ))
    - (2⁻¹ * ∑ i, (secondDeriv φ (EuclideanSpace.single i 1) x : ℂ)) • χ

private theorem froehlichAction_positionProduct (χ : rapidStates κ) (x : EuclideanSpace ℝ ι)
    (n : κ → ℕ) :
    froehlichAction k 1 ω v (positionProduct φ χ) x n
      = (actionVector k ω v φ χ x : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  let ev : rapidStates κ →ₗ[ℂ] ℂ :=
    { toFun := fun χ => (χ : lp (fun _ : κ → ℕ => ℂ) 2) n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ∀ χ : rapidStates κ, (χ : lp (fun _ : κ → ℕ => ℂ) 2) n = ev χ := fun _ => rfl
  have hk : ∀ s : ℝ, ∀ y, ev (positionProduct φ χ y) = (φ y : ℂ) * ev χ := fun _ y => by
    rw [positionProduct, map_smul, smul_eq_mul]
  simp only [froehlichAction, hev, iteratedDeriv_line, actionVector, positionProduct, map_sub,
    map_smul, map_add, map_sum, smul_eq_mul, ← Finset.sum_mul]
  have e1 : ∑ j, (ω j : ℂ) * ((φ x : ℂ) * ev (raiseState j (lowerState j χ)))
      = (φ x : ℂ) * ∑ j, (ω j : ℂ) * ev (raiseState j (lowerState j χ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, (v j : ℂ) * (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * ((φ x : ℂ) * ev (lowerState j χ))
        + Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I) * ((φ x : ℂ) * ev (raiseState j χ)))
      = (φ x : ℂ) * ∑ j, (v j : ℂ) * (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * ev (lowerState j χ)
        + Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I) * ev (raiseState j χ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  push_cast
  ring

/-- `⟨F(x), H F(x)⟩` for a product state. -/
private theorem tsum_positionProduct (χ : rapidStates κ) (x : EuclideanSpace ℝ ι) :
    ∑' n, conj ((positionProduct φ χ x : lp (fun _ : κ → ℕ => ℂ) 2) n)
        * froehlichAction k 1 ω v (positionProduct φ χ) x n
      = ((φ x ^ 2 : ℝ) : ℂ) * (∑ j, ((ω j * ‖lowerState j χ‖ ^ 2 : ℝ) : ℂ))
        + ∑ j, (v j : ℂ) * (((φ x ^ 2 : ℝ) : ℂ)
              * Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) * ⟪χ, lowerState j χ⟫_ℂ
            + conj (((φ x ^ 2 : ℝ) : ℂ) * Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
              * ⟪χ, lowerState j χ⟫_ℂ))
        - ((2⁻¹ * ‖χ‖ ^ 2 : ℝ) : ℂ)
          * ∑ i, ((φ x * secondDeriv φ (EuclideanSpace.single i 1) x : ℝ) : ℂ) := by
  have h1 : ∑' n, conj ((positionProduct φ χ x : lp (fun _ : κ → ℕ => ℂ) 2) n)
        * froehlichAction k 1 ω v (positionProduct φ χ) x n
      = ⟪positionProduct φ χ x, actionVector k ω v φ χ x⟫_ℂ := by
    rw [Submodule.coe_inner, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [froehlichAction_positionProduct, RCLike.inner_apply, mul_comm]
  have hn : ∀ j, ⟪χ, raiseState j (lowerState j χ)⟫_ℂ = ((‖lowerState j χ‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    have h := (numberModes κ).inner_adag_right j χ (lowerState j χ)
    refine h.trans ?_
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  have ha : ∀ j, ⟪χ, raiseState j χ⟫_ℂ = conj ⟪χ, lowerState j χ⟫_ℂ := by
    intro j
    rw [inner_conj_symm]
    exact (numberModes κ).inner_adag_right j χ χ
  have he : ∀ j, conj (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I))
      = Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I) := by
    intro j
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      neg_mul, mul_neg]
  have hχ : ⟪χ, χ⟫_ℂ = ((‖χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  have hl : ∀ (c : ℂ) (a b : rapidStates κ), ⟪c • a, b⟫_ℂ = conj c * ⟪a, b⟫_ℂ := by
    intro c a b
    rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, ← Submodule.coe_inner]
  have hr : ∀ (c : ℂ) (a b : rapidStates κ), ⟪a, c • b⟫_ℂ = c * ⟪a, b⟫_ℂ := by
    intro c a b
    rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_right, ← Submodule.coe_inner]
  rw [h1, positionProduct, actionVector, hl, Complex.conj_ofReal, inner_sub_right,
    hr, hr, inner_add_right, inner_sum, inner_sum, hχ]
  simp only [hr, inner_add_right, hn, ha]
  have eω : ∑ j, ((ω j * ‖lowerState j χ‖ ^ 2 : ℝ) : ℂ)
      = ∑ j, (ω j : ℂ) * ((‖lowerState j χ‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => Complex.ofReal_mul _ _
  have ev : ∑ j, (v j : ℂ) * (((φ x ^ 2 : ℝ) : ℂ)
          * Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) * ⟪χ, lowerState j χ⟫_ℂ
        + conj (((φ x ^ 2 : ℝ) : ℂ) * Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * ⟪χ, lowerState j χ⟫_ℂ))
      = ((φ x ^ 2 : ℝ) : ℂ) * ∑ j, (v j : ℂ) * (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * ⟪χ, lowerState j χ⟫_ℂ
        + Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I) * conj ⟪χ, lowerState j χ⟫_ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, he]
    ring
  have eD : ∑ i, ((φ x * secondDeriv φ (EuclideanSpace.single i 1) x : ℝ) : ℂ)
      = (φ x : ℂ) * ∑ i, (secondDeriv φ (EuclideanSpace.single i 1) x : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_mul _ _
  rw [eω, ev, eD]
  push_cast
  ring

omit [DecidableEq ι] in
private theorem integrable_density_mul_exp (q : EuclideanSpace ℝ ι) :
    Integrable fun x => ((φ x ^ 2 : ℝ) : ℂ) * Complex.exp ((⟪q, x⟫_ℝ : ℝ) * Complex.I) := by
  have h : Integrable fun x => φ x ^ 2 := by
    simpa only [sq] using integrable_mul_schwartz φ φ
  exact h.ofReal.mul_bdd (c := 1) (by fun_prop)
    (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)

omit [DecidableEq ι] in
/-- Integration by parts: `-∫ φ ∂²φ = ∫ (∂φ)²`. -/
private theorem integral_mul_lineDeriv_lineDeriv (e : EuclideanSpace ℝ ι) :
    ∫ x, φ x * secondDeriv φ e x = -∫ x, (fderiv ℝ φ x e) ^ 2 := by
  simp only [sq, secondDeriv]
  exact integral_mul_lineDerivOp_right_eq_neg_left φ (∂_{e} φ : 𝓢(EuclideanSpace ℝ ι, ℝ)) e

/-- **The energy of a product state**: the kinetic energy of the electron and the energy of the
vibrations with the linear coupling `g_j = v_j ρ̄_j`. -/
theorem froehlichExpectation_positionProduct (hφ : ∫ x, φ x ^ 2 = 1) (χ : rapidStates κ) :
    froehlichExpectation k ω v (positionProduct φ χ)
      = ((2⁻¹ * (∑ i, ∫ x, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) * ‖χ‖ ^ 2 : ℝ) : ℂ)
        + ⟪χ, (numberModes κ).linearHamiltonian ω
            (fun j => (v j : ℂ) * conj (densityTransform φ (k j))) χ⟫_ℂ := by
  have hsq : Integrable fun x => ((φ x ^ 2 : ℝ) : ℂ) := by
    have h : Integrable fun x => φ x ^ 2 := by
      simpa only [sq] using integrable_mul_schwartz φ φ
    exact h.ofReal
  set c : κ → ℂ := fun j => ⟪χ, lowerState j χ⟫_ℂ with hc
  set f : κ → EuclideanSpace ℝ ι → ℂ := fun j x =>
    ((φ x ^ 2 : ℝ) : ℂ) * Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) * c j with hf
  have hfi : ∀ j, Integrable (f j) := fun j => (integrable_density_mul_exp φ (k j)).mul_const _
  have hfc : ∀ j, Integrable fun x => conj (f j x) := fun j =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hfi j)
  have hfj : ∀ j, ∫ x, f j x = densityTransform φ (k j) * c j := fun j => by
    simp only [hf, densityTransform]
    exact integral_mul_const _ _
  have hI1 : Integrable fun x => ((φ x ^ 2 : ℝ) : ℂ)
      * ∑ j, ((ω j * ‖lowerState j χ‖ ^ 2 : ℝ) : ℂ) := hsq.mul_const _
  have hI2 : ∀ j, Integrable fun x => (v j : ℂ) * (f j x + conj (f j x)) := fun j =>
    ((hfi j).add (hfc j)).const_mul _
  have hI3 : ∀ i : ι, Integrable fun x =>
      ((φ x * secondDeriv φ (EuclideanSpace.single i 1) x : ℝ) : ℂ) := fun i =>
    (integrable_mul_schwartz _ _).ofReal
  have hI2s : Integrable fun x => ∑ j, (v j : ℂ) * (f j x + conj (f j x)) :=
    integrable_finsetSum _ fun j _ => hI2 j
  have hI12 : Integrable fun x => ((φ x ^ 2 : ℝ) : ℂ)
        * (∑ j, ((ω j * ‖lowerState j χ‖ ^ 2 : ℝ) : ℂ))
      + ∑ j, (v j : ℂ) * (f j x + conj (f j x)) := hI1.add hI2s
  have hI3s := (integrable_finsetSum Finset.univ fun i _ => hI3 i).const_mul
    (((2⁻¹ * ‖χ‖ ^ 2 : ℝ)) : ℂ)
  have hmain : froehlichExpectation k ω v (positionProduct φ χ)
      = (∑ j, ((ω j * ‖lowerState j χ‖ ^ 2 : ℝ) : ℂ))
        + ∑ j, (v j : ℂ) * (densityTransform φ (k j) * c j
          + conj (densityTransform φ (k j) * c j))
        - ((2⁻¹ * ‖χ‖ ^ 2 : ℝ) : ℂ) * ∑ i, ((-∫ x,
            (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 : ℝ) : ℂ) := by
    rw [froehlichExpectation]
    simp only [tsum_positionProduct]
    rw [integral_sub hI12 hI3s, integral_add hI1 hI2s, integral_mul_const, integral_complex_ofReal,
      hφ, Complex.ofReal_one, one_mul, integral_finsetSum _ fun j _ => hI2 j, integral_const_mul,
      integral_finsetSum _ fun i _ => hI3 i]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_add (hfi j) (hfc j), integral_conj, hfj]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_complex_ofReal, integral_mul_lineDeriv_lineDeriv]
  rw [hmain, BosonModes.inner_linearHamiltonian]
  have h2 : ∑ j, (v j : ℂ) * (densityTransform φ (k j) * c j
        + conj (densityTransform φ (k j) * c j))
      = ((2 * ∑ j, (conj ((v j : ℂ) * conj (densityTransform φ (k j))) * c j).re : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← map_mul, mul_assoc (v j : ℂ),
      Complex.re_ofReal_mul, Complex.add_conj]
    push_cast
    ring
  have ha : (numberModes κ).a = lowerState := rfl
  rw [h2, ha]
  simp only [Complex.ofReal_neg, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  push_cast
  ring

/-- **The best product state** has the energy `½ ∫ |∇φ|² - ∑ v² |ρ|²/ω`: the infimum over the
states of the vibrations is attained, at a coherent vector. -/
theorem isLeast_froehlichExpectation_positionProduct (hω : ∀ j, 0 < ω j) (hφ : ∫ x, φ x ^ 2 = 1) :
    IsLeast ((fun χ => (froehlichExpectation k ω v (positionProduct φ χ)).re) '' {χ | ‖χ‖ = 1})
      (2⁻¹ * (∑ i, ∫ x, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
        - ∑ j, v j ^ 2 * ‖densityTransform φ (k j)‖ ^ 2 / ω j) := by
  set g : κ → ℂ := fun j => (v j : ℂ) * conj (densityTransform φ (k j)) with hg
  set T : ℝ := 2⁻¹ * (∑ i, ∫ x, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) with hT
  have hr : relaxationEnergy ω g = ∑ j, v j ^ 2 * ‖densityTransform φ (k j)‖ ^ 2 / ω j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, norm_mul, Complex.norm_real, RCLike.norm_conj, mul_pow, Real.norm_eq_abs, sq_abs]
  have he : ∀ χ : rapidStates κ, ‖χ‖ = 1 →
      (froehlichExpectation k ω v (positionProduct φ χ)).re
        = T + (⟪χ, (numberModes κ).linearHamiltonian ω g χ⟫_ℂ).re := by
    intro χ hχ
    rw [froehlichExpectation_positionProduct k ω v φ hφ, ← hT, ← hg, hχ, one_pow, mul_one,
      Complex.add_re, Complex.ofReal_re]
  have hmin := isLeast_linearHamiltonian hω g
  rw [← hr, sub_eq_add_neg]
  constructor
  · obtain ⟨χ, hχ, hv⟩ := hmin.1
    have hv' : (⟪χ, (numberModes κ).linearHamiltonian ω g χ⟫_ℂ).re = -relaxationEnergy ω g := hv
    exact ⟨χ, hχ, (he χ hχ).trans (by rw [hv'])⟩
  · rintro _ ⟨χ, hχ, rfl⟩
    refine le_of_le_of_eq (add_le_add_right (hmin.2 ⟨χ, hχ, rfl⟩) T) (he χ hχ).symm

end PhysicsMath.CondensedMatter.ElectronPhonon
