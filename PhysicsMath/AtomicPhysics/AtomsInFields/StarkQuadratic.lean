module

public import PhysicsMath.AtomicPhysics.AtomsInFields.HydrogenStates
public import PhysicsMath.QuantumMechanics.Hydrogen.GroundState

/-!
# The quadratic Stark effect of the ground state of hydrogen

In atomic units the atom in a field `F` along `z` is `H + F z`. With the normalized ground state
`ψ₁ = e^{-r}/√π`, `E₁ = -1/2`, the equation of first-order perturbation theory
`(H - E₁) ψ' = -z ψ₁` is solved by `ψ' = -(1 + r/2) z ψ₁` (Dalgarno and Lewis), so that the
second-order coefficient is `⟨ψ₁, z ψ'⟩ = -9/4`: the polarizability is `9/2`, in units with
`a₀` it is `(9/2) a₀³`. The equation of second order has a solution too, and
`ψ₁ + F ψ' + F² ψ''` is an approximate eigenvector with the energy `-1/2 - (9/4) F²` up to a
residual of the order `F³`.

## Physical assumptions
The hydrogen atom in atomic units (`atomicHydrogen`) and the perturbation `F z` of a constant
electric field are inputs that describe the system; the nucleus is at rest and the spin is left out.

The statements are about the equations of perturbation theory and about an approximate
eigenvector. `H + F z` has no eigenvalue near `E₁` for `F ≠ 0` (the atom is ionized by the field);
this is not proved here, and no statement about eigenvalues or resonances is made.

## Main definitions
- `starkZero`, `starkFirst`, `starkSecond`: `ψ₁`, `ψ'`, `ψ''`

## Main results
- `hamiltonian_starkFirst`, `eq_starkFirst`: **`ψ'` is the only solution of the first-order
  equation that is orthogonal to `ψ₁`**
- `inner_starkZero_zStarkFirst`: **`⟨ψ₁, z ψ'⟩ = -9/4`**
- `hamiltonian_starkSecond`: the second-order equation
- `norm_stark_residual_le`: **the residual is of the order `F³`**

## Not covered
The higher orders of the series (which diverges), resonances and the ionization rate, excited
states.

## References
- P. S. Epstein, *The Stark Effect from the Point of View of Schroedinger's Quantum Theory*,
  Phys. Rev. **28**, 695 (1926)
- A. Dalgarno, J. T. Lewis, *The exact calculation of long-range forces between atoms by
  perturbation theory*, Proc. R. Soc. Lond. A **233**, 70 (1955)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §76, §77
-/

@[expose] public section

open MeasureTheory MvPolynomial Set Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace PhysicsMath.AtomicPhysics.AtomsInFields

open Mathematics QuantumMechanics QuantumMechanics.Hydrogen

/-! ### The states of perturbation theory -/

/-- `1/√π`. -/
noncomputable def groundNorm : ℝ := (√π)⁻¹

private theorem sq_groundNorm : groundNorm ^ 2 = π⁻¹ := by
  rw [groundNorm, inv_pow, Real.sq_sqrt Real.pi_pos.le]

/-- The solid harmonic `z² - r²/3` of degree `2`. -/
noncomputable def quadrupole : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 ^ 2 - MvPolynomial.C (1 / 3) * radiusSqPoly

theorem polyFun_quadrupole (x : ℝ³) :
    polyFun quadrupole x = (x 2 : ℂ) ^ 2 - (‖x‖ : ℂ) ^ 2 / 3 := by
  have h := polyFun_radiusSqPoly x
  simp only [polyFun] at h
  rw [quadrupole, polyFun, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, h]
  push_cast
  ring

theorem isSolidHarmonic_quadrupole : IsSolidHarmonic 2 quadrupole := by
  have hr : radiusSqPoly.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).pow 2
  refine ⟨((isHomogeneous_X ℂ 2).pow 2).sub (hr.C_mul _), ?_⟩
  have h : ∀ j : Fin 3, pderiv j (pderiv j quadrupole)
      = (if j = 2 then 2 else 0) - MvPolynomial.C (1 / 3) * 2 := fun j => by
    simp only [quadrupole, radiusSqPoly, Fin.sum_univ_three, map_sub, map_add, sq, pderiv_mul,
      pderiv_X]
    fin_cases j <;> simp [one_add_one_eq_two]
  have h6 : (MvPolynomial.C (1 / 3) : MvPolynomial (Fin 3) ℂ) * 6 = 2 := by
    rw [← map_ofNat MvPolynomial.C 6, ← map_ofNat MvPolynomial.C 2, ← map_mul]
    norm_num
  rw [Fin.sum_univ_three, h, h, h, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]
  linear_combination -h6

/-- The normalized **ground state** `ψ₁ = e^{-r}/√π`. -/
noncomputable def starkZero : L²(ℝ³) :=
  (groundNorm : ℂ) • expState isSolidHarmonic_one.isHomogeneous 1

/-- The **first-order correction** `ψ' = -(1 + r/2) z ψ₁`. -/
noncomputable def starkFirst : L²(ℝ³) :=
  (-groundNorm : ℂ) • expState (isSolidHarmonic_X 2).isHomogeneous
    (1 + Polynomial.C (1 / 2) * Polynomial.X)

/-- The radial polynomial of the `l = 2` part of `ψ''`. -/
noncomputable def secondPolyTwo : ℝ[X] :=
  Polynomial.C (15 / 16) + Polynomial.C (5 / 8) * Polynomial.X
    + Polynomial.C (1 / 8) * Polynomial.X ^ 2

/-- The radial polynomial of the `l = 0` part of `ψ''`. -/
noncomputable def secondPolyZero : ℝ[X] :=
  Polynomial.C (3 / 4) * Polynomial.X ^ 2 + Polynomial.C (1 / 4) * Polynomial.X ^ 3
    + Polynomial.C (1 / 24) * Polynomial.X ^ 4

/-- The **second-order correction** `ψ''`, a sum of a part with `l = 2` and one with `l = 0`. -/
noncomputable def starkSecond : L²(ℝ³) :=
  (groundNorm : ℂ) • (expState isSolidHarmonic_quadrupole.isHomogeneous secondPolyTwo
    + expState isSolidHarmonic_one.isHomogeneous secondPolyZero)

/-- `z ψ₁`. -/
noncomputable def zStarkZero : L²(ℝ³) :=
  (groundNorm : ℂ) • expState (isSolidHarmonic_X 2).isHomogeneous 1

/-- `z ψ'`. -/
noncomputable def zStarkFirst : L²(ℝ³) :=
  (-groundNorm : ℂ) • expState ((isHomogeneous_X ℂ (2 : Fin 3)).pow 2)
    (1 + Polynomial.C (1 / 2) * Polynomial.X)

/-- `z ψ''`. -/
noncomputable def zStarkSecond : L²(ℝ³) :=
  (groundNorm : ℂ) •
    (expState ((isHomogeneous_X ℂ (2 : Fin 3)).mul isSolidHarmonic_quadrupole.isHomogeneous)
        secondPolyTwo
      + expState (isHomogeneous_X ℂ (2 : Fin 3)) secondPolyZero)

/-- The representatives of `ψ₁`, `ψ'`, `ψ''` multiplied by `z` are those of `zStarkZero`,
`zStarkFirst`, `zStarkSecond`. -/
theorem zStark_ae :
    (zStarkZero =ᵐ[volume] fun x => (x 2 : ℂ) * starkZero x) ∧
    (zStarkFirst =ᵐ[volume] fun x => (x 2 : ℂ) * starkFirst x) ∧
    (zStarkSecond =ᵐ[volume] fun x => (x 2 : ℂ) * starkSecond x) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (groundNorm : ℂ)
        (expState (isSolidHarmonic_X 2).isHomogeneous 1),
      Lp.coeFn_smul (groundNorm : ℂ) (expState isSolidHarmonic_one.isHomogeneous 1),
      expState_ae (isSolidHarmonic_X 2).isHomogeneous 1,
      expState_ae isSolidHarmonic_one.isHomogeneous 1] with x h1 h2 h3 h4
    rw [zStarkZero, starkZero, h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4]
    simp only [radialFun, polyFun_X, polyFun_one, smul_eq_mul]
    ring
  · set q : ℝ[X] := 1 + Polynomial.C (1 / 2) * Polynomial.X
    filter_upwards [Lp.coeFn_smul (-groundNorm : ℂ)
        (expState ((isHomogeneous_X ℂ (2 : Fin 3)).pow 2) q),
      Lp.coeFn_smul (-groundNorm : ℂ) (expState (isSolidHarmonic_X 2).isHomogeneous q),
      expState_ae ((isHomogeneous_X ℂ (2 : Fin 3)).pow 2) q,
      expState_ae (isSolidHarmonic_X 2).isHomogeneous q] with x h1 h2 h3 h4
    rw [zStarkFirst, starkFirst, h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4]
    simp only [radialFun, polyFun, map_pow, MvPolynomial.eval_X, smul_eq_mul]
    ring
  · have h2 := (isHomogeneous_X ℂ (2 : Fin 3)).mul isSolidHarmonic_quadrupole.isHomogeneous
    filter_upwards [Lp.coeFn_smul (groundNorm : ℂ)
        (expState h2 secondPolyTwo + expState (isHomogeneous_X ℂ (2 : Fin 3)) secondPolyZero),
      Lp.coeFn_add (expState h2 secondPolyTwo)
        (expState (isHomogeneous_X ℂ (2 : Fin 3)) secondPolyZero),
      Lp.coeFn_smul (groundNorm : ℂ)
        (expState isSolidHarmonic_quadrupole.isHomogeneous secondPolyTwo
          + expState isSolidHarmonic_one.isHomogeneous secondPolyZero),
      Lp.coeFn_add (expState isSolidHarmonic_quadrupole.isHomogeneous secondPolyTwo)
        (expState isSolidHarmonic_one.isHomogeneous secondPolyZero),
      expState_ae h2 secondPolyTwo,
      expState_ae (isHomogeneous_X ℂ (2 : Fin 3)) secondPolyZero,
      expState_ae isSolidHarmonic_quadrupole.isHomogeneous secondPolyTwo,
      expState_ae isSolidHarmonic_one.isHomogeneous secondPolyZero]
      with x e1 e2 e3 e4 e5 e6 e7 e8
    rw [zStarkSecond, starkSecond, e1, e3, Pi.smul_apply, Pi.smul_apply, e2, e4, Pi.add_apply,
      Pi.add_apply, e5, e6, e7, e8]
    simp only [radialFun, polyFun, map_mul, map_one, MvPolynomial.eval_X, smul_eq_mul]
    ring

/-! ### The equations of perturbation theory -/

private theorem smul_hamiltonian {φ : L²(ℝ³)} (c : ℂ)
    (hd : φ ∈ atomicHydrogen.hamiltonian.1.domain) :
    atomicHydrogen.hamiltonian.1 ⟨c • φ, Submodule.smul_mem _ c hd⟩
      = c • atomicHydrogen.hamiltonian.1 ⟨φ, hd⟩ :=
  atomicHydrogen.hamiltonian.1.map_smul c ⟨φ, hd⟩

/-- **The ground state**: `H ψ₁ = -ψ₁/2`. -/
theorem hamiltonian_starkZero :
    ∃ h : starkZero ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, h⟩ = (-(1 / 2) : ℂ) • starkZero := by
  obtain ⟨hd, e⟩ := hamiltonian_expState isSolidHarmonic_one 1 0 (fun r _ => by simp)
  have h0 : expState isSolidHarmonic_one.isHomogeneous 0 = 0 := by
    refine Lp.ext ?_
    filter_upwards [expState_ae isSolidHarmonic_one.isHomogeneous 0, Lp.coeFn_zero ℂ 2 volume]
      with x h1 h2
    rw [h1, h2]
    simp [radialFun, expRadial]
  rw [h0, sub_eq_zero] at e
  refine ⟨Submodule.smul_mem _ _ hd, ?_⟩
  refine (smul_hamiltonian _ hd).trans ?_
  rw [e, starkZero, smul_comm]

/-- **The first-order equation** `(H - E₁) ψ' = -z ψ₁`. -/
theorem hamiltonian_starkFirst :
    ∃ h : starkFirst ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, h⟩ - (-(1 / 2) : ℂ) • starkFirst = -zStarkZero := by
  obtain ⟨hd, e⟩ := hamiltonian_expState (isSolidHarmonic_X 2)
    (1 + Polynomial.C (1 / 2) * Polynomial.X) 1 fun r hr => by
      have := hr.ne'
      simp only [derivative_add, derivative_one, derivative_C_mul, derivative_X, zero_add,
        mul_one, derivative_C, Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X]
      push_cast
      field_simp
      ring
  refine ⟨Submodule.smul_mem _ _ hd, ?_⟩
  refine (congrArg (· - (-(1 / 2) : ℂ) • starkFirst) (smul_hamiltonian _ hd)).trans ?_
  rw [starkFirst, smul_comm (-(1 / 2) : ℂ), ← smul_sub, e, zStarkZero, neg_smul]

/-- **The second-order equation** `(H - E₁) ψ'' = -z ψ' - (9/4) ψ₁`. -/
theorem hamiltonian_starkSecond :
    ∃ h : starkSecond ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, h⟩ - (-(1 / 2) : ℂ) • starkSecond
        = -zStarkFirst - (9 / 4 : ℂ) • starkZero := by
  obtain ⟨hd2, e2⟩ := hamiltonian_expState isSolidHarmonic_quadrupole secondPolyTwo
    (1 + Polynomial.C (1 / 2) * Polynomial.X) fun r hr => by
      have := hr.ne'
      simp only [secondPolyTwo, derivative_add, derivative_C, derivative_X, derivative_X_pow,
        derivative_mul, zero_add, mul_one, zero_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
      push_cast
      field_simp
      ring
  obtain ⟨hd0, e0⟩ := hamiltonian_expState isSolidHarmonic_one secondPolyZero
    (Polynomial.C (1 / 3) * Polynomial.X ^ 2 + Polynomial.C (1 / 6) * Polynomial.X ^ 3
      - Polynomial.C (9 / 4)) fun r hr => by
      have := hr.ne'
      simp only [secondPolyZero, derivative_add, derivative_C, derivative_X_pow, derivative_mul,
        zero_add, zero_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub]
      push_cast
      field_simp
      ring
  have hd := Submodule.add_mem _ hd2 hd0
  refine ⟨Submodule.smul_mem _ _ hd, ?_⟩
  have hadd : atomicHydrogen.hamiltonian.1 ⟨_, hd⟩
      = atomicHydrogen.hamiltonian.1 ⟨_, hd2⟩ + atomicHydrogen.hamiltonian.1 ⟨_, hd0⟩ :=
    atomicHydrogen.hamiltonian.1.map_add ⟨_, hd2⟩ ⟨_, hd0⟩
  refine (congrArg (· - (-(1 / 2) : ℂ) • starkSecond) (smul_hamiltonian _ hd)).trans ?_
  rw [starkSecond, smul_comm (-(1 / 2) : ℂ), ← smul_sub, hadd, smul_add (-(1 / 2) : ℂ),
    add_sub_add_comm, e2, e0, zStarkFirst, starkZero, neg_smul, neg_neg, smul_comm (9 / 4 : ℂ),
    ← smul_sub]
  congr 1
  refine Lp.ext ?_
  set q : ℝ[X] := 1 + Polynomial.C (1 / 2) * Polynomial.X with hq
  set s : ℝ[X] := Polynomial.C (1 / 3) * Polynomial.X ^ 2 + Polynomial.C (1 / 6) * Polynomial.X ^ 3
    - Polynomial.C (9 / 4) with hs
  have h2 := (isHomogeneous_X ℂ (2 : Fin 3)).pow 2
  filter_upwards [Lp.coeFn_add (expState isSolidHarmonic_quadrupole.isHomogeneous q)
      (expState isSolidHarmonic_one.isHomogeneous s),
    Lp.coeFn_sub (expState h2 q) ((9 / 4 : ℂ) • expState isSolidHarmonic_one.isHomogeneous 1),
    Lp.coeFn_smul (9 / 4 : ℂ) (expState isSolidHarmonic_one.isHomogeneous 1),
    expState_ae isSolidHarmonic_quadrupole.isHomogeneous q,
    expState_ae isSolidHarmonic_one.isHomogeneous s, expState_ae h2 q,
    expState_ae isSolidHarmonic_one.isHomogeneous 1] with x e1 e3 e4 e5 e6 e7 e8
  rw [e1, e3, Pi.add_apply, Pi.sub_apply, e4, Pi.smul_apply, e5, e6, e7, e8]
  simp only [radialFun, polyFun_quadrupole, polyFun_one, smul_eq_mul]
  simp only [polyFun, map_pow, MvPolynomial.eval_X, expRadial, hq, hs, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  ring

/-! ### Uniqueness, the polarizability and the residual -/

private theorem groundState_eq :
    atomicHydrogen.groundState atomicHydrogen_coupling_pos
      = expState isSolidHarmonic_one.isHomogeneous 1 := by
  have ha : atomicHydrogen.bohrRadius = 1 := by
    simp [HydrogenAtom.bohrRadius, atomicHydrogen,
      QuantumMechanics.ManyElectrons.oneElectronAtom]
  refine Lp.ext ?_
  filter_upwards [atomicHydrogen.groundState_ae atomicHydrogen_coupling_pos,
    expState_ae isSolidHarmonic_one.isHomogeneous 1] with x h1 h2
  rw [h1, h2, radialFun, polyFun_one, expRadial, ha]
  simp

/-- `‖ψ₁‖ = 1`. -/
theorem norm_starkZero : ‖starkZero‖ = 1 := by
  have h : ⟪starkZero, starkZero⟫_ℂ = 1 := by
    set f : ℝ → ℝ := fun r => groundNorm ^ 2 * Real.exp (-2 * r) with hf
    have e : ∀ x : ℝ³, (groundNorm : ℂ) * ((groundNorm : ℂ)
        * (conj (radialFun 1 (expRadial 1) x) * radialFun 1 (expRadial 1) x))
          = ((f ‖x‖ : ℝ) : ℂ) := by
      intro x
      have he : Real.exp (-2 * ‖x‖) = Real.exp (-1 * ‖x‖) * Real.exp (-1 * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [radialFun, polyFun_one, expRadial, Polynomial.eval_one, one_mul,
        Complex.conj_ofReal,
        hf, he]
      push_cast
      ring
    rw [starkZero, inner_smul_left, inner_smul_right, inner_expState, Complex.conj_ofReal,
      ← integral_const_mul, ← integral_const_mul]
    simp only [e]
    rw [integral_complex_ofReal, integral_radial]
    have h : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r = groundNorm ^ 2 * (1 / 4) := by
      have e' : ∀ r, r ^ 2 * f r = groundNorm ^ 2 * (r ^ 2 * Real.exp (-2 * r)) :=
        fun r => by rw [hf]; ring
      simp only [e']
      rw [integral_const_mul, integral_pow_exp two_pos]
      norm_num [Nat.factorial]
    have : 4 * π * (groundNorm ^ 2 * (1 / 4)) = 1 := by
      rw [sq_groundNorm]
      field_simp
    rw [h, this, Complex.ofReal_one]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, RCLike.one_re, Real.sqrt_one]

/-- `ψ'` is orthogonal to `ψ₁`: it is odd. -/
theorem inner_starkZero_starkFirst : ⟪starkZero, starkFirst⟫_ℂ = 0 := by
  set q : ℝ[X] := 1 + Polynomial.C (1 / 2) * Polynomial.X with hq
  have h : ⟪expState isSolidHarmonic_one.isHomogeneous 1,
      expState (isSolidHarmonic_X 2).isHomogeneous q⟫_ℂ = 0 := by
    rw [inner_expState]
    have e : ∀ x : ℝ³, conj (radialFun 1 (expRadial 1) x) * radialFun (MvPolynomial.X 2)
        (expRadial q) x = (conj (polyFun 1 x) * polyFun (MvPolynomial.X 2) x)
          * ((expRadial 1 ‖x‖ : ℂ) * expRadial q ‖x‖) := fun x => by
      simp only [radialFun, map_mul, Complex.conj_ofReal]
      ring
    simp only [e]
    refine integral_mul_radial_eq_zero
      (F := fun x => conj (polyFun 1 x) * polyFun (MvPolynomial.X 2) x) (m := 1)
      (fun r n _ _ => ?_)
      (integral_sphere_conj_mul_eq_zero isSolidHarmonic_one (isSolidHarmonic_X 2) zero_ne_one)
      fun r => (expRadial 1 r : ℂ) * expRadial q r
    simp only [polyFun_one, polyFun_X, PiLp.smul_apply, smul_eq_mul, map_one]
    push_cast
    ring
  rw [starkZero, starkFirst, inner_smul_left, inner_smul_right, ← hq, h, mul_zero, mul_zero]

/-- **`ψ'` is the only solution of the first-order equation that is orthogonal to `ψ₁`.** -/
theorem eq_starkFirst (φ : atomicHydrogen.hamiltonian.1.domain)
    (hφ : atomicHydrogen.hamiltonian.1 φ - (-(1 / 2) : ℂ) • (φ : L²(ℝ³)) = -zStarkZero)
    (horth : ⟪starkZero, (φ : L²(ℝ³))⟫_ℂ = 0) : (φ : L²(ℝ³)) = starkFirst := by
  obtain ⟨hd, e⟩ := hamiltonian_starkFirst
  set χ := φ - ⟨starkFirst, hd⟩ with hχ
  have hH : atomicHydrogen.hamiltonian.1 χ
      = (atomicHydrogen.groundStateEnergy : ℂ) • (χ : L²(ℝ³)) := by
    have hE : (atomicHydrogen.groundStateEnergy : ℂ) = -(1 / 2) := by
      rw [atomicHydrogen,
        QuantumMechanics.ManyElectrons.groundStateEnergy_oneElectronAtom]
      push_cast
      ring
    have hc : (χ : L²(ℝ³)) = (φ : L²(ℝ³)) - starkFirst := rfl
    rw [hE, hχ, LinearPMap.map_sub, ← hχ, hc, smul_sub, ← sub_eq_zero]
    rw [show ∀ a b c d : L²(ℝ³), a - b - (c - d) = (a - c) - (b - d) from
      fun a b c d => by abel, hφ, e, sub_self]
  obtain ⟨a, ha⟩ := atomicHydrogen.eq_smul_groundState atomicHydrogen_coupling_pos χ hH
  have h1 : ⟪starkZero, (χ : L²(ℝ³))⟫_ℂ = 0 := by
    have hc : (χ : L²(ℝ³)) = (φ : L²(ℝ³)) - starkFirst := rfl
    rw [hc, inner_sub_right, horth, inner_starkZero_starkFirst, sub_zero]
  have hg : (χ : L²(ℝ³)) = (a * (groundNorm : ℂ)⁻¹) • starkZero := by
    have hn : (groundNorm : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, groundNorm, inv_eq_zero,
        Real.sqrt_eq_zero Real.pi_pos.le]
      exact Real.pi_ne_zero
    rw [ha, groundState_eq, starkZero, smul_smul, inv_mul_cancel_right₀ hn]
  rw [hg, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_starkZero] at h1
  simp only [map_one, one_pow, mul_one] at h1
  rw [h1, zero_smul] at hg
  have hc : (χ : L²(ℝ³)) = (φ : L²(ℝ³)) - starkFirst := rfl
  exact sub_eq_zero.mp (hc.symm.trans hg)

/-- **The polarizability of hydrogen**: the second-order coefficient of the energy is
`⟨ψ₁, z ψ'⟩ = -9/4`, so `E = -1/2 - (9/2) F²/2`: the polarizability is `9/2` (in units with
dimensions `(9/2) a₀³`). -/
theorem inner_starkZero_zStarkFirst : ⟪starkZero, zStarkFirst⟫_ℂ = -(9 / 4) := by
  set q : ℝ[X] := 1 + Polynomial.C (1 / 2) * Polynomial.X with hq
  set f : ℝ → ℝ := fun r => (1 + r / 2) * Real.exp (-2 * r) with hf
  have e : ∀ x : ℝ³, conj (radialFun 1 (expRadial 1) x)
      * radialFun (MvPolynomial.X 2 ^ 2) (expRadial q) x = ((x 2 * x 2 * f ‖x‖ : ℝ) : ℂ) := by
    intro x
    have he : Real.exp (-2 * ‖x‖) = Real.exp (-1 * ‖x‖) * Real.exp (-1 * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [radialFun, polyFun_one, expRadial, Polynomial.eval_one, one_mul,
      Complex.conj_ofReal, hf, he]
    simp only [polyFun, map_pow, MvPolynomial.eval_X, hq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    ring
  have hi : Integrable fun x : ℝ³ => x 2 * x 2 * f ‖x‖ := by
    have h0 := integrable_coord_mul_coord 2 2 two_pos 0
    have h1 := integrable_coord_mul_coord 2 2 two_pos 1
    refine (h0.add (h1.const_mul (1 / 2))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hf]
    ring
  have hr : ∫ r in Ioi (0 : ℝ), r ^ 4 * f r = 27 / 16 := by
    have e' : ∀ r : ℝ, r ^ 4 * f r = r ^ 4 * Real.exp (-2 * r)
        + (1 / 2) * (r ^ 5 * Real.exp (-2 * r)) := fun r => by rw [hf]; ring
    simp only [e']
    rw [integral_add (integrable_pow_exp two_pos 4) ((integrable_pow_exp two_pos 5).const_mul _),
      integral_const_mul, integral_pow_exp two_pos, integral_pow_exp two_pos]
    norm_num [Nat.factorial]
  rw [starkZero, zStarkFirst, inner_smul_left, inner_smul_right, inner_expState,
    Complex.conj_ofReal, ← hq]
  simp only [e]
  rw [integral_complex_ofReal, integral_coord_sq_radial 2 2 hi, ite_eq_left rfl, hr]
  have : groundNorm * (-groundNorm * (4 * π / 3 * (27 / 16))) = -(9 / 4) := by
    have h := sq_groundNorm
    have hπ := Real.pi_ne_zero
    calc groundNorm * (-groundNorm * (4 * π / 3 * (27 / 16)))
        = -(groundNorm ^ 2 * (π * (9 / 4))) := by ring
      _ = -(9 / 4) := by rw [h, inv_mul_cancel_left₀ hπ]
  have h := congrArg (fun t : ℝ => (t : ℂ)) this
  push_cast at h ⊢
  exact h

/-- **The quadratic Stark effect**: `ψ_F = ψ₁ + F ψ' + F² ψ''` satisfies
`(H + F z + 1/2 + (9/4) F²) ψ_F = O(F³)`. Here `z ψ_F` is given by `zStarkZero`, `zStarkFirst`
and `zStarkSecond`, see `zStark_ae`. -/
theorem norm_stark_residual_le :
    ∃ C : ℝ, ∀ F : ℝ, |F| ≤ 1 →
      ∃ h : starkZero + (F : ℂ) • starkFirst + (F : ℂ) ^ 2 • starkSecond
          ∈ atomicHydrogen.hamiltonian.1.domain,
        ‖atomicHydrogen.hamiltonian.1 ⟨_, h⟩
          + (F : ℂ) • (zStarkZero + (F : ℂ) • zStarkFirst + (F : ℂ) ^ 2 • zStarkSecond)
          - (-(1 / 2) - 9 / 4 * (F : ℂ) ^ 2)
            • (starkZero + (F : ℂ) • starkFirst + (F : ℂ) ^ 2 • starkSecond)‖ ≤ C * |F| ^ 3 := by
  obtain ⟨h0, e0⟩ := hamiltonian_starkZero
  obtain ⟨h1, e1⟩ := hamiltonian_starkFirst
  obtain ⟨h2, e2⟩ := hamiltonian_starkSecond
  set A := zStarkSecond + (9 / 4 : ℂ) • starkFirst
  set B := (9 / 4 : ℂ) • starkSecond
  refine ⟨‖A‖ + ‖B‖, fun F hF => ?_⟩
  have hd1 := Submodule.smul_mem _ (F : ℂ) h1
  have hd2 := Submodule.smul_mem _ ((F : ℂ) ^ 2) h2
  have hd := Submodule.add_mem _ (Submodule.add_mem _ h0 hd1) hd2
  refine ⟨hd, ?_⟩
  have hH : atomicHydrogen.hamiltonian.1 ⟨_, hd⟩
      = atomicHydrogen.hamiltonian.1 ⟨_, h0⟩
        + (F : ℂ) • atomicHydrogen.hamiltonian.1 ⟨_, h1⟩
        + (F : ℂ) ^ 2 • atomicHydrogen.hamiltonian.1 ⟨_, h2⟩ := by
    rw [← smul_hamiltonian, ← smul_hamiltonian]
    refine (atomicHydrogen.hamiltonian.1.map_add ⟨_, Submodule.add_mem _ h0 hd1⟩ ⟨_, hd2⟩).trans ?_
    exact congrArg (· + _) (atomicHydrogen.hamiltonian.1.map_add ⟨_, h0⟩ ⟨_, hd1⟩)
  rw [sub_eq_iff_eq_add] at e1 e2
  have key : atomicHydrogen.hamiltonian.1 ⟨_, hd⟩
      + (F : ℂ) • (zStarkZero + (F : ℂ) • zStarkFirst + (F : ℂ) ^ 2 • zStarkSecond)
      - (-(1 / 2) - 9 / 4 * (F : ℂ) ^ 2)
        • (starkZero + (F : ℂ) • starkFirst + (F : ℂ) ^ 2 • starkSecond)
      = (F : ℂ) ^ 3 • A + (F : ℂ) ^ 4 • B := by
    rw [hH, e0, e1, e2]
    module
  rw [key]
  have h4 : |F| ^ 4 ≤ |F| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hF (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, add_mul,
    mul_comm ‖A‖, mul_comm ‖B‖]
  gcongr

end PhysicsMath.AtomicPhysics.AtomsInFields
