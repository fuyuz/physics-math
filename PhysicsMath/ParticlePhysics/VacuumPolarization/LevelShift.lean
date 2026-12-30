module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.VacuumPolarization.UehlingDensity
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# The shift of the s levels of hydrogen by the polarization of the vacuum

The first-order shift of a level by the potential of Uehling, and its value for the states `1s`
and `2s`: `δ = -(4α (Zα)⁴ m/(15π n³)) (1 + O(Zα))`. The `2p` states and the splitting are in
`HydrogenShift.lean`.

## Physical assumptions
Those of `Uehling.lean`; Schrödinger's equation for the atom (`QuantumMechanics/Hydrogen`); first
order perturbation theory, `δ = ⟨ψ, V_U ψ⟩/⟨ψ, ψ⟩`, is an input. No postulate is added.

## Main definitions
- `coulombAtom`, `levelShift`, `twoS`, `twoP`

## Main results
- `levelShift_groundState_mem`, `levelShift_twoS_mem`
- `integrable_norm_sq_mul_uehlingPotential`, `integrable_groundState_mul_uehlingPotential`,
  `integrable_twoS_mul_uehlingPotential`: the expectation values exist

## References
- E. A. Uehling, *Polarization Effects in the Positron Theory*, Phys. Rev. 48, 55 (1935)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter Polynomial PhysicsMath.Mathematics
  PhysicsMath.QuantumMechanics.Hydrogen
open scoped Real Topology

variable {Z α m : ℝ}

/-- The atom of an electron of mass `m` in the field of the charge `Ze`, with `ħ = 1`. -/
noncomputable def coulombAtom (Z α m : ℝ) (hm : 0 < m) : HydrogenAtom where
  hbar := 1
  mass := m
  coupling := Z * α
  hbar_pos := one_pos
  mass_pos := hm

/-- **The first-order shift** `⟨ψ, V_U ψ⟩/⟨ψ, ψ⟩` of the level with the wave function `ψ`. -/
noncomputable def levelShift (Z α m : ℝ) (ψ : L²(ℝ³)) : ℝ :=
  (∫ x, ‖ψ x‖ ^ 2 * uehlingPotential Z α m x) / ∫ x, ‖ψ x‖ ^ 2

/-- The state `2s`, `(1 - r/(2a)) e^{-r/(2a)}`. -/
noncomputable def twoS (hm : 0 < m) (hZ : 0 < Z * α) : L²(ℝ³) :=
  (coulombAtom Z α m hm).eigenstate hZ (n := 2) (l := 0) two_pos
    (p := 1) isSolidHarmonic_one.isHomogeneous

theorem isHomogeneous_linearForm (c : Fin 3 → ℂ) :
    (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => (MvPolynomial.isHomogeneous_X _ _).C_mul _

/-- The states `2p`, `(∑ c_i x_i) e^{-r/(2a)}`. -/
noncomputable def twoP (hm : 0 < m) (hZ : 0 < Z * α) (c : Fin 3 → ℂ) : L²(ℝ³) :=
  (coulombAtom Z α m hm).eigenstate hZ (n := 2) (l := 1) two_pos (isHomogeneous_linearForm c)

theorem inverseRadius_coulombAtom (Z α m : ℝ) (hm : 0 < m) :
    (coulombAtom Z α m hm).inverseRadius = m * (Z * α) := by
  simp [HydrogenAtom.inverseRadius, coulombAtom]

/-! ### The s states -/

theorem levelShift_eq_of_ae {ψ : L²(ℝ³)} {F : ℝ³ → ℝ}
    (h : (fun x => ‖ψ x‖ ^ 2) =ᵐ[volume] F) :
    levelShift Z α m ψ = (∫ x, F x * uehlingPotential Z α m x) / ∫ x, F x := by
  rw [levelShift, integral_congr_ae h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- A state whose density is `F/N`, with `F` between `1 - 2|x|/a` and `1`, `a = 1/(mZα)`. -/
private theorem levelShift_mem_of_density (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α)
    {ψ : L²(ℝ³)} {F : ℝ³ → ℝ} {N : ℝ} (hN : 0 < N)
    (h : (fun x => ‖ψ x‖ ^ 2) =ᵐ[volume] F) (hint : ∫ x, F x = N) (hF : Continuous F)
    (hlo : ∀ x, 1 - 2 * (m * (Z * α)) * ‖x‖ ≤ F x) (hhi : ∀ x, F x ≤ 1) :
    levelShift Z α m ψ ∈ Icc (-(4 * Z * α ^ 2) / (15 * m ^ 2) / N)
      (-(4 * Z * α ^ 2) / (15 * m ^ 2) / N * (1 - 2 * (Z * α))) := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  set ℓ : ℝ := (2 * (m * (Z * α)))⁻¹ with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hmem := (integral_mul_uehlingPotential_mem hm hZ.le α (ρ := F) hF.aestronglyMeasurable
    hℓ0 (ρ₀ := 1) (fun x => by
      rw [one_mul, hℓ, div_inv_eq_mul, mul_comm ‖x‖]
      exact hlo x) hhi).2
  rw [integral_uehlingPotential hm, one_mul] at hmem
  have e : 1 - 1 / (m * ℓ) = 1 - 2 * (Z * α) := by
    rw [hℓ]
    field_simp
  rw [e] at hmem
  rw [levelShift_eq_of_ae h, hint, div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right hmem.1 hN.le, div_le_div_of_nonneg_right hmem.2 hN.le⟩

private theorem norm_sq_groundState_ae (hm : 0 < m) (hZα : 0 < Z * α) :
    (fun x => ‖(coulombAtom Z α m hm).groundState hZα x‖ ^ 2)
      =ᵐ[volume] fun x => Real.exp (-(2 * (m * (Z * α)) * ‖x‖)) := by
  set κ := m * (Z * α) with hκ
  filter_upwards [(coulombAtom Z α m hm).groundState_ae hZα] with x hx
  have e : -‖x‖ / (coulombAtom Z α m hm).bohrRadius = -(κ * ‖x‖) := by
    rw [div_eq_mul_inv, ← HydrogenAtom.inverseRadius_eq_inv, inverseRadius_coulombAtom]
    ring
  rw [hx, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, e, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **The shift of the ground state**:
`-(4α(Zα)⁴m/(15π)) ≤ δ ≤ -(4α(Zα)⁴m/(15π)) (1 - 2Zα)`. -/
theorem levelShift_groundState_mem (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) :
    levelShift Z α m ((coulombAtom Z α m hm).groundState (mul_pos hZ hα))
      ∈ Icc (-(4 * α * (Z * α) ^ 4 * m / (15 * π)))
        (-(4 * α * (Z * α) ^ 4 * m / (15 * π)) * (1 - 2 * (Z * α))) := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  set κ := m * (Z * α) with hκ
  have hκ0 : 0 < κ := mul_pos hm hZα
  have hint : ∫ x : ℝ³, Real.exp (-(2 * κ * ‖x‖)) = π / κ ^ 3 := by
    have h := integral_norm_pow_mul_exp_neg_norm (μ := 2 * κ) (by positivity) 0
    simp only [pow_zero, one_mul] at h
    rw [h]
    norm_num [Nat.factorial]
    ring
  have h := levelShift_mem_of_density hm hZ hα (N := π / κ ^ 3) (by positivity)
    (norm_sq_groundState_ae hm hZα) hint
    (by fun_prop) (fun x => by
      have := Real.add_one_le_exp (-(2 * κ * ‖x‖))
      rw [← hκ]
      linarith) (fun x => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have e : -(4 * Z * α ^ 2) / (15 * m ^ 2) / (π / κ ^ 3)
      = -(4 * α * (Z * α) ^ 4 * m / (15 * π)) := by
    rw [hκ]
    have := Real.pi_pos.ne'
    field_simp
  rwa [e] at h

/-- The density of the state `2s` up to its normalization, with `κ = 1/a`. -/
private noncomputable def twoSDensity (κ : ℝ) (x : ℝ³) : ℝ :=
  (1 - κ * ‖x‖ / 2) ^ 2 * Real.exp (-(κ * ‖x‖))

private theorem continuous_twoSDensity (κ : ℝ) : Continuous (twoSDensity κ) := by
  unfold twoSDensity
  fun_prop

private theorem norm_sq_twoS_ae (hm : 0 < m) (hZα : 0 < Z * α) :
    (fun x => ‖twoS hm hZα x‖ ^ 2) =ᵐ[volume] twoSDensity (m * (Z * α)) := by
  set κ := m * (Z * α) with hκ
  filter_upwards [(coulombAtom Z α m hm).eigenstate_ae hZα (n := 2) (l := 0) two_pos
    (p := 1) isSolidHarmonic_one.isHomogeneous] with x hx
  have hl : laguerre 1 1 = 1 - C (1 / 2 : ℝ) * X := by
    rw [laguerre, Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : laguerreCoeff 1 1 1 = -(1 / 2) := by
      rw [laguerreCoeff, laguerreCoeff]
      norm_num
    rw [h1, laguerreCoeff, monomial_zero_left, ← C_mul_X_pow_eq_monomial, pow_one, map_neg,
      C_1]
    ring
  have hp : (coulombAtom Z α m hm).radialProfile 2 0 ‖x‖
      = (1 - κ * ‖x‖ / 2) * Real.exp (-(κ / 2) * ‖x‖) := by
    rw [HydrogenAtom.radialProfile, HydrogenAtom.radialPolynomial, inverseRadius_coulombAtom,
      ← hκ]
    have e1 : (2 : ℕ) - 0 - 1 = 1 := rfl
    have e2 : 2 * 0 + 1 = 1 := rfl
    rw [e1, e2, hl, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_mul, eval_C,
      eval_X]
    push_cast
    ring
  rw [twoS, hx, radialFun, polyFun, map_one, one_mul, norm_real, Real.norm_eq_abs, sq_abs, hp,
    mul_pow, ← Real.exp_natCast_mul]
  simp only [twoSDensity]
  congr 2
  push_cast
  ring

private theorem integral_twoSDensity {κ : ℝ} (hκ0 : 0 < κ) :
    ∫ x, twoSDensity κ x = 8 * π / κ ^ 3 := by
  have hi := fun n => integrable_norm_pow_mul_exp_neg_norm hκ0 n
  have e : twoSDensity κ = fun x => ‖x‖ ^ 0 * Real.exp (-(κ * ‖x‖))
      - κ * (‖x‖ ^ 1 * Real.exp (-(κ * ‖x‖)))
      + κ ^ 2 / 4 * (‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖))) := by
    funext x
    simp only [twoSDensity]
    ring
  simp only [e]
  have h01 : Integrable fun x : ℝ³ => ‖x‖ ^ 0 * Real.exp (-(κ * ‖x‖))
      - κ * (‖x‖ ^ 1 * Real.exp (-(κ * ‖x‖))) := (hi 0).sub ((hi 1).const_mul _)
  rw [integral_add h01 ((hi 2).const_mul _),
    integral_sub (hi 0) ((hi 1).const_mul _), integral_const_mul, integral_const_mul,
    integral_norm_pow_mul_exp_neg_norm hκ0, integral_norm_pow_mul_exp_neg_norm hκ0,
    integral_norm_pow_mul_exp_neg_norm hκ0]
  norm_num [Nat.factorial]
  field_simp
  ring

private theorem le_twoSDensity {κ : ℝ} (hκ0 : 0 < κ) (x : ℝ³) :
    1 - 2 * κ * ‖x‖ ≤ twoSDensity κ x := by
  have hy : 0 ≤ κ * ‖x‖ := mul_nonneg hκ0.le (norm_nonneg _)
  simp only [twoSDensity]
  set y := κ * ‖x‖ with hydef
  have e : 1 - 2 * κ * ‖x‖ = 1 - 2 * y := by rw [hydef]; ring
  rw [e]
  have hexp : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  rcases le_or_gt (1 / 2) y with h1 | h1
  · exact (by linarith : 1 - 2 * y ≤ 0).trans
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have h2 : 1 - y ≤ (1 - y / 2) ^ 2 := by nlinarith [sq_nonneg y]
  refine le_trans ?_ (mul_le_mul h2 hexp (by linarith) (sq_nonneg _))
  nlinarith [sq_nonneg y]

private theorem twoSDensity_le_one {κ : ℝ} (hκ0 : 0 < κ) (x : ℝ³) : twoSDensity κ x ≤ 1 := by
  have hy : 0 ≤ κ * ‖x‖ := mul_nonneg hκ0.le (norm_nonneg _)
  simp only [twoSDensity]
  set y := κ * ‖x‖
  have h1 : |1 - y / 2| ≤ Real.exp (y / 2) := by
    have h2 := Real.add_one_le_exp (y / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : (1 - y / 2) ^ 2 ≤ Real.exp y := by
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, ← Real.exp_natCast_mul] at h4
    refine h4.trans_eq ?_
    congr 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **The shift of the state `2s`**:
`-(α(Zα)⁴m/(30π)) ≤ δ ≤ -(α(Zα)⁴m/(30π)) (1 - 2Zα)`. -/
theorem levelShift_twoS_mem (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) :
    levelShift Z α m (twoS hm (mul_pos hZ hα))
      ∈ Icc (-(α * (Z * α) ^ 4 * m / (30 * π)))
        (-(α * (Z * α) ^ 4 * m / (30 * π)) * (1 - 2 * (Z * α))) := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  set κ := m * (Z * α) with hκ
  have hκ0 : 0 < κ := mul_pos hm hZα
  have h := levelShift_mem_of_density hm hZ hα (N := 8 * π / κ ^ 3) (by positivity)
    (norm_sq_twoS_ae hm hZα) (integral_twoSDensity hκ0) (continuous_twoSDensity κ)
    (le_twoSDensity hκ0) (twoSDensity_le_one hκ0)
  have e : -(4 * Z * α ^ 2) / (15 * m ^ 2) / (8 * π / κ ^ 3)
      = -(α * (Z * α) ^ 4 * m / (30 * π)) := by
    rw [hκ]
    have := Real.pi_pos.ne'
    field_simp
    ring
  rwa [e] at h

/-! ### The expectation values exist -/

/-- The expectation value of Uehling's potential exists in a state with a bounded density. -/
theorem integrable_norm_sq_mul_uehlingPotential (hm : 0 < m) {ψ : L²(ℝ³)} {C : ℝ}
    (h : ∀ᵐ x : ℝ³, ‖ψ x‖ ^ 2 ≤ C) :
    Integrable fun x => ‖ψ x‖ ^ 2 * uehlingPotential Z α m x := by
  refine (integrable_uehlingPotential hm Z α).bdd_mul (c := C)
    ((Lp.aestronglyMeasurable ψ).norm.pow 2) ?_
  filter_upwards [h] with x hx
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

theorem integrable_groundState_mul_uehlingPotential (hm : 0 < m) (hZα : 0 < Z * α) :
    Integrable fun x =>
      ‖(coulombAtom Z α m hm).groundState hZα x‖ ^ 2 * uehlingPotential Z α m x := by
  refine integrable_norm_sq_mul_uehlingPotential hm (C := 1) ?_
  filter_upwards [norm_sq_groundState_ae hm hZα] with x hx
  rw [hx]
  have : 0 < m * (Z * α) := mul_pos hm hZα
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem integrable_twoS_mul_uehlingPotential (hm : 0 < m) (hZα : 0 < Z * α) :
    Integrable fun x => ‖twoS hm hZα x‖ ^ 2 * uehlingPotential Z α m x := by
  refine integrable_norm_sq_mul_uehlingPotential hm (C := 1) ?_
  filter_upwards [norm_sq_twoS_ae hm hZα] with x hx
  rw [hx]
  exact twoSDensity_le_one (mul_pos hm hZα) x

end PhysicsMath.ParticlePhysics.VacuumPolarization
