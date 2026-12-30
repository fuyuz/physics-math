module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.LinearFormAverage
public import PhysicsMath.ParticlePhysics.VacuumPolarization.UehlingDensity
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# The shift of the levels of hydrogen by the polarization of the vacuum

The first-order shift of a level of an electron in the field of the charge `Ze` by the potential of
Uehling, for the states of the nonrelativistic atom with the Bohr radius `1/(Zαm)`:

`δ = -(4α (Zα)⁴ m/(15π n³)) (1 + O(Zα))` for `1s` and `2s`, and `|δ| ≤ α (Zα)⁶ m/(240π)` for `2p`.

So the polarization of the vacuum separates `2s` from `2p`, which have the same energy in
Schrödinger's and in Dirac's theory, and lowers `2s`; for hydrogen by about `27 MHz`. The measured
splitting of `+1058 MHz`, with `2s` above `2p`, comes mostly from the self-energy of the electron;
the coefficient of its logarithm is in `ElectronSelfEnergy/CoulombSumRule.lean`.

## Physical assumptions
Those of `Uehling.lean`; Schrödinger's equation for the atom (`QuantumMechanics/Hydrogen`); first
order perturbation theory, `δ = ⟨ψ, V_U ψ⟩/⟨ψ, ψ⟩`, is an input. No postulate is added.

## Main definitions
- `coulombAtom`, `levelShift`, `twoS`, `twoP`

## Main results
- `levelShift_groundState_mem`, `levelShift_twoS_mem`, `levelShift_twoP_mem`
- `levelShift_twoS_lt_twoP`, `levelShift_twoP_neg`
- `integrable_groundState_mul_uehlingPotential` and the same for `twoS`, `twoP`
- `twoS_frequency_mem`

## Not covered
The finite part of the self-energy of the electron (Bethe's logarithm), fine structure, the motion
and size of the nucleus.

## References
- E. A. Uehling, *Polarization Effects in the Positron Theory*, Phys. Rev. 48, 55 (1935)
- W. E. Lamb, R. C. Retherford, *Fine Structure of the Hydrogen Atom by a Microwave Method*,
  Phys. Rev. 72, 241 (1947)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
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

private theorem inverseRadius_coulombAtom (Z α m : ℝ) (hm : 0 < m) :
    (coulombAtom Z α m hm).inverseRadius = m * (Z * α) := by
  simp [HydrogenAtom.inverseRadius, coulombAtom]

/-! ### The s states -/

private theorem levelShift_eq_of_ae {ψ : L²(ℝ³)} {F : ℝ³ → ℝ}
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

/-! ### The p states -/

/-- `0 ≤ -∫ |x|² e^{-|x|/a} V_U ≤ 2Zα²/(5m⁴)`. -/
private theorem integral_sq_exp_mul_uehlingPotential_mem (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α)
    {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : ℝ³ => ‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x) ∧
      ∫ x : ℝ³, ‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x
        ∈ Icc (-(2 * Z * α ^ 2 / (5 * m ^ 4))) 0 := by
  set h : ℝ³ → ℝ := fun x => κ * ‖x‖ * Real.exp (-(κ * ‖x‖)) * ‖x‖ with hh
  have hb1 : ∀ x : ℝ³, κ * ‖x‖ * Real.exp (-(κ * ‖x‖)) ≤ 1 := fun x => by
    have h1 : κ * ‖x‖ ≤ Real.exp (κ * ‖x‖) := by
      linarith [Real.add_one_le_exp (κ * ‖x‖)]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h0 : ∀ x : ℝ³, 0 ≤ h x := fun x => by
    simp only [hh]
    positivity
  have hle : ∀ x : ℝ³, h x ≤ ‖x‖ := fun x =>
    mul_le_of_le_one_left (norm_nonneg _) (hb1 x)
  have hF := integral_mul_uehlingPotential hm Z α (n := 1) le_rfl (h := fun x => (h x : ℂ))
    (measurable_ofReal.comp (by fun_prop))
    (fun x => by rw [norm_real, Real.norm_of_nonneg (h0 x), pow_one]; exact hle x)
  have hi : Integrable fun x => h x * uehlingPotential Z α m x := by
    have := hF.1.re
    simpa [← ofReal_mul] using this
  set J : ℝ → ℝ := fun u => ∫ x : ℝ³, h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) with hJ
  have heq : ∫ x, h x * uehlingPotential Z α m x
      = -(Z * α) * (2 * α / (3 * π)) * ∫ u in Ioi (1 : ℝ), uehlingWeight u * J u := by
    have h2 := hF.2
    simp only [← ofReal_mul, integral_complex_ofReal] at h2
    rw [← ofReal_inj, h2]
  have hJ0 : ∀ u, 0 ≤ J u := fun u => integral_nonneg fun x =>
    mul_nonneg (h0 x) (div_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hJle : ∀ u, 1 < u → J u ≤ κ * (3 * π / (2 * m ^ 4)) / u ^ 4 := by
    intro u hu
    have hu0 : 0 < u := one_pos.trans hu
    have hμ : 0 < 2 * m * u := by positivity
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (h0 x)
      (div_nonneg (Real.exp_pos _).le (norm_nonneg _)))
      ((integrable_norm_pow_mul_exp_neg_norm hμ 1).const_mul κ)
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · rcases eq_or_ne ‖x‖ 0 with hx | hx
      · simp [hh, hx]
      have e : h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖)
          = κ * (‖x‖ ^ 1 * Real.exp (-(2 * m * u * ‖x‖))) * Real.exp (-(κ * ‖x‖)) := by
        simp only [hh]
        field_simp
      simp only
      rw [e]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg hκ.le (norm_nonneg _))
    · rw [integral_const_mul, integral_norm_pow_mul_exp_neg_norm hμ 1]
      norm_num [Nat.factorial]
      field_simp
      ring
  have hI : ∫ u in Ioi (1 : ℝ), uehlingWeight u * J u ≤ κ * (3 * π / (5 * m ^ 4)) := by
    have h1 : ∫ u in Ioi (1 : ℝ), uehlingWeight u * J u
        ≤ ∫ u in Ioi (1 : ℝ), κ * (3 * π / (2 * m ^ 4)) * (uehlingWeight u / u ^ 2) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun u => mul_nonneg (uehlingWeight_nonneg u) (hJ0 u))
        (integrableOn_uehlingWeight_div_sq.const_mul _) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun u (hu : 1 < u) => ?_
      have hu0 : 0 < u := one_pos.trans hu
      have h2 : κ * (3 * π / (2 * m ^ 4)) / u ^ 4 ≤ κ * (3 * π / (2 * m ^ 4)) / u ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hu0 2)
          (pow_le_pow_right₀ hu.le (by norm_num))
      refine (mul_le_mul_of_nonneg_left ((hJle u hu).trans h2)
        (uehlingWeight_nonneg u)).trans_eq ?_
      ring
    rw [integral_const_mul, integral_uehlingWeight_div_sq] at h1
    refine h1.trans_eq ?_
    field_simp
  have hI0 : 0 ≤ ∫ u in Ioi (1 : ℝ), uehlingWeight u * J u :=
    integral_nonneg fun u => mul_nonneg (uehlingWeight_nonneg u) (hJ0 u)
  have e : (fun x : ℝ³ => ‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x)
      = fun x => κ⁻¹ * (h x * uehlingPotential Z α m x) := by
    funext x
    simp only [hh]
    field_simp
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  have hπ := Real.pi_pos
  have hC : 0 ≤ Z * α * (2 * α / (3 * π)) := by positivity
  rw [integral_const_mul, heq, neg_mul, neg_mul, mul_neg]
  constructor
  · refine neg_le_neg ?_
    rw [inv_mul_le_iff₀ hκ]
    refine (mul_le_mul_of_nonneg_left hI hC).trans_eq ?_
    field_simp
  · exact neg_nonpos.2 (mul_nonneg (inv_nonneg.2 hκ.le) (mul_nonneg hC hI0))

private theorem norm_sq_twoP_ae (hm : 0 < m) (hZα : 0 < Z * α) (c : Fin 3 → ℂ) :
    (fun x => ‖twoP hm hZα c x‖ ^ 2) =ᵐ[volume]
      fun x => ‖∑ i, c i * (x i : ℂ)‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) := by
  set κ := m * (Z * α) with hκ
  filter_upwards [(coulombAtom Z α m hm).eigenstate_ae hZα (n := 2) (l := 1) two_pos
    (isHomogeneous_linearForm c)] with x hx
  have hp : (coulombAtom Z α m hm).radialProfile 2 1 ‖x‖ = Real.exp (-(κ / 2) * ‖x‖) := by
    have hl : laguerre 0 3 = 1 := by
      rw [laguerre, Finset.sum_range_one, laguerreCoeff, monomial_zero_left, C_1]
    rw [HydrogenAtom.radialProfile, HydrogenAtom.radialPolynomial, inverseRadius_coulombAtom,
      ← hκ]
    have e1 : (2 : ℕ) - 1 - 1 = 0 := rfl
    have e2 : 2 * 1 + 1 = 3 := rfl
    rw [e1, e2, hl, one_comp, eval_one, one_mul]
    push_cast
    rfl
  have hP : polyFun (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) x
      = ∑ i, c i * (x i : ℂ) := by
    simp [polyFun]
  rw [twoP, hx, radialFun, hP, hp, norm_mul, mul_pow, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- The average over the directions in the shift of the states `2p`. -/
private theorem levelShift_twoP_eq (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) (c : Fin 3 → ℂ) :
    levelShift Z α m (twoP hm (mul_pos hZ hα) c)
      = (∑ i, ‖c i‖ ^ 2) / 3
          * (∫ x : ℝ³, ‖x‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) * uehlingPotential Z α m x)
        / ((∑ i, ‖c i‖ ^ 2) / 3 * (4 * π * (24 / (m * (Z * α)) ^ 5))) := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  set κ := m * (Z * α) with hκ
  have hκ0 : 0 < κ := mul_pos hm hZα
  set L : ℝ³ → ℝ := fun x => ‖∑ i, c i * (x i : ℂ)‖ ^ 2 with hL
  have hae : (fun x => ‖twoP hm hZα c x‖ ^ 2)
      =ᵐ[volume] fun x => L x * Real.exp (-(κ * ‖x‖)) := norm_sq_twoP_ae hm hZα c
  -- the average over the directions
  have hV := integral_sq_exp_mul_uehlingPotential_mem hm hZ hα hκ0
  have hV0 : Integrable fun x : ℝ³ => Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x := by
    refine (integrable_uehlingPotential hm Z α).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0.le (norm_nonneg _)))
  have hnum := integral_norm_sq_linearForm_mul_radial c
    (f := fun r => Real.exp (-(κ * r)) * (-(Z * α / r) * uehlingFunction α m r)) hV0
    (by simpa only [uehlingPotential, mul_assoc] using hV.1)
  have hi0 : Integrable fun x : ℝ³ => Real.exp (-(κ * ‖x‖)) := by
    simpa using integrable_norm_pow_mul_exp_neg_norm hκ0 0
  have hi2 := integrable_norm_pow_mul_exp_neg_norm hκ0 2
  have hden := integral_norm_sq_linearForm_mul_radial c
    (f := fun r => Real.exp (-(κ * r))) hi0 hi2
  rw [integral_norm_pow_mul_exp_neg_norm hκ0 2] at hden
  have en : ∫ x, L x * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x
      = (∑ i, ‖c i‖ ^ 2) / 3
        * ∫ x : ℝ³, ‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x := by
    simpa only [uehlingPotential, mul_assoc] using hnum
  have h4 : ((2 + 2).factorial : ℝ) = 24 := by
    norm_num [Nat.factorial]
  rw [levelShift_eq_of_ae hae, en, hden, h4]

/-- **The shift of the states `2p`** is of higher order: `-α(Zα)⁶m/(240π) ≤ δ ≤ 0`. -/
theorem levelShift_twoP_mem (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) (c : Fin 3 → ℂ) :
    levelShift Z α m (twoP hm (mul_pos hZ hα) c)
      ∈ Icc (-(α * (Z * α) ^ 6 * m / (240 * π))) 0 := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  set κ := m * (Z * α) with hκ
  have hκ0 : 0 < κ := mul_pos hm hZα
  have hV := integral_sq_exp_mul_uehlingPotential_mem hm hZ hα hκ0
  rw [levelShift_twoP_eq hm hZ hα c, ← hκ]
  set S := (∑ i, ‖c i‖ ^ 2) / 3 with hS
  set A := ∫ x : ℝ³, ‖x‖ ^ 2 * Real.exp (-(κ * ‖x‖)) * uehlingPotential Z α m x with hA
  have hS0 : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hπ := Real.pi_pos
  rcases hS0.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_div]
    exact ⟨neg_nonpos.2 (by positivity), le_rfl⟩
  have hD : 0 < 4 * π * (24 / κ ^ (2 + 3)) := by positivity
  rw [mul_div_mul_left _ _ h.ne']
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hV.2.2 hD.le⟩
  rw [le_div_iff₀ hD]
  refine le_of_eq_of_le ?_ hV.2.1
  rw [hκ]
  field_simp
  ring

/-- **The states `2p` are lowered**, strictly, unless the wave function vanishes. -/
theorem levelShift_twoP_neg (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) {c : Fin 3 → ℂ} (hc : c ≠ 0) :
    levelShift Z α m (twoP hm (mul_pos hZ hα) c) < 0 := by
  have hκ0 : 0 < m * (Z * α) := mul_pos hm (mul_pos hZ hα)
  have hS : 0 < (∑ i, ‖c i‖ ^ 2) / 3 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact div_pos (Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩) three_pos
  have hD : 0 < 4 * π * (24 / (m * (Z * α)) ^ 5) := by
    have := Real.pi_pos
    positivity
  have hA : ∫ x : ℝ³, ‖x‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) * uehlingPotential Z α m x < 0 := by
    have hi := (integral_sq_exp_mul_uehlingPotential_mem hm hZ hα hκ0).1
    have hneg : ∀ x : ℝ³, x ≠ 0 →
        ‖x‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) * uehlingPotential Z α m x < 0 := fun x hx =>
      mul_neg_of_pos_of_neg (mul_pos (pow_pos (norm_pos_iff.2 hx) 2) (Real.exp_pos _))
        (uehlingPotential_neg hZ hα hm hx)
    have h := (integral_pos_iff_support_of_nonneg (fun x => ?_) hi.neg).2 ?_
    · rw [integral_neg'] at h
      exact neg_pos.1 h
    · rcases eq_or_ne x 0 with rfl | hx
      · simp
      exact neg_nonneg.2 (hneg x hx).le
    · have hsub : ({0}ᶜ : Set ℝ³) ⊆ Function.support (-fun x : ℝ³ =>
          ‖x‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) * uehlingPotential Z α m x) :=
        fun x hx => (neg_pos.2 (hneg x hx)).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [measure_compl (measurableSet_singleton _) (by simp), measure_singleton, tsub_zero]
      exact Measure.measure_univ_pos.2 (NeZero.ne volume)
  rw [levelShift_twoP_eq hm hZ hα c]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hS hA) (mul_pos hS hD)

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

theorem integrable_twoP_mul_uehlingPotential (hm : 0 < m) (hZα : 0 < Z * α) (c : Fin 3 → ℂ) :
    Integrable fun x => ‖twoP hm hZα c x‖ ^ 2 * uehlingPotential Z α m x := by
  have hκ0 : 0 < m * (Z * α) := mul_pos hm hZα
  refine integrable_norm_sq_mul_uehlingPotential hm
    (C := (∑ i, ‖c i‖) ^ 2 * (2 / (m * (Z * α)) ^ 2)) ?_
  filter_upwards [norm_sq_twoP_ae hm hZα c] with x hx
  rw [hx]
  have hL : ‖∑ i, c i * (x i : ℂ)‖ ≤ (∑ i, ‖c i‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
  have hr : ‖x‖ ^ 2 * Real.exp (-(m * (Z * α) * ‖x‖)) ≤ 2 / (m * (Z * α)) ^ 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hκ0.le (norm_nonneg x))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hκ0 2)]
    have : 0 ≤ m * (Z * α) * ‖x‖ := mul_nonneg hκ0.le (norm_nonneg x)
    linarith [mul_pow (m * (Z * α)) ‖x‖ 2]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL 2)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

/-! ### The splitting -/

/-- **The polarization of the vacuum lowers `2s` below `2p`**, for `Zα ≤ 1/3`. -/
theorem levelShift_twoS_lt_twoP (hm : 0 < m) (hZ : 0 < Z) (hα : 0 < α) (h : Z * α ≤ 1 / 3)
    (c : Fin 3 → ℂ) :
    levelShift Z α m (twoS hm (mul_pos hZ hα))
      < levelShift Z α m (twoP hm (mul_pos hZ hα) c) := by
  have hZα : 0 < Z * α := mul_pos hZ hα
  have hπ := Real.pi_pos
  set B := α * (Z * α) ^ 4 * m / π with hB
  have hB0 : 0 < B := by positivity
  have hs : levelShift Z α m (twoS hm hZα) ≤ -(B / 90) := by
    refine (levelShift_twoS_mem hm hZ hα).2.trans ?_
    have e : -(α * (Z * α) ^ 4 * m / (30 * π)) * (1 - 2 * (Z * α))
        = -(B / 30 * (1 - 2 * (Z * α))) := by
      rw [hB]
      ring
    rw [e]
    refine neg_le_neg ?_
    have := mul_le_mul_of_nonneg_left (by linarith : 1 / 3 ≤ 1 - 2 * (Z * α))
      (by positivity : 0 ≤ B / 30)
    linarith
  have hp : -(B / 2160) ≤ levelShift Z α m (twoP hm hZα c) := by
    refine le_trans (neg_le_neg ?_) (levelShift_twoP_mem hm hZ hα c).1
    have e : α * (Z * α) ^ 6 * m / (240 * π) = B / 240 * (Z * α) ^ 2 := by
      rw [hB]
      ring
    have h2 := pow_le_pow_left₀ hZα.le h 2
    rw [e]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B / 240)).trans_eq ?_
    ring
  linarith

/-- **Hydrogen**: with `α = 1/137.036` and `m c²/h = 1.23559·10²⁰ Hz` the frequency of the shift
of `2s` lies between `-27.2 MHz` and `-26.5 MHz`. The first factor is `δ/(m c²)`, which is the
ratio `δ/m` in units with `ħ = c = 1`. -/
theorem twoS_frequency_mem (hm : 0 < m) :
    levelShift 1 (1 / 137.036) m (twoS (Z := 1) (α := 1 / 137.036) hm (by norm_num)) / m
        * (1.23559 * 10 ^ 20)
      ∈ Icc (-(27.2 * 10 ^ 6) : ℝ) (-(26.5 * 10 ^ 6)) := by
  have h := levelShift_twoS_mem (Z := 1) (α := 1 / 137.036) hm one_pos (by norm_num)
  have hπ := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  set δ := levelShift 1 (1 / 137.036) m (twoS (Z := 1) (α := 1 / 137.036) hm (by norm_num)) with hδ
  set K : ℝ := (1 / 137.036) ^ 5 / 30 * (1.23559 * 10 ^ 20) with hK
  have h1 : -(K / π) ≤ δ / m * (1.23559 * 10 ^ 20) := by
    have := div_le_div_of_nonneg_right h.1 hm.le
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [hK]
    field_simp
  have h2 : δ / m * (1.23559 * 10 ^ 20) ≤ -(K / π * (1 - 2 * (1 / 137.036))) := by
    have := div_le_div_of_nonneg_right h.2 hm.le
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right this (by positivity)) ?_
    rw [hK]
    field_simp
  have h3 : K / π ≤ 27.2 * 10 ^ 6 := by
    rw [div_le_iff₀ hπ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hπ1.le (by norm_num : (0 : ℝ) ≤ 27.2 * 10 ^ 6))
    rw [hK]
    norm_num
  have h4 : 26.5 * 10 ^ 6 ≤ K / π * (1 - 2 * (1 / 137.036)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    refine (mul_le_mul_of_nonneg_left hπ2.le (by norm_num : (0 : ℝ) ≤ 26.5 * 10 ^ 6)).trans ?_
    rw [hK]
    norm_num
  exact ⟨(neg_le_neg h3).trans h1, h2.trans (neg_le_neg h4)⟩

end PhysicsMath.ParticlePhysics.VacuumPolarization
