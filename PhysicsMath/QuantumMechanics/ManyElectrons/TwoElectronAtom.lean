module

public import PhysicsMath.Mathematics.ExponentialCoulomb
public import PhysicsMath.QuantumMechanics.Hydrogen.Stability

/-!
# Two electrons and a nucleus

In atomic units the energy of two electrons in the field of a nucleus of charge `Z`, for a real
spatial wave function `ψ(x, y)`, is

`ℰ(ψ) = ∬ ½(|∇_x ψ|² + |∇_y ψ|²) - (Z/|x| + Z/|y|) ψ² + ψ²/|x - y|`.

For the product `ψ = (ζ³/π) e^{-ζ(|x| + |y|)}` of two hydrogen ground states the repulsion is
`5ζ/8` and `ℰ = ζ² - 2Zζ + 5ζ/8`, lowest at `ζ = Z - 5/16` with the value `-(Z - 5/16)²`: the
other electron screens part of the charge of the nucleus. So the ground state energy is at most
`-(Z - 5/16)²`; for helium this is `-2.8477` (measured: `-2.9037`). It lies below `-Z²/2`, the
energy with one electron removed: **helium keeps its second electron**.

For `Z = 1` this trial state gives more than `-½`. The ion H⁻ is nevertheless stable, but showing
this needs correlated wave functions.

## Physical assumptions
- Schrödinger's equation for two electrons with Coulomb forces and a fixed nucleus, an input. The
  energy is the form `ℰ`. The spins form a singlet, so that the spatial wave function is symmetric.
- The bound `E ≤ ℰ(ψ)` is the variational principle. For this form it is **not** proven here: the
  statements below are about the values of `ℰ` on the trial states. So is the statement that
  helium is stable a statement about upper bounds, and `-Z²/2` is the ground state energy of one
  electron (`Hydrogen/Stability.lean`).

## Main definitions
- `twoElectronEnergy Z ψ`
- `hydrogenicOrbital ζ`, `screenedState ζ`

## Main results
- `integral_sq_hydrogenicOrbital`: normalization
- `integral_repulsion_screenedState`: **`∬ ψ²/|x - y| = 5ζ/8`**
- `twoElectronEnergy_screenedState`, `twoElectronEnergy_screened_min`
- `helium_lt_ion`: `-(2 - 5/16)² < -2`

## Not covered
The self-adjoint Hamiltonian of two electrons and the existence of its ground state, correlated
trial states, the lower bound `E ≥ -Z²`.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §69
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Hydrogen
open scoped Real

/-- Space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The density of the **energy** of two electrons at `(x, y)`, atomic units. -/
noncomputable def twoElectronEnergyDensity (Z : ℝ) (ψ : E₃ × E₃ → ℝ) (p : E₃ × E₃) : ℝ :=
  (‖fderiv ℝ (fun x => ψ (x, p.2)) p.1‖ ^ 2 + ‖fderiv ℝ (fun y => ψ (p.1, y)) p.2‖ ^ 2) / 2
    - (Z / ‖p.1‖ + Z / ‖p.2‖) * ψ p ^ 2 + ψ p ^ 2 / ‖p.1 - p.2‖

/-- The **energy** `ℰ(ψ)` of a real wave function of two electrons. It is meant for wave functions
for which the density is integrable. -/
noncomputable def twoElectronEnergy (Z : ℝ) (ψ : E₃ × E₃ → ℝ) : ℝ :=
  ∫ p, twoElectronEnergyDensity Z ψ p

/-- The ground state `√(ζ³/π) e^{-ζ|x|}` of one electron at a nucleus of charge `ζ`. -/
noncomputable def hydrogenicOrbital (ζ : ℝ) (x : E₃) : ℝ := √(ζ ^ 3 / π) * Real.exp (-(ζ * ‖x‖))

/-- The trial state with both electrons in the orbital of the charge `ζ`. -/
noncomputable def screenedState (ζ : ℝ) (p : E₃ × E₃) : ℝ :=
  hydrogenicOrbital ζ p.1 * hydrogenicOrbital ζ p.2

theorem screenedState_symm (ζ : ℝ) (x y : E₃) :
    screenedState ζ (x, y) = screenedState ζ (y, x) := mul_comm _ _

private theorem sq_hydrogenicOrbital {ζ : ℝ} (hζ : 0 < ζ) (x : E₃) :
    hydrogenicOrbital ζ x ^ 2 = ζ ^ 3 / π * Real.exp (-(2 * ζ * ‖x‖)) := by
  rw [hydrogenicOrbital, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

private theorem integrable_sq_orbital {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable fun x : E₃ => hydrogenicOrbital ζ x ^ 2 := by
  simp only [sq_hydrogenicOrbital hζ]
  simpa using (integrable_norm_pow_mul_exp_neg_norm (by positivity : 0 < 2 * ζ) 0).const_mul
    (ζ ^ 3 / π)

/-- **The orbital is normalized.** -/
theorem integral_sq_hydrogenicOrbital {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ x : E₃, hydrogenicOrbital ζ x ^ 2 = 1 := by
  have h := integral_norm_pow_mul_exp_neg_norm (by positivity : 0 < 2 * ζ) 0
  simp only [pow_zero, one_mul, zero_add, Nat.factorial_two, Nat.cast_ofNat] at h
  simp only [sq_hydrogenicOrbital hζ]
  rw [integral_const_mul, h]
  have := Real.pi_ne_zero
  have := hζ.ne'
  field_simp
  ring

private theorem integrable_sq_div_norm {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable fun x : E₃ => hydrogenicOrbital ζ x ^ 2 / ‖x‖ := by
  simp only [sq_hydrogenicOrbital hζ, mul_div_assoc]
  exact (integrable_exp_neg_div_norm (by positivity : 0 < 2 * ζ)).const_mul _

/-- The mean value of `1/r` is `ζ`. -/
private theorem integral_sq_div_norm {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ x : E₃, hydrogenicOrbital ζ x ^ 2 / ‖x‖ = ζ := by
  simp only [sq_hydrogenicOrbital hζ, mul_div_assoc]
  rw [integral_const_mul, integral_exp_neg_div_norm (by positivity : 0 < 2 * ζ)]
  have := Real.pi_ne_zero
  have := hζ.ne'
  field_simp
  ring

/-- The potential of the orbital at `x ≠ 0`: `(1 - e^{-2ζr}(1 + ζr))/r`. -/
private theorem integral_potential {ζ : ℝ} (hζ : 0 < ζ) {x : E₃} (hx : x ≠ 0) :
    Integrable (fun y : E₃ => hydrogenicOrbital ζ y ^ 2 / ‖x - y‖) ∧
      ∫ y : E₃, hydrogenicOrbital ζ y ^ 2 / ‖x - y‖
        = 1 / ‖x‖ - Real.exp (-(2 * ζ * ‖x‖)) * (1 / ‖x‖ + ζ) := by
  have e : (fun y : E₃ => hydrogenicOrbital ζ y ^ 2 / ‖x - y‖)
      = fun y => ζ ^ 3 / π * (Real.exp (-(2 * ζ * ‖y‖)) / ‖x - y‖) := by
    funext y
    rw [sq_hydrogenicOrbital hζ, mul_div_assoc]
  have μ0 : 0 < 2 * ζ := by positivity
  rw [e]
  refine ⟨(integrable_exp_div_dist μ0 hx).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_div_dist μ0 hx]
  have := Real.pi_ne_zero
  have := hζ.ne'
  have := norm_ne_zero_iff.2 hx
  field_simp
  ring

private theorem integral_repulsion {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable (fun p : E₃ × E₃ => screenedState ζ p ^ 2 / ‖p.1 - p.2‖) ∧
      ∫ p : E₃ × E₃, screenedState ζ p ^ 2 / ‖p.1 - p.2‖ = 5 * ζ / 8 := by
  set V : E₃ → ℝ := fun x => 1 / ‖x‖ - Real.exp (-(2 * ζ * ‖x‖)) * (1 / ‖x‖ + ζ) with hV
  have e : ∀ p : E₃ × E₃, screenedState ζ p ^ 2 / ‖p.1 - p.2‖
      = hydrogenicOrbital ζ p.1 ^ 2 * (hydrogenicOrbital ζ p.2 ^ 2 / ‖p.1 - p.2‖) := fun p => by
    rw [screenedState, mul_pow, mul_div_assoc]
  have m : Measurable fun p : E₃ × E₃ => screenedState ζ p ^ 2 / ‖p.1 - p.2‖ := by
    unfold screenedState hydrogenicOrbital
    fun_prop
  have μ0 : 0 < 4 * ζ := by positivity
  -- the energy of the density `ψ₁²` in the potential of the density `ψ₂²`
  have i1 : Integrable fun x : E₃ => hydrogenicOrbital ζ x ^ 2 / ‖x‖ := integrable_sq_div_norm hζ
  have i2 : Integrable fun x : E₃ => Real.exp (-(4 * ζ * ‖x‖)) / ‖x‖ :=
    integrable_exp_neg_div_norm μ0
  have i3 : Integrable fun x : E₃ => Real.exp (-(4 * ζ * ‖x‖)) := by
    simpa using integrable_norm_pow_mul_exp_neg_norm μ0 0
  have split : ∀ x : E₃, hydrogenicOrbital ζ x ^ 2 * V x
      = hydrogenicOrbital ζ x ^ 2 / ‖x‖ - ζ ^ 3 / π * (Real.exp (-(4 * ζ * ‖x‖)) / ‖x‖)
        - ζ ^ 4 / π * Real.exp (-(4 * ζ * ‖x‖)) := fun x => by
    have ee : Real.exp (-(4 * ζ * ‖x‖))
        = Real.exp (-(2 * ζ * ‖x‖)) * Real.exp (-(2 * ζ * ‖x‖)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hV, sq_hydrogenicOrbital hζ, ee]
    ring
  have intV : Integrable fun x : E₃ => hydrogenicOrbital ζ x ^ 2 * V x := by
    simp only [split]
    exact (i1.sub (i2.const_mul _)).sub (i3.const_mul _)
  have valV : ∫ x : E₃, hydrogenicOrbital ζ x ^ 2 * V x = 5 * ζ / 8 := by
    have h3 := integral_norm_pow_mul_exp_neg_norm μ0 0
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_two, Nat.cast_ofNat] at h3
    have s := integral_sub (i1.sub (i2.const_mul (ζ ^ 3 / π))) (i3.const_mul (ζ ^ 4 / π))
    simp only [Pi.sub_apply] at s
    simp only [split]
    rw [s, integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_div_norm hζ, integral_exp_neg_div_norm μ0, h3]
    have := Real.pi_ne_zero
    have := hζ.ne'
    field_simp
    ring
  have inner : ∀ᵐ x : E₃, Integrable (fun y => screenedState ζ (x, y) ^ 2 / ‖x - y‖) ∧
      ∫ y, screenedState ζ (x, y) ^ 2 / ‖x - y‖ = hydrogenicOrbital ζ x ^ 2 * V x := by
    filter_upwards [Measure.ae_ne volume (0 : E₃)] with x hx
    obtain ⟨int, val⟩ := integral_potential hζ hx
    have e' : (fun y => screenedState ζ (x, y) ^ 2 / ‖x - y‖)
        = fun y => hydrogenicOrbital ζ x ^ 2 * (hydrogenicOrbital ζ y ^ 2 / ‖x - y‖) :=
      funext fun y => e (x, y)
    rw [e']
    exact ⟨int.const_mul _, by rw [integral_const_mul, val]⟩
  have int : Integrable fun p : E₃ × E₃ => screenedState ζ p ^ 2 / ‖p.1 - p.2‖ := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff m.aestronglyMeasurable).2
      ⟨inner.mono fun x h => h.1, intV.congr (inner.mono fun x h => ?_)⟩
    dsimp only
    rw [← h.2]
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨int, ?_⟩
  rw [Measure.volume_eq_prod] at int ⊢
  rw [integral_prod _ int, ← valV]
  exact integral_congr_ae (inner.mono fun x h => h.2)

/-- **The repulsion of the two electrons** in the trial state is `5ζ/8`. -/
theorem integral_repulsion_screenedState {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ p : E₃ × E₃, screenedState ζ p ^ 2 / ‖p.1 - p.2‖ = 5 * ζ / 8 :=
  (integral_repulsion hζ).2

private theorem norm_fderiv_orbital {ζ : ℝ} (hζ : 0 < ζ) {x : E₃} (hx : x ≠ 0) (c : ℝ) :
    ‖fderiv ℝ (fun y => hydrogenicOrbital ζ y * c) x‖ ^ 2
      = ζ ^ 2 * (hydrogenicOrbital ζ x * c) ^ 2 := by
  have n := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have e : (fun y : E₃ => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at n
  have d := (((n.const_mul ζ).neg.exp.const_mul √(ζ ^ 3 / π)).mul_const c)
  have f : HasFDerivAt (fun y => hydrogenicOrbital ζ y * c) _ x :=
    d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [hydrogenicOrbital, Pi.neg_apply])
  have two : ‖2 • innerSL ℝ x‖ = 2 * ‖x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by simp),
      Nat.cast_ofNat]
  have r0 := norm_pos_iff.2 hx
  rw [f.fderiv]
  simp only [Pi.neg_apply, norm_smul, norm_neg, two, Real.norm_eq_abs, abs_of_pos hζ,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (show 0 < 1 / (2 * ‖x‖) by positivity)]
  simp only [mul_pow, sq_abs, hydrogenicOrbital]
  have := r0.ne'
  field_simp

/-- **The energy of the trial state** is `ζ² - 2Zζ + 5ζ/8`, with an integrable density. -/
theorem twoElectronEnergy_screenedState (Z : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable (twoElectronEnergyDensity Z (screenedState ζ)) ∧
      twoElectronEnergy Z (screenedState ζ) = ζ ^ 2 - 2 * Z * ζ + 5 * ζ / 8 := by
  set u : E₃ → ℝ := fun x => hydrogenicOrbital ζ x ^ 2 with hu
  set w : E₃ → ℝ := fun x => hydrogenicOrbital ζ x ^ 2 / ‖x‖ with hw
  obtain ⟨ir, vr⟩ := integral_repulsion hζ
  have iu : Integrable u := integrable_sq_orbital hζ
  have iw : Integrable w := integrable_sq_div_norm hζ
  have vu : ∫ x, u x = 1 := integral_sq_hydrogenicOrbital hζ
  have vw : ∫ x, w x = ζ := integral_sq_div_norm hζ
  have iuu : Integrable fun p : E₃ × E₃ => u p.1 * u p.2 := iu.mul_prod iu
  have iwu : Integrable fun p : E₃ × E₃ => w p.1 * u p.2 := iw.mul_prod iu
  have iuw : Integrable fun p : E₃ × E₃ => u p.1 * w p.2 := iu.mul_prod iw
  have ae1 : ∀ᵐ p : E₃ × E₃, p.1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae (Measure.ae_ne volume 0)
  have ae2 : ∀ᵐ p : E₃ × E₃, p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae (Measure.ae_ne volume 0)
  have density : twoElectronEnergyDensity Z (screenedState ζ) =ᵐ[volume] fun p =>
      ζ ^ 2 * (u p.1 * u p.2) - Z * (w p.1 * u p.2) - Z * (u p.1 * w p.2)
        + screenedState ζ p ^ 2 / ‖p.1 - p.2‖ := by
    filter_upwards [ae1, ae2] with p h1 h2
    have c1 : (fun x => screenedState ζ (x, p.2))
        = fun x => hydrogenicOrbital ζ x * hydrogenicOrbital ζ p.2 :=
      funext fun x => by simp only [screenedState]
    have c2 : (fun y => screenedState ζ (p.1, y))
        = fun y => hydrogenicOrbital ζ y * hydrogenicOrbital ζ p.1 :=
      funext fun y => by simp only [screenedState, mul_comm]
    have d1 : ‖fderiv ℝ (fun x => screenedState ζ (x, p.2)) p.1‖ ^ 2
        = ζ ^ 2 * screenedState ζ p ^ 2 := by
      rw [c1, norm_fderiv_orbital hζ h1]
      simp only [screenedState]
    have d2 : ‖fderiv ℝ (fun y => screenedState ζ (p.1, y)) p.2‖ ^ 2
        = ζ ^ 2 * screenedState ζ p ^ 2 := by
      rw [c2, norm_fderiv_orbital hζ h2]
      simp only [screenedState, mul_comm]
    rw [twoElectronEnergyDensity, d1, d2]
    simp only [hu, hw, screenedState]
    ring
  have i1 := iuu.const_mul (ζ ^ 2)
  have i2 := iwu.const_mul Z
  have i3 := iuw.const_mul Z
  have s1 := i1.sub i2
  have s2 := s1.sub i3
  refine ⟨(s2.add ir).congr density.symm, ?_⟩
  rw [twoElectronEnergy, integral_congr_ae density]
  have a := integral_add s2 ir
  have b := integral_sub s1 i3
  have c := integral_sub i1 i2
  simp only [Pi.sub_apply] at a b c
  rw [a, b, c, vr]
  have p : ∀ f g : E₃ → ℝ, ∫ p : E₃ × E₃, f p.1 * g p.2 = (∫ x, f x) * ∫ x, g x :=
    fun f g => by rw [Measure.volume_eq_prod, integral_prod_mul]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, p u u, p w u, p u w, vu, vw]
  ring

/-- **The best screened charge** is `ζ = Z - 5/16`: the trial states reach `-(Z - 5/16)²` and
nothing lower. -/
theorem twoElectronEnergy_screened_min {Z ζ : ℝ} (hZ : 5 / 16 < Z) (hζ : 0 < ζ) :
    twoElectronEnergy Z (screenedState (Z - 5 / 16)) = -(Z - 5 / 16) ^ 2
      ∧ -(Z - 5 / 16) ^ 2 ≤ twoElectronEnergy Z (screenedState ζ) := by
  rw [(twoElectronEnergy_screenedState Z (sub_pos.2 hZ)).2,
    (twoElectronEnergy_screenedState Z hζ).2]
  exact ⟨by ring, by nlinarith [sq_nonneg (ζ - (Z - 5 / 16))]⟩

/-- A hydrogen-like atom with the nucleus of charge `Z` in atomic units. -/
def oneElectronAtom (Z : ℝ) : HydrogenAtom where
  hbar := 1
  mass := 1
  coupling := Z
  hbar_pos := one_pos
  mass_pos := one_pos

theorem groundStateEnergy_oneElectronAtom (Z : ℝ) :
    (oneElectronAtom Z).groundStateEnergy = -(Z ^ 2 / 2) := by
  simp only [HydrogenAtom.groundStateEnergy, oneElectronAtom]
  ring

/-- **Helium keeps its second electron**: the trial state with `ζ = 27/16` has a lower energy than
the helium ion, `-(27/16)² < -2`. -/
theorem helium_lt_ion :
    twoElectronEnergy 2 (screenedState (2 - 5 / 16))
      < (oneElectronAtom 2).groundStateEnergy := by
  rw [(twoElectronEnergy_screened_min (ζ := 1) (by norm_num) one_pos).1,
    groundStateEnergy_oneElectronAtom]
  norm_num

/-- For `Z = 1` no state of this form lies below the hydrogen atom. -/
theorem hydrogen_ion_not_shown {ζ : ℝ} (hζ : 0 < ζ) :
    (oneElectronAtom 1).groundStateEnergy < twoElectronEnergy 1 (screenedState ζ) := by
  refine lt_of_lt_of_le ?_ (twoElectronEnergy_screened_min (Z := 1) (by norm_num) hζ).2
  rw [groundStateEnergy_oneElectronAtom]
  norm_num

end PhysicsMath.QuantumMechanics.ManyElectrons
