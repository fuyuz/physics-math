module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Relativity.Cosmology.Perturbations.CurvaturePerturbation
public import PhysicsMath.Relativity.Cosmology.Perturbations.FluidPerturbation

/-!
# Plane waves in a fluid, and the conserved curvature perturbation

For perturbations without a change of the entropy, `δp = c² δρ` with `c² = p'/ρ'`, and a plane
wave `Φ, Ψ, δρ ∝ cos (k z)`, `v ∝ sin (k z)` with `k ≠ 0`, the equations of
`FluidPerturbation.lean` say `Φ = Ψ`, give `δρ` and `v` in terms of `Φ`, and leave

`Φ'' + 3ℋ (1 + c²) Φ' + (c² k² + 2ℋ' + (1 + 3c²) ℋ²) Φ = 0`.

The combination `ℛ = Φ + ℋ (Φ' + ℋΦ)/(ℋ² - ℋ')` obeys `ℛ' = -c² k² ℋ Φ/(ℋ² - ℋ')`: it is
constant for `k = 0` through every change of the matter, as long as `ρ + p ≠ 0`. For a scalar
field it is the `ℛ` of `CurvaturePerturbation.lean`.

## Physical assumptions
- Einstein's equation, through the equations of `FluidPerturbation.lean`.

## Inputs
As in `FluidPerturbation.lean`; the perturbations do not change the entropy, `δp = c² δρ`. The
results are exact for the equations of first order.

## Main definitions
- `IsFluidPotential`, `IsFluidWaveSolution`
- `fluidCurvature`: `ℛ`

## Main results
- `fluidFirstOrder_wave_iff`
- `IsFluidWaveSolution.isFluidPotential`, `IsFluidPotential.exists_waveSolution`
- `IsFluidPotential.hasDerivAt_curvature`, `IsFluidPotential.curvature_eq_of_wavenumber_zero`
- `IsScalarWaveSolution.fluidCurvature_eq`

## Not covered
Entropy perturbations.

## References
- J. M. Bardeen, P. J. Steinhardt, M. S. Turner, *Spontaneous creation of almost scale-free density
  perturbations in an inflationary universe*, Phys. Rev. D 28, 679 (1983)
- H. Kodama, M. Sasaki, *Cosmological Perturbation Theory*, Prog. Theor. Phys. Suppl. 78, 1 (1984)
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set

namespace PhysicsMath.Relativity.Cosmology

/-- `A` solves the **equation of the potential** of a wave of wave number `k` in a fluid,
`A'' + 3ℋ (1 + c²) A' + (c² k² + 2ℋ' + (1 + 3c²) ℋ²) A = 0`. -/
def IsFluidPotential (a : ScaleFactor) (c2 : ℝ → ℝ) (k : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ η ∈ a.times, DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η ∧
    deriv (deriv A) η + 3 * hubbleRate a η * (1 + c2 η) * deriv A η
      + (c2 η * k ^ 2 + 2 * deriv (hubbleRate a) η + (1 + 3 * c2 η) * hubbleRate a η ^ 2) * A η = 0

/-- The equations of the **amplitudes** of a plane wave `Φ = Ψ = A cos (k z)`, `δρ = E cos (k z)`,
`δp = c² δρ`, `v = W sin (k z)` in a fluid. -/
structure IsFluidWaveSolution (a : ScaleFactor) (κ : ℝ) (ρ pr c2 : ℝ → ℝ) (k : ℝ)
    (A E W : ℝ → ℝ) : Prop where
  /-- The amplitude of the potential is smooth. -/
  smooth : ContDiffOn ℝ ∞ A a.times
  /-- `-k² A - 3ℋ (A' + ℋA) = ½ κ a² E`. -/
  energy : ∀ η ∈ a.times, -(k ^ 2 * A η) - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)
    = κ / 2 * (a.toFun η ^ 2 * E η)
  /-- `k (A' + ℋA) = ½ κ a² (ρ + p) W`. -/
  momentum : ∀ η ∈ a.times, k * (deriv A η + hubbleRate a η * A η)
    = κ / 2 * (a.toFun η ^ 2 * (ρ η + pr η)) * W η
  /-- `A'' + 3ℋ A' + (2ℋ' + ℋ²) A = ½ κ a² c² E`. -/
  pressure : ∀ η ∈ a.times, deriv (deriv A) η + 3 * hubbleRate a η * deriv A η
      + (2 * deriv (hubbleRate a) η + hubbleRate a η ^ 2) * A η
    = κ / 2 * (a.toFun η ^ 2 * (c2 η * E η))

/-- The **curvature perturbation** `ℛ = Φ + ℋ (Φ' + ℋΦ)/(ℋ² - ℋ')` of the potential. -/
noncomputable def fluidCurvature (a : ScaleFactor) (A : ℝ → ℝ) (η : ℝ) : ℝ :=
  A η + hubbleRate a η * (deriv A η + hubbleRate a η * A η)
    / (hubbleRate a η ^ 2 - deriv (hubbleRate a) η)

variable {a : ScaleFactor} {κ k η : ℝ} {ρ pr c2 A B E W D : ℝ → ℝ} {V φ₀ : ℝ → ℝ}

private theorem differentiable_of_smooth (hA : ContDiffOn ℝ ∞ A a.times) (hη : η ∈ a.times) :
    DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η :=
  ⟨(hA.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp),
    ((hA.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl).contDiffAt
      (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)⟩

/-- **The first order of Einstein's equation for a plane wave in a fluid** holds everywhere exactly
if the two potentials agree and the amplitudes solve `IsFluidWaveSolution`. -/
theorem fluidFirstOrder_wave_iff (hk : k ≠ 0) (hA : ContDiffOn ℝ ∞ A a.times) :
    (∀ η ∈ a.times, ∀ z, FluidFirstOrder a κ ρ pr (cosWave k A) (cosWave k B) (cosWave k E)
        (cosWave k fun η => c2 η * E η) (sinWave k W) η z)
      ↔ EqOn A B a.times ∧ IsFluidWaveSolution a κ ρ pr c2 k A E W := by
  have e : ∀ C : ℝ → ℝ, spaceDeriv (spaceDeriv (cosWave k C))
      = cosWave k fun η => -(k ^ 2 * C η) := fun C => by
    rw [spaceDeriv_cosWave, spaceDeriv_sinWave]
    congr 1
    funext η
    ring
  have eqd : EqOn A B a.times → EqOn (deriv A) (deriv B) a.times ∧
      EqOn (deriv (deriv A)) (deriv (deriv B)) a.times := fun h => by
    have h1 : EqOn (deriv A) (deriv B) a.times := h.deriv a.isOpen_times
    exact ⟨h1, h1.deriv a.isOpen_times⟩
  constructor
  · intro h
    have hAB : EqOn A B a.times := fun η hη => by
      have h1 := (h η hη 0).anisotropy
      simp only [e, cosWave, mul_zero, Real.cos_zero, mul_one, neg_inj] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hk) h1
    obtain ⟨d1, d2⟩ := eqd hAB
    refine ⟨hAB, hA, fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
    · have h1 := (h η hη 0).energy
      simp only [e, timeDeriv_cosWave, cosWave, mul_zero, Real.cos_zero, mul_one] at h1
      rw [← d1 hη, ← hAB hη] at h1
      exact h1
    · have h1 := (h η hη (Real.pi / 2 / k)).momentum
      have hz : k * (Real.pi / 2 / k) = Real.pi / 2 := by field_simp
      simp only [timeDeriv_cosWave, spaceDeriv_cosWave, sinWave, hz, Real.sin_pi_div_two,
        mul_one] at h1
      rw [← d1 hη] at h1
      linear_combination -h1
    · have h1 := (h η hη 0).pressure
      simp only [e, timeDeriv_cosWave, cosWave, mul_zero, Real.cos_zero, mul_one] at h1
      rw [← d1 hη, ← d2 hη, ← hAB hη] at h1
      linear_combination h1
  · rintro ⟨hAB, h⟩ η hη z
    obtain ⟨d1, d2⟩ := eqd hAB
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e, cosWave, hAB hη]
    · simp only [timeDeriv_cosWave, spaceDeriv_cosWave, sinWave, ← d1 hη]
      linear_combination (-Real.sin (k * z)) * h.momentum η hη
    · simp only [e, timeDeriv_cosWave, cosWave, ← d1 hη, ← hAB hη]
      linear_combination Real.cos (k * z) * h.energy η hη
    · simp only [e, timeDeriv_cosWave, cosWave, ← d1 hη, ← d2 hη, ← hAB hη]
      linear_combination Real.cos (k * z) * h.pressure η hη

/-- **The equation of the potential** follows from the energy and the pressure equation. -/
theorem IsFluidWaveSolution.isFluidPotential (h : IsFluidWaveSolution a κ ρ pr c2 k A E W) :
    IsFluidPotential a c2 k A := fun η hη => by
  obtain ⟨d1, d2⟩ := differentiable_of_smooth h.smooth hη
  exact ⟨d1, d2, by linear_combination h.pressure η hη - c2 η * h.energy η hη⟩

/-- **Every smooth solution of the equation of the potential is a perturbation**: there are a
density and a velocity that solve all equations with it. -/
theorem IsFluidPotential.exists_waveSolution (h : IsFluidPotential a c2 k A) (hκ : κ ≠ 0)
    (hρ : ∀ η ∈ a.times, ρ η + pr η ≠ 0) (hA : ContDiffOn ℝ ∞ A a.times) :
    ∃ E W, IsFluidWaveSolution a κ ρ pr c2 k A E W := by
  refine ⟨fun η => 2 * (-(k ^ 2 * A η)
      - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)) / (κ * a.toFun η ^ 2),
    fun η => 2 * k * (deriv A η + hubbleRate a η * A η)
      / (κ * (a.toFun η ^ 2 * (ρ η + pr η))), hA, fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  all_goals have ha := a.ne_zero hη
  · field_simp
  · have := hρ η hη
    field_simp
  · have e : κ / 2 * (a.toFun η ^ 2 * (c2 η * (2 * (-(k ^ 2 * A η)
          - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)) / (κ * a.toFun η ^ 2))))
        = c2 η * (-(k ^ 2 * A η)
          - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)) := by
      field_simp
    rw [e]
    linear_combination (h η hη).2.2

/-- **The rate of change of the curvature perturbation**: `ℛ' = -c² k² ℋ A/(ℋ² - ℋ')`. -/
theorem IsFluidPotential.hasDerivAt_curvature (h : IsFluidPotential a c2 k A)
    (hb : IsFluidBackground a κ ρ pr c2) (hκ : κ ≠ 0) (hρ : ρ η + pr η ≠ 0)
    (hη : η ∈ a.times) :
    HasDerivAt (fluidCurvature a A)
      (-(c2 η * k ^ 2 * hubbleRate a η * A η)
        / (hubbleRate a η ^ 2 - deriv (hubbleRate a) η)) η := by
  obtain ⟨d1, d2, ode⟩ := h η hη
  have hA := d1.hasDerivAt
  have hA' := d2.hasDerivAt
  have hH : HasDerivAt (hubbleRate a) (deriv (hubbleRate a) η) η :=
    (hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt
  set N := fun s => hubbleRate a s ^ 2 - deriv (hubbleRate a) s with hNdef
  have hN : N η = κ / 2 * (a.toFun η ^ 2 * (ρ η + pr η)) := hb.second η hη
  have hN0 : N η ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (div_ne_zero hκ two_ne_zero)
      (mul_ne_zero (pow_ne_zero 2 (a.ne_zero hη)) hρ)
  -- `N' = -ℋ (1 + 3c²) N`
  have hdN : HasDerivAt N (-(hubbleRate a η * (1 + 3 * c2 η) * N η)) η := by
    have e : N =ᶠ[𝓝 η] fun s => κ / 2 * (a.toFun s ^ 2 * (ρ s + pr s)) :=
      Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) hb.second
    refine (((((a.hasDerivAt hη).pow 2).mul
      ((hb.differentiable η hη).hasDerivAt.add (hb.sound η hη))).const_mul
      (κ / 2)).congr_of_eventuallyEq e).congr_deriv ?_
    have ea : deriv a.toFun η = hubbleRate a η * a.toFun η :=
      (div_mul_cancel₀ _ (a.ne_zero hη)).symm
    rw [hN, hb.deriv_density hκ hη]
    simp only [Pi.pow_apply, Pi.add_apply]
    rw [ea]
    push_cast
    ring
  refine (hA.add ((hH.mul (hA'.add (hH.mul hA))).div hdN hN0)).congr_deriv ?_
  have eH : deriv (hubbleRate a) η = hubbleRate a η ^ 2 - N η := by
    simp only [hNdef]
    ring
  change _ = -(c2 η * k ^ 2 * hubbleRate a η * A η) / N η
  have eA : deriv (deriv A) η = -(3 * hubbleRate a η * (1 + c2 η) * deriv A η)
      - (c2 η * k ^ 2 + 2 * deriv (hubbleRate a) η + (1 + 3 * c2 η) * hubbleRate a η ^ 2)
        * A η := by linear_combination ode
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [eA, eH]
  field_simp
  ring

/-- **For `k = 0` the curvature perturbation is constant**, through every change of the matter with
`ρ + p ≠ 0`. -/
theorem IsFluidPotential.curvature_eq_of_wavenumber_zero (h : IsFluidPotential a c2 0 A)
    (hb : IsFluidBackground a κ ρ pr c2) (hκ : κ ≠ 0) {I : Set ℝ} (hρ : ∀ s ∈ I, ρ s + pr s ≠ 0)
    (hI : IsOpen I) (hI' : IsPreconnected I) (hsub : I ⊆ a.times) {η₁ η₂ : ℝ}
    (h1 : η₁ ∈ I) (h2 : η₂ ∈ I) : fluidCurvature a A η₁ = fluidCurvature a A η₂ := by
  have hd : ∀ s ∈ I, HasDerivAt (fluidCurvature a A) 0 s := fun s hs => by
    refine (h.hasDerivAt_curvature hb hκ (hρ s hs) (hsub hs)).congr_deriv ?_
    ring
  exact hI.is_const_of_deriv_eq_zero hI'
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
    h1 h2

/-- **For a scalar field `ℛ` of the fluid formula is `Φ + (ℋ/φ₀') δφ`.** -/
theorem IsScalarWaveSolution.fluidCurvature_eq (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsRollingBackground a κ V φ₀) (hη : η ∈ a.times) :
    fluidCurvature a A η = curvaturePerturbation a φ₀ A D η := by
  have hf := hb.rolling η hη
  have hκ := hb.coupling_ne
  rw [fluidCurvature, curvaturePerturbation, h.momentum η hη, hb.second η hη]
  field_simp

end PhysicsMath.Relativity.Cosmology
