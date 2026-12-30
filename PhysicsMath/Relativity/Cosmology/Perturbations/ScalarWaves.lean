module

public import PhysicsMath.Relativity.Cosmology.Perturbations.ScalarPerturbation

/-!
# Plane waves in a universe with a scalar field

For `Φ, Ψ, δφ ∝ cos (k z)` with `k ≠ 0` the equations of `ScalarPerturbation.lean` say `Φ = Ψ`
and, for the amplitudes,

- `Φ' + ℋΦ = ½ κ φ₀' δφ`
- `-k² Φ - 3ℋ (Φ' + ℋΦ) = ½ κ (-φ₀'²Φ + φ₀' δφ' + a² V' δφ)`
- `Φ'' + 3ℋ Φ' + (2ℋ' + ℋ²) Φ = ½ κ (-φ₀'²Φ + φ₀' δφ' - a² V' δφ)`

Where `φ₀' ≠ 0` they imply the equation of the perturbed field.

## Physical assumptions
- Einstein's equation, through the equations of `ScalarPerturbation.lean`.

## Inputs
As in `ScalarPerturbation.lean`. The equations are the first order in the perturbation of
Einstein's equation; for them the results are exact.

## Main definitions
- `IsScalarWaveSolution`

## Main results
- `scalarFirstOrder_wave_iff`: the equations of a plane wave
- `IsScalarBackground.field_equation`: `φ₀'' + 2ℋφ₀' + a² V' = 0`
- `IsScalarWaveSolution.field_equation`:
  `δφ'' + 2ℋ δφ' + k² δφ + a² V'' δφ = 4 φ₀' Φ' - 2 a² V' Φ`

## Not covered
The equations where `φ₀' = 0`.

## References
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {κ : ℝ} {V φ₀ : ℝ → ℝ}

/-! ### Plane waves -/

/-- The equations of the **amplitudes** of a plane wave `Φ = Ψ = A cos (k z)`, `δφ = D cos (k z)`,
on the times of the model. -/
structure IsScalarWaveSolution (a : ScaleFactor) (κ : ℝ) (V φ₀ : ℝ → ℝ) (k : ℝ) (A D : ℝ → ℝ) :
    Prop where
  /-- The amplitude of the potential is smooth. -/
  smooth_potential : ContDiffOn ℝ ∞ A a.times
  /-- The amplitude of the field is smooth. -/
  smooth_field : ContDiffOn ℝ ∞ D a.times
  /-- `A' + ℋ A = ½ κ φ₀' D`. -/
  momentum : ∀ η ∈ a.times, deriv A η + hubbleRate a η * A η = κ / 2 * deriv φ₀ η * D η
  /-- `-k² A - 3ℋ (A' + ℋ A) = ½ κ (-φ₀'² A + φ₀' D' + a² V' D)`. -/
  energy : ∀ η ∈ a.times, -(k ^ 2 * A η) - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)
    = κ / 2 * (-(deriv φ₀ η ^ 2 * A η) + deriv φ₀ η * deriv D η
      + a.toFun η ^ 2 * deriv V (φ₀ η) * D η)
  /-- `A'' + 3ℋ A' + (2ℋ' + ℋ²) A = ½ κ (-φ₀'² A + φ₀' D' - a² V' D)`. -/
  pressure : ∀ η ∈ a.times, deriv (deriv A) η + 3 * hubbleRate a η * deriv A η
      + (2 * deriv (hubbleRate a) η + hubbleRate a η ^ 2) * A η
    = κ / 2 * (-(deriv φ₀ η ^ 2 * A η) + deriv φ₀ η * deriv D η
      - a.toFun η ^ 2 * deriv V (φ₀ η) * D η)

variable {k η : ℝ} {A B D : ℝ → ℝ}

/-- **The first order of Einstein's equation for a plane wave** holds everywhere exactly if the two
potentials agree and the amplitudes solve `IsScalarWaveSolution`. -/
theorem scalarFirstOrder_wave_iff (hk : k ≠ 0) (hA : ContDiffOn ℝ ∞ A a.times)
    (hD : ContDiffOn ℝ ∞ D a.times) :
    (∀ η ∈ a.times, ∀ z, ScalarFirstOrder a κ V φ₀ (cosWave k A) (cosWave k B) (cosWave k D) η z)
      ↔ EqOn A B a.times ∧ IsScalarWaveSolution a κ V φ₀ k A D := by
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
    refine ⟨hAB, hA, hD, fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
    all_goals
      obtain ⟨d1, d2⟩ := eqd hAB
    · have h1 := (h η hη (Real.pi / 2 / k)).momentum
      have hz : k * (Real.pi / 2 / k) = Real.pi / 2 := by field_simp
      simp only [timeDeriv_cosWave, spaceDeriv_cosWave, sinWave, hz, Real.sin_pi_div_two,
        mul_one] at h1
      rw [← d1 hη] at h1
      refine mul_left_cancel₀ (neg_ne_zero.2 hk) ?_
      linear_combination h1
    · have h1 := (h η hη 0).energy
      simp only [e, timeDeriv_cosWave, cosWave, mul_zero, Real.cos_zero, mul_one] at h1
      rw [← d1 hη, ← hAB hη] at h1
      exact h1
    · have h1 := (h η hη 0).pressure
      simp only [e, timeDeriv_cosWave, cosWave, mul_zero, Real.cos_zero, mul_one] at h1
      rw [← d1 hη, ← d2 hη, ← hAB hη] at h1
      linear_combination h1
  · rintro ⟨hAB, h⟩ η hη z
    obtain ⟨d1, d2⟩ := eqd hAB
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e, cosWave, hAB hη]
    · simp only [timeDeriv_cosWave, spaceDeriv_cosWave, sinWave, ← d1 hη]
      linear_combination (-(k * Real.sin (k * z))) * h.momentum η hη
    · simp only [e, timeDeriv_cosWave, cosWave, ← d1 hη, ← hAB hη]
      linear_combination Real.cos (k * z) * h.energy η hη
    · simp only [e, timeDeriv_cosWave, cosWave, ← d1 hη, ← d2 hη, ← hAB hη]
      linear_combination Real.cos (k * z) * h.pressure η hη

/-- **The field equation of the background**, `φ₀'' + 2ℋ φ₀' + a² V'(φ₀) = 0`, follows from the
Friedmann equations where `φ₀' ≠ 0`. -/
theorem IsScalarBackground.field_equation (hb : IsScalarBackground a κ V φ₀) (hκ : κ ≠ 0)
    (hη : η ∈ a.times) (hf : deriv φ₀ η ≠ 0) :
    deriv (deriv φ₀) η + 2 * hubbleRate a η * deriv φ₀ η
      + a.toFun η ^ 2 * deriv V (φ₀ η) = 0 := by
  have hφ : HasDerivAt φ₀ (deriv φ₀ η) η :=
    ((hb.smooth.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  have hφ' : HasDerivAt (deriv φ₀) (deriv (deriv φ₀) η) η :=
    (((hb.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl).contDiffAt
      (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  have hH : HasDerivAt (hubbleRate a) (deriv (hubbleRate a) η) η :=
    (hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt
  have hV := (hb.differentiable η hη).hasDerivAt.comp η hφ
  have h1 := (hH.pow 2).const_mul 3
  have h2 := (((hφ'.pow 2).div_const 2).add (((a.hasDerivAt hη).pow 2).mul hV)).const_mul κ
  have e : (fun s => 3 * hubbleRate a s ^ 2)
      =ᶠ[𝓝 η] fun s => κ * (deriv φ₀ s ^ 2 / 2 + a.toFun s ^ 2 * V (φ₀ s)) :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) hb.first
  have h := h1.unique (h2.congr_of_eventuallyEq e)
  have hH' : deriv a.toFun η = hubbleRate a η * a.toFun η :=
    (div_mul_cancel₀ _ (a.ne_zero hη)).symm
  simp only [Function.comp_apply, Pi.pow_apply] at h
  rw [hH'] at h
  refine mul_left_cancel₀ (mul_ne_zero hκ hf) ?_
  push_cast at h
  linear_combination (-1 : ℝ) * h + (2 * hubbleRate a η) * hb.first η hη
    - (6 * hubbleRate a η) * hb.second η hη

/-- **The equation of the perturbed field**, `δφ'' + 2ℋ δφ' + k² δφ + a² V'' δφ = 4 φ₀' Φ'
- 2 a² V' Φ`, follows from Einstein's equation to first order where `φ₀' ≠ 0`. -/
theorem IsScalarWaveSolution.field_equation (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsScalarBackground a κ V φ₀) (hκ : κ ≠ 0) (hη : η ∈ a.times) (hf : deriv φ₀ η ≠ 0)
    {V'' : ℝ} (hV : HasDerivAt (deriv V) V'' (φ₀ η)) :
    deriv (deriv D) η + 2 * hubbleRate a η * deriv D η + k ^ 2 * D η
        + a.toFun η ^ 2 * V'' * D η
      = 4 * deriv φ₀ η * deriv A η - 2 * a.toFun η ^ 2 * deriv V (φ₀ η) * A η := by
  have d1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g a.times → HasDerivAt g (deriv g η) η := fun hg =>
    ((hg.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  have d2 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g a.times →
      HasDerivAt (deriv g) (deriv (deriv g) η) η := fun hg =>
    d1 (hg.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl)
  have hH : HasDerivAt (hubbleRate a) (deriv (hubbleRate a) η) η :=
    (hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt
  have hφ := d1 hb.smooth
  have hφ' := d2 hb.smooth
  have hA := d1 h.smooth_potential
  have hA' := d2 h.smooth_potential
  have hD := d1 h.smooth_field
  have hD' := d2 h.smooth_field
  -- the derivative of the energy equation
  have hl := ((hA.const_mul (k ^ 2)).neg).sub
    ((hH.const_mul 3).mul (hA'.add (hH.mul hA)))
  have hr := (((((hφ'.pow 2).mul hA).neg).add (hφ'.mul hD')).add
    ((((a.hasDerivAt hη).pow 2).mul (hV.comp η hφ)).mul hD)).const_mul (κ / 2)
  have e : (fun s => -(k ^ 2 * A s)
        - 3 * hubbleRate a s * (deriv A s + hubbleRate a s * A s))
      =ᶠ[𝓝 η] fun s => κ / 2 * (-(deriv φ₀ s ^ 2 * A s) + deriv φ₀ s * deriv D s
        + a.toFun s ^ 2 * deriv V (φ₀ s) * D s) :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) h.energy
  have key := hl.unique (hr.congr_of_eventuallyEq e)
  have hH' : deriv a.toFun η = hubbleRate a η * a.toFun η :=
    (div_mul_cancel₀ _ (a.ne_zero hη)).symm
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply] at key
  rw [hH'] at key
  push_cast at key
  have hfield := hb.field_equation hκ hη hf
  have h2 := hb.second η hη
  have hm := h.momentum η hη
  have he := h.energy η hη
  have hp := h.pressure η hη
  refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero hκ two_ne_zero) hf) ?_
  have ef : deriv (deriv φ₀) η = -(2 * hubbleRate a η * deriv φ₀ η)
      - a.toFun η ^ 2 * deriv V (φ₀ η) := by linear_combination hfield
  have eH : deriv (hubbleRate a) η = hubbleRate a η ^ 2 - κ / 2 * deriv φ₀ η ^ 2 := by
    linear_combination -h2
  rw [ef, eH] at key
  rw [eH] at hp
  linear_combination (-1 : ℝ) * key - k ^ 2 * hm - 4 * hubbleRate a η * he
    - 3 * hubbleRate a η * (hp - he)

/-- **The pressure equation follows** from the momentum and the energy equation where `φ₀' ≠ 0`. -/
theorem IsScalarWaveSolution.of_momentum_energy (hb : IsScalarBackground a κ V φ₀) (hκ : κ ≠ 0)
    (hf : ∀ η ∈ a.times, deriv φ₀ η ≠ 0) (hA : ContDiffOn ℝ ∞ A a.times)
    (hD : ContDiffOn ℝ ∞ D a.times)
    (momentum : ∀ η ∈ a.times,
      deriv A η + hubbleRate a η * A η = κ / 2 * deriv φ₀ η * D η)
    (energy : ∀ η ∈ a.times,
      -(k ^ 2 * A η) - 3 * hubbleRate a η * (deriv A η + hubbleRate a η * A η)
        = κ / 2 * (-(deriv φ₀ η ^ 2 * A η) + deriv φ₀ η * deriv D η
          + a.toFun η ^ 2 * deriv V (φ₀ η) * D η)) :
    IsScalarWaveSolution a κ V φ₀ k A D := by
  refine ⟨hA, hD, momentum, energy, fun η hη => ?_⟩
  have d1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g a.times → HasDerivAt g (deriv g η) η := fun hg =>
    ((hg.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  have hH : HasDerivAt (hubbleRate a) (deriv (hubbleRate a) η) η :=
    (hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt
  have hl := (d1 (hA.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl)).add (hH.mul (d1 hA))
  have hr := ((d1 (hb.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl)).const_mul
    (κ / 2)).mul (d1 hD)
  have e : (fun s => deriv A s + hubbleRate a s * A s)
      =ᶠ[𝓝 η] fun s => κ / 2 * deriv φ₀ s * D s :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) momentum
  have key := hl.unique (hr.congr_of_eventuallyEq e)
  have ef : deriv (deriv φ₀) η = -(2 * hubbleRate a η * deriv φ₀ η)
      - a.toFun η ^ 2 * deriv V (φ₀ η) := by
    linear_combination hb.field_equation hκ hη (hf η hη)
  have eH : deriv (hubbleRate a) η = hubbleRate a η ^ 2 - κ / 2 * deriv φ₀ η ^ 2 := by
    linear_combination -hb.second η hη
  rw [ef, eH] at key
  rw [eH]
  linear_combination key + 2 * hubbleRate a η * momentum η hη

end PhysicsMath.Relativity.Cosmology
