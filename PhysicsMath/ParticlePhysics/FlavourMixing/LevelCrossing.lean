module

public import PhysicsMath.ParticlePhysics.FlavourMixing.SolarNeutrinos
public import PhysicsMath.QuantumMechanics.LandauZener.Sweep

/-!
# Level crossing of neutrinos beyond the adiabatic limit

In matter whose potential for the electron neutrino changes linearly along the path,
`A(s) = A₀ + α s` with `α ≠ 0`, the two-flavour Hamiltonian is a linear sweep with the speed `α`
and the coupling `Δ sin 2θ / 2`; the resonance is at `A = Δ cos 2θ`. A neutrino that starts in a
flavour state at `s → -∞` is found in the same flavour at `s → +∞` with the probability of Parke
`P_c = e^(-π γ/2)`, `γ = Δ² sin² 2θ / (ħ |α|)`. Since the matter is infinitely dense at both ends,
with opposite signs, the flavour states are there the levels in matter, and the electron neutrino
goes from one level to the other one: `P_c` is the probability to change the level. It is one
without mixing, where every neutrino crosses, and it vanishes for `γ → ∞`, which is the adiabatic
conversion of `SolarNeutrinos.lean`.

## Physical assumptions
The Schrödinger equation with the Hamiltonian `matterHamiltonian`, whose potential depends on the
position `s` (the time of flight), and the Born rule. The potential is an input.

## Main definitions
- `IsMatterFlight ħ Δ θ A ψ`: the equation along the path
- `crossingParameter ħ Δ θ α`: `γ`
- `crossingProbability ħ Δ θ α`: `P_c = e^(-π γ/2)`

## Main results
- `IsMatterFlight.tendsto_flavour`: **Parke's probability of level crossing**
- `exists_isMatterFlight_start`: such solutions exist
- `isMatterFlight_propagator`: the propagator of the solar Hamiltonian gives solutions
- `crossingParameter_eq_parke`: `γ = Δ sin² 2θ / (ħ cos 2θ |A'/A|)` at the resonance

## Not covered
Potentials that are not linear, such as the exponential profile of the sun, the average over the
place of production and the energies, more than two flavours.

## References
- S. J. Parke, *Nonadiabatic level crossing in resonant neutrino oscillations*, Phys. Rev. Lett.
  57, 1275 (1986)
- W. C. Haxton, *Adiabatic Conversion of Solar Neutrinos*, Phys. Rev. Lett. 57, 1271 (1986)
-/

@[expose] public section

open Matrix Complex Filter PhysicsMath.QuantumMechanics.LandauZener
open PhysicsMath.StatisticalMechanics.LinearResponse
open scoped Topology

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ħ Δ θ A₀ α : ℝ} {A : ℝ → ℝ} {ψ : ℝ → Fin 2 → ℂ}

/-- The Schrödinger equation `iħ ψ' = H(s) ψ` of two flavours along the path, in matter with the
potential `A s` for the electron neutrino. `ψ s 0` is the amplitude of `ν_e`. -/
def IsMatterFlight (ħ Δ θ : ℝ) (A : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ s i, HasDerivAt (fun s => ψ s i)
    (-(I / ħ) * (matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0] *ᵥ ψ s) i) s

/-- The parameter `γ = Δ² sin² 2θ / (ħ |α|)` of the crossing. -/
noncomputable def crossingParameter (ħ Δ θ α : ℝ) : ℝ :=
  (Δ * Real.sin (2 * θ)) ^ 2 / (ħ * |α|)

/-- **Parke's probability** `e^(-π γ/2)` to change the level in matter. -/
noncomputable def crossingProbability (ħ Δ θ α : ℝ) : ℝ :=
  Real.exp (-(Real.pi * crossingParameter ħ Δ θ α / 2))

theorem sweepProbability_eq_crossingProbability (ħ Δ θ α : ℝ) :
    sweepProbability ħ α (Δ * Real.sin (2 * θ) / 2 : ℝ) = crossingProbability ħ Δ θ α := by
  rw [sweepProbability, crossingProbability, crossingParameter, norm_real, Real.norm_eq_abs,
    sq_abs]
  congr 1
  ring

/-- The position of the resonance `A₀ + α s = Δ cos 2θ`. -/
noncomputable def resonancePosition (Δ θ A₀ α : ℝ) : ℝ := (Δ * Real.cos (2 * θ) - A₀) / α

/-- The entries of the Hamiltonian in matter. -/
private theorem matterHamiltonian_rotation_two (Δ θ a : ℝ) :
    matterHamiltonian (rotation θ) ![0, Δ] ![a, 0]
      = !![((Δ * Real.sin θ ^ 2 + a : ℝ) : ℂ), ((Δ * (Real.sin θ * Real.cos θ) : ℝ) : ℂ);
        ((Δ * (Real.sin θ * Real.cos θ) : ℝ) : ℂ), ((Δ * Real.cos θ ^ 2 : ℝ) : ℂ)] := by
  rw [matterHamiltonian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotation, Matrix.add_apply, Matrix.mul_apply (M := _ * diagonal _),
      mul_diagonal, conjTranspose_apply, Fin.sum_univ_two, diagonal_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, star_def,
      map_neg, conj_ofReal, ofReal_zero, mul_zero, zero_mul, add_zero, zero_add, Fin.reduceEq,
      ite_true, ite_false] <;>
    push_cast <;> ring

/-- Measured from the resonance, the flight through the linear potential is a linear sweep. -/
private theorem isLinearSweep_of_flight (hα : α ≠ 0)
    (h : IsMatterFlight ħ Δ θ (fun s => A₀ + α * s) ψ) :
    IsLinearSweep ħ α (Δ * Real.sin (2 * θ) / 2 : ℝ)
      (fun t => (Δ + (A₀ + α * (t + resonancePosition Δ θ A₀ α))) / 2)
      (fun t => ψ (t + resonancePosition Δ θ A₀ α) 0)
      (fun t => ψ (t + resonancePosition Δ θ A₀ α) 1) := by
  set s₀ := resonancePosition Δ θ A₀ α with hs₀
  have hres : α * s₀ = Δ * Real.cos (2 * θ) - A₀ := mul_div_cancel₀ _ hα
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hp : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h00 : ∀ t, (Δ + (A₀ + α * (t + s₀))) / 2 + α * t / 2
      = Δ * Real.sin θ ^ 2 + (A₀ + α * (t + s₀)) := fun t => by
    linear_combination (-(1 : ℝ) / 2) * hres - Δ / 2 * hcos - Δ / 2 * hp
  have h11 : ∀ t, (Δ + (A₀ + α * (t + s₀))) / 2 - α * t / 2 = Δ * Real.cos θ ^ 2 := fun t => by
    linear_combination (1 : ℝ) / 2 * hres + Δ / 2 * hcos - Δ / 2 * hp
  have h01 : Δ * Real.sin (2 * θ) / 2 = Δ * (Real.sin θ * Real.cos θ) := by
    rw [hsin]
    ring
  have hd : ∀ (i : Fin 2) t, HasDerivAt (fun t => ψ (t + s₀) i)
      (-(I / ħ) * (matterHamiltonian (rotation θ) ![0, Δ] ![A₀ + α * (t + s₀), 0]
        *ᵥ ψ (t + s₀)) i) t := fun i t => (h (t + s₀) i).comp_add_const t s₀
  refine ⟨fun t => (hd 0 t).congr_deriv ?_, fun t => (hd 1 t).congr_deriv ?_⟩
  · have e := congrArg ofReal (h00 t)
    rw [matterHamiltonian_rotation_two, h01]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    push_cast at e ⊢
    rw [← e]
  · have e := congrArg ofReal (h11 t)
    rw [matterHamiltonian_rotation_two, h01, conj_ofReal]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    push_cast at e ⊢
    rw [← e]

namespace IsMatterFlight

/-- **Parke's formula for the level crossing**: a neutrino that starts in the flavour `β` at
`s → -∞` (the amplitude of the other flavour `β'` vanishes there) is found in the flavour `β` at
`s → +∞` with the probability `e^(-π γ/2)`, and in the other one with `1 - e^(-π γ/2)`. -/
theorem tendsto_flavour (h : IsMatterFlight ħ Δ θ (fun s => A₀ + α * s) ψ) (hħ : 0 < ħ)
    (hα : α ≠ 0) {β β' : Fin 2} (hβ : β ≠ β') (h0 : Tendsto (fun s => ψ s β') atBot (𝓝 0))
    (hn : ‖ψ 0 0‖ ^ 2 + ‖ψ 0 1‖ ^ 2 = 1) :
    Tendsto (fun s => ‖ψ s β‖ ^ 2) atTop (𝓝 (crossingProbability ħ Δ θ α)) ∧
      Tendsto (fun s => ‖ψ s β'‖ ^ 2) atTop (𝓝 (1 - crossingProbability ħ Δ θ α)) := by
  set s₀ := resonancePosition Δ θ A₀ α with hs₀
  have hc := isLinearSweep_of_flight hα h
  rw [← hs₀] at hc
  have hE : Continuous fun t : ℝ => (Δ + (A₀ + α * (t + s₀))) / 2 := by fun_prop
  have hn' : ‖ψ (0 + s₀) 0‖ ^ 2 + ‖ψ (0 + s₀) 1‖ ^ 2 = 1 := by
    have e := hc.norm_eq (-s₀) 0
    rw [neg_add_cancel] at e
    rw [← e, hn]
  have hbot : ∀ i, Tendsto (fun s => ψ s i) atBot (𝓝 0) →
      Tendsto (fun t => ψ (t + s₀) i) atBot (𝓝 0) := fun i hi =>
    hi.comp (tendsto_atBot_add_const_right _ s₀ tendsto_id)
  have hback : ∀ (i : Fin 2) (p : ℝ), Tendsto (fun t => ‖ψ (t + s₀) i‖ ^ 2) atTop (𝓝 p) →
      Tendsto (fun s => ‖ψ s i‖ ^ 2) atTop (𝓝 p) := fun i p hp =>
    (hp.comp (tendsto_atTop_add_const_right _ (-s₀) tendsto_id)).congr fun s => by
      rw [Function.comp_apply, id_eq, neg_add_cancel_right]
  rw [← sweepProbability_eq_crossingProbability]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : β = 0 ∧ β' = 1 ∨ β = 1 ∧ β' = 0 := by
    fin_cases β <;> fin_cases β' <;> simp_all
  · have r := hc.tendsto_of_start_first hħ hα hE (hbot 1 h0) hn'
    exact ⟨hback _ _ r.1, hback _ _ r.2⟩
  · have r := hc.tendsto_of_start_second hħ hα hE (hbot 0 h0) hn'
    exact ⟨hback _ _ r.1, hback _ _ r.2⟩

end IsMatterFlight

/-- **A neutrino produced as `ν_e` far before the resonance exists** as a solution. -/
theorem exists_isMatterFlight_start (hħ : 0 < ħ) (Δ θ A₀ : ℝ) (hα : α ≠ 0) :
    ∃ ψ, IsMatterFlight ħ Δ θ (fun s => A₀ + α * s) ψ ∧
      Tendsto (fun s => ψ s 1) atBot (𝓝 0) ∧ ‖ψ 0 0‖ ^ 2 + ‖ψ 0 1‖ ^ 2 = 1 := by
  set s₀ := resonancePosition Δ θ A₀ α with hs₀
  obtain ⟨χ₁, χ₂, hχ, h0, hn⟩ := exists_isLinearSweep_start_first hħ hα
    (Δ * Real.sin (2 * θ) / 2 : ℝ)
    (E₀ := fun t => (Δ + (A₀ + α * (t + s₀))) / 2) (by fun_prop)
  refine ⟨fun s => ![χ₁ (s - s₀), χ₂ (s - s₀)], ?_, ?_, ?_⟩
  · have hres : α * s₀ = Δ * Real.cos (2 * θ) - A₀ := mul_div_cancel₀ _ hα
    have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hp : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h01 : Δ * Real.sin (2 * θ) / 2 = Δ * (Real.sin θ * Real.cos θ) := by
      rw [Real.sin_two_mul]
      ring
    have h00 : ∀ s, (Δ + (A₀ + α * (s - s₀ + s₀))) / 2 + α * (s - s₀) / 2
        = Δ * Real.sin θ ^ 2 + (A₀ + α * s) := fun s => by
      linear_combination (-(1 : ℝ) / 2) * hres - Δ / 2 * hcos - Δ / 2 * hp
    have h11 : ∀ s, (Δ + (A₀ + α * (s - s₀ + s₀))) / 2 - α * (s - s₀) / 2
        = Δ * Real.cos θ ^ 2 := fun s => by
      linear_combination (1 : ℝ) / 2 * hres + Δ / 2 * hcos - Δ / 2 * hp
    intro s i
    fin_cases i
    · have e := congrArg ofReal (h00 s)
      refine ((hχ.first (s - s₀)).comp_sub_const s s₀).congr_deriv ?_
      rw [matterHamiltonian_rotation_two, h01]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.zero_eta]
      push_cast at e ⊢
      rw [← e]
    · have e := congrArg ofReal (h11 s)
      refine ((hχ.second (s - s₀)).comp_sub_const s s₀).congr_deriv ?_
      rw [matterHamiltonian_rotation_two, h01, conj_ofReal]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.mk_one]
      push_cast at e ⊢
      rw [← e]
  · simp only [cons_val_one, cons_val_fin_one]
    exact h0.comp (tendsto_atBot_add_const_right _ (-s₀) tendsto_id)
  · simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [hχ.norm_eq (0 - s₀) 0, hn]

/-- **The propagator of the solar Hamiltonian** gives solutions, for every initial vector. -/
theorem isMatterFlight_propagator (ħ Δ θ : ℝ) (hA : Continuous A)
    (χ : EuclideanSpace ℂ (Fin 2)) :
    IsMatterFlight ħ Δ θ A (fun s i => propagator ħ (solarHamiltonian Δ θ A) s χ i) := by
  have hH : Continuous fun s => (solarHamiltonian Δ θ A s :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    have hM : Continuous fun s => matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0] := by
      unfold matterHamiltonian
      refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
      fin_cases i <;> simp <;> fun_prop
    exact (LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp hM
  intro s i
  refine ((((EuclideanSpace.proj (𝕜 := ℂ) i).comp
    (ContinuousLinearMap.apply ℂ _ χ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_propagator (ħ := ħ) hH s)).congr_deriv ?_
  simp [generator, coe_solarHamiltonian, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### The limits of the probability -/

/-- **Parke's parameter**: at the resonance `A = Δ cos 2θ`, where the potential changes with
`A' = α`, `γ = Δ sin² 2θ / (ħ cos 2θ |A'/A|)`. -/
theorem crossingParameter_eq_parke (ħ α : ℝ) (h : 0 < Δ * Real.cos (2 * θ)) :
    crossingParameter ħ Δ θ α
      = Δ * Real.sin (2 * θ) ^ 2
        / (ħ * Real.cos (2 * θ) * |α / (Δ * Real.cos (2 * θ))|) := by
  have h1 : Δ ≠ 0 := left_ne_zero_of_mul h.ne'
  have h2 : Real.cos (2 * θ) ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [crossingParameter, abs_div, abs_of_pos h]
  field_simp

/-- **Without mixing every neutrino crosses** the resonance: `P_c → 1` for `θ → 0`. -/
theorem tendsto_crossingProbability_mixing (ħ Δ α : ℝ) :
    Tendsto (fun θ => crossingProbability ħ Δ θ α) (𝓝 0) (𝓝 1) := by
  have h : Continuous fun θ => crossingProbability ħ Δ θ α := by
    unfold crossingProbability crossingParameter
    fun_prop
  simpa [crossingProbability, crossingParameter] using h.tendsto 0

/-- **The adiabatic limit**: for a potential that changes slowly, `γ → ∞`, no neutrino crosses. -/
theorem tendsto_crossingProbability_slow (hħ : 0 < ħ) (h : Δ * Real.sin (2 * θ) ≠ 0) :
    Tendsto (fun α => crossingProbability ħ Δ θ α) (𝓝[≠] 0) (𝓝 0) := by
  have hV : ((Δ * Real.sin (2 * θ) / 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_ne_zero h two_ne_zero)
  simpa only [pow_zero, div_one, sweepProbability_eq_crossingProbability]
    using tendsto_sweepProbability_div_pow hħ hV 0

end PhysicsMath.ParticlePhysics.FlavourMixing
