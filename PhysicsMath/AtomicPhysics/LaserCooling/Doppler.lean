module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.AtomicPhysics.LaserCooling.ScatteringForce

/-!
# Two opposite beams: the friction of light and its noise

An atom with the velocity `v` sees the light of a beam shifted by the Doppler effect: the detuning
is `Δ - kv` for the beam that runs along `v` and `Δ + kv` for the opposite one. For two weak beams
the atom absorbs from them at the rates

`R±(v) = (Γs/2) / (1 + 4(Δ ∓ kv)²/Γ²)`,

and the mean force is `F(v) = ħk (R₊(v) - R₋(v))`. For light below the resonance, `Δ < 0`, this
force is opposed to the motion at every velocity (Hänsch and Schawlow). Its slope at rest is
`F'(0) = 8ħk²sΔ / (Γ (1 + 4Δ²/Γ²)²)`.

The force is a mean value. Every process of absorption and emission changes the momentum `p` by a
random amount: `±ħk` for the absorbed photon and `±ħk` for the emitted one. The generator of this
jump process gives `L p = F` and `L p² = 2pF + 2ħ²k²(R₊ + R₋)`: **the same photons that slow the
atom make its momentum diffuse**, with the coefficient `ħ²k²(R₊ + R₋)`.

## Physical assumptions
- Weak beams, `s ≪ 1`: the forces of the two beams add, and the rate of one beam is the one of
  `ScatteringForce.lean` without saturation (an approximation).
- The internal state relaxes much faster than the velocity changes (an approximation).
- Input: the jumps of the momentum. The absorbed photon comes from one of the two beams, the
  emitted photon goes forward or backward with equal probability (a one-dimensional model of the
  emission pattern).

## Main definitions
- `absorptionRate`, `molassesForce`, `momentumGenerator`

## Main results
- `tendsto_excitedPopulation_div_saturation`: the rate of one weak beam
- `molassesForce_mul_neg`, `molassesForce_mul_pos`: friction for `Δ < 0`, heating of the motion
  for `Δ > 0`
- `hasDerivAt_molassesForce_zero`: the friction coefficient
- `momentumGenerator_id`, `momentumGenerator_sq`: force and diffusion

## References
- T. W. Hänsch, A. L. Schawlow, *Cooling of gases by laser radiation*, Opt. Commun. **13**, 68
  (1975)
- D. J. Wineland, W. M. Itano, *Laser cooling of atoms*, Phys. Rev. A **20**, 1521 (1979)
- S. Chu, L. Hollberg, J. E. Bjorkholm, A. Cable, A. Ashkin, *Three-dimensional viscous
  confinement and cooling of atoms by resonance radiation pressure*, Phys. Rev. Lett. **55**, 48
  (1985)
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.AtomicPhysics.LaserCooling

variable {ħ k Γ s Δ v : ℝ}

/-- The rate `(Γs/2)/(1 + 4Δ²/Γ²)` at which an atom scatters the photons of a weak beam with the
detuning `Δ` and the saturation parameter `s`. -/
noncomputable def absorptionRate (Γ s Δ : ℝ) : ℝ :=
  Γ * s / 2 / (1 + 4 * Δ ^ 2 / Γ ^ 2)

theorem absorptionRate_pos (hΓ : 0 < Γ) (hs : 0 < s) : 0 < absorptionRate Γ s Δ := by
  unfold absorptionRate
  positivity

/-- **The rate of a weak beam**: `Γ ρ_ee / s` tends to `absorptionRate Γ 1 Δ` when the Rabi
frequency tends to zero. -/
theorem tendsto_excitedPopulation_div_saturation (hΓ : 0 < Γ) :
    Tendsto (fun Ω => Γ * excitedPopulation Γ Δ Ω / saturation Γ Ω) (𝓝[≠] 0)
      (𝓝 (absorptionRate Γ 1 Δ)) := by
  have hc : Continuous fun Ω : ℝ => Γ / 2 / (1 + saturation Γ Ω + 4 * Δ ^ 2 / Γ ^ 2) := by
    have h0 : ∀ Ω : ℝ, 1 + saturation Γ Ω + 4 * Δ ^ 2 / Γ ^ 2 ≠ 0 := fun Ω => by
      have := saturation_nonneg Γ Ω
      positivity
    have hs : Continuous (saturation Γ) := by
      unfold saturation
      fun_prop
    exact continuous_const.div ((continuous_const.add hs).add continuous_const) h0
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have e : Γ / 2 / (1 + saturation Γ 0 + 4 * Δ ^ 2 / Γ ^ 2) = absorptionRate Γ 1 Δ := by
    have h0 : saturation Γ 0 = 0 := by simp [saturation]
    rw [h0, absorptionRate, add_zero, mul_one]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Ω hΩ
  have h1 : saturation Γ Ω ≠ 0 := by
    have hΩ0 : Ω ≠ 0 := hΩ
    unfold saturation
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hΩ0)) (pow_ne_zero 2 hΓ.ne')
  rw [excitedPopulation_eq hΓ]
  field_simp

/-- **The force of two opposite weak beams** on an atom with the velocity `v`. -/
noncomputable def molassesForce (ħ k Γ s Δ v : ℝ) : ℝ :=
  ħ * k * (absorptionRate Γ s (Δ - k * v) - absorptionRate Γ s (Δ + k * v))

private theorem absorptionRate_lt {x y : ℝ} (hΓ : 0 < Γ) (hs : 0 < s) (h : x ^ 2 < y ^ 2) :
    absorptionRate Γ s y < absorptionRate Γ s x := by
  unfold absorptionRate
  refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
  gcongr

/-- **Below the resonance light brakes at every velocity**: the force is opposed to the motion. -/
theorem molassesForce_mul_neg (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0)
    (hv : v ≠ 0) : molassesForce ħ k Γ s Δ v * v < 0 := by
  have hħk := mul_pos hħ hk
  rcases lt_or_gt_of_ne hv with h | h
  · have hkv : k * v < 0 := mul_neg_of_pos_of_neg hk h
    have hr := absorptionRate_lt hΓ hs (x := Δ - k * v) (y := Δ + k * v)
      (by nlinarith [mul_pos_of_neg_of_neg hΔ hkv])
    exact mul_neg_of_pos_of_neg (mul_pos hħk (sub_pos.2 hr)) h
  · have hkv : 0 < k * v := mul_pos hk h
    have hr := absorptionRate_lt hΓ hs (x := Δ + k * v) (y := Δ - k * v)
      (by nlinarith [mul_neg_of_neg_of_pos hΔ hkv])
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hħk (sub_neg.2 hr)) h

theorem molassesForce_neg_detuning :
    molassesForce ħ k Γ s (-Δ) v = -molassesForce ħ k Γ s Δ v := by
  have e : ∀ x y : ℝ, x ^ 2 = y ^ 2 → absorptionRate Γ s x = absorptionRate Γ s y := by
    intro x y h
    unfold absorptionRate
    rw [h]
  unfold molassesForce
  rw [e (-Δ - k * v) (Δ + k * v) (by ring), e (-Δ + k * v) (Δ - k * v) (by ring)]
  ring

/-- Above the resonance the light accelerates the atom. -/
theorem molassesForce_mul_pos (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : 0 < Δ)
    (hv : v ≠ 0) : 0 < molassesForce ħ k Γ s Δ v * v := by
  have h := molassesForce_mul_neg hħ hk hΓ hs (neg_lt_zero.2 hΔ) hv
  rw [molassesForce_neg_detuning, neg_mul] at h
  exact neg_lt_zero.1 h

private theorem hasDerivAt_absorptionRate (hΓ : 0 < Γ) (x : ℝ) :
    HasDerivAt (absorptionRate Γ s)
      (-(Γ * s / 2 * (8 * x / Γ ^ 2)) / (1 + 4 * x ^ 2 / Γ ^ 2) ^ 2) x := by
  have h0 : 1 + 4 * x ^ 2 / Γ ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + 4 * x ^ 2 / Γ ^ 2) (8 * x / Γ ^ 2) x := by
    refine ((((hasDerivAt_pow 2 x).const_mul 4).div_const (Γ ^ 2)).const_add 1).congr_deriv ?_
    push_cast
    ring
  refine ((hasDerivAt_const x (Γ * s / 2)).div hd h0).congr_deriv ?_
  ring

/-- **The friction coefficient**: `F'(0) = 8ħk²sΔ/(Γ(1 + 4Δ²/Γ²)²)`. -/
theorem hasDerivAt_molassesForce_zero (hΓ : 0 < Γ) :
    HasDerivAt (molassesForce ħ k Γ s Δ)
      (8 * ħ * k ^ 2 * s * Δ / (Γ * (1 + 4 * Δ ^ 2 / Γ ^ 2) ^ 2)) 0 := by
  have hm : HasDerivAt (fun v => Δ - k * v) (-k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_sub Δ
  have hp : HasDerivAt (fun v => Δ + k * v) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add Δ
  have e1 : Δ - k * 0 = Δ := by ring
  have e2 : Δ + k * 0 = Δ := by ring
  have h1 := (hasDerivAt_absorptionRate (s := s) hΓ (Δ - k * 0)).comp 0 hm
  have h2 := (hasDerivAt_absorptionRate (s := s) hΓ (Δ + k * 0)).comp 0 hp
  rw [e1] at h1
  rw [e2] at h2
  refine ((h1.sub h2).const_mul (ħ * k)).congr_deriv ?_
  have h0 := hΓ.ne'
  have h3 : Γ ^ 2 + 4 * Δ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### The jumps of the momentum -/

/-- **The generator of the jumps of the momentum** `p`: from the beam `±` a photon is absorbed at
the rate `R±`, which gives `±ħk`, and a photon is emitted forward or backward with equal
probability, which gives `eħk` with `e = ±1`. -/
noncomputable def momentumGenerator (ħ k Rp Rm : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  Rp / 2 * ((f (p + ħ * k * (1 + 1)) - f p) + (f (p + ħ * k * (1 + -1)) - f p))
    + Rm / 2 * ((f (p + ħ * k * (-1 + 1)) - f p) + (f (p + ħ * k * (-1 + -1)) - f p))

/-- The mean rate of change of the momentum is the force `ħk(R₊ - R₋)`. -/
theorem momentumGenerator_id (ħ k Rp Rm p : ℝ) :
    momentumGenerator ħ k Rp Rm (fun q => q) p = ħ * k * (Rp - Rm) := by
  unfold momentumGenerator
  ring

/-- **The momentum diffuses**: `L p² = 2pF + 2D` with `D = ħ²k²(R₊ + R₋)`. -/
theorem momentumGenerator_sq (ħ k Rp Rm p : ℝ) :
    momentumGenerator ħ k Rp Rm (fun q => q ^ 2) p
      = 2 * p * (ħ * k * (Rp - Rm)) + 2 * (ħ ^ 2 * k ^ 2 * (Rp + Rm)) := by
  unfold momentumGenerator
  ring

/-- For an atom of mass `m` in the two beams the mean rates of change of `p` and of `p²` are the
force and `2pF` plus twice the diffusion coefficient. -/
theorem momentumGenerator_molasses (m p : ℝ) :
    momentumGenerator ħ k (absorptionRate Γ s (Δ - k * (p / m)))
        (absorptionRate Γ s (Δ + k * (p / m))) (fun q => q) p
      = molassesForce ħ k Γ s Δ (p / m) ∧
    momentumGenerator ħ k (absorptionRate Γ s (Δ - k * (p / m)))
        (absorptionRate Γ s (Δ + k * (p / m))) (fun q => q ^ 2) p
      = 2 * p * molassesForce ħ k Γ s Δ (p / m) + 2 * (ħ ^ 2 * k ^ 2
        * (absorptionRate Γ s (Δ - k * (p / m)) + absorptionRate Γ s (Δ + k * (p / m)))) :=
  ⟨momentumGenerator_id _ _ _ _ _, momentumGenerator_sq _ _ _ _ _⟩

end PhysicsMath.AtomicPhysics.LaserCooling
