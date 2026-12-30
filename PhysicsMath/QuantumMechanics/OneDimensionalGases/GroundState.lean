module

public import PhysicsMath.Mathematics.GroundStateTransformation
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.Calogero
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.Sutherland

/-!
# The product states are the ground states

For a fixed order `x₁ < … < x_N` of the particles (on the ring also `x_N - x₁ < L`), the states of
`Sutherland.lean` and `Calogero.lean` are positive. Writing `ψ = ψ₀ f` gives
`∫|∇ψ|² + ∫Vψ² - E₀∫ψ² = ∫ψ₀²|∇f|² ≥ 0` for every twice continuously differentiable `ψ` of compact
support in this region: `E₀` bounds the energy from below. The potential does not change under
`λ → 1 - λ`, so the bound holds with both, and the better one is that with `λ ≥ 1/2`.

## Physical assumptions
Those of `Sutherland.lean` and `Calogero.lean`, for particles that keep their order.

## Main results
- `sutherlandEnergy_mul_le`, `calogeroEnergy_mul_le`: the lower bounds
- `sutherlandEnergy_max_mul_le`, `calogeroEnergy_max_mul_le`: with `max λ (1 - λ)`

## Not covered
Wave functions on the ring that are periodic in the positions of all particles (they do not have
compact support in the chamber); that the bound is attained (approximation of `ψ₀` by functions of
compact support).

## References
- B. Sutherland, *Quantum Many-Body Problem in One Dimension: Ground State*, J. Math. Phys. **12**,
  246 (1971)
- F. Calogero, *Solution of the One-Dimensional N-Body Problems with Quadratic and/or Inversely
  Quadratic Pair Potentials*, J. Math. Phys. **12**, 419 (1971)
-/

@[expose] public section

open Real Finset MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {N : ℕ} {lam L ω : ℝ} {ψ : (Fin N → ℝ) → ℝ}

/-- The ordered configurations `x₁ < … < x_N` on the line. -/
def lineChamber (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i j, i < j → x i < x j}

/-- The ordered configurations `x₁ < … < x_N < x₁ + L` on the ring. -/
def ringChamber (N : ℕ) (L : ℝ) : Set (Fin N → ℝ) := {x ∈ lineChamber N | ∀ i j, x i - x j < L}

theorem isOpen_lineChamber (N : ℕ) : IsOpen (lineChamber N) := by
  have e : lineChamber N = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin N → ℝ | x i < x j} := by
    ext x
    simp [lineChamber]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

theorem isOpen_ringChamber (N : ℕ) (L : ℝ) : IsOpen (ringChamber N L) := by
  have e : ringChamber N L = lineChamber N ∩ ⋂ i, ⋂ j, {x : Fin N → ℝ | x i - x j < L} := by
    ext x
    simp [ringChamber]
  rw [e]
  exact (isOpen_lineChamber N).inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply i).sub (continuous_apply j)) continuous_const)

theorem lineChamber_subset : lineChamber N ⊆ lineConfigurations N := fun x hx i j hij => by
  rcases lt_or_gt_of_ne hij with h | h
  · exact sub_ne_zero.2 (hx i j h).ne
  · exact sub_ne_zero.2 (hx j i h).ne'

theorem ringChamber_subset (hL : 0 < L) : ringChamber N L ⊆ ringConfigurations N L := by
  intro x hx i j hij
  have key : ∀ a b : Fin N, b < a → sin (π / L * (x a - x b)) ≠ 0 := by
    intro a b hab
    have h1 : 0 < x a - x b := sub_pos.2 (hx.1 b a hab)
    have h2 : π / L * (x a - x b) < π := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
      exact mul_lt_mul_of_pos_left (hx.2 a b) pi_pos
    exact (sin_pos_of_pos_of_lt_pi (by positivity) h2).ne'
  rcases lt_or_gt_of_ne hij with h | h
  · change sin (π / L * (x i - x j)) ≠ 0
    rw [← neg_sub, mul_neg, sin_neg, neg_ne_zero]
    exact key j i h
  · exact key i j h

/-- **Sutherland's energy is a lower bound** for particles in a fixed order on the ring. -/
theorem sutherlandEnergy_mul_le (lam : ℝ) (hL : 0 < L) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ ringChamber N L) :
    sutherlandEnergy lam L N * ∫ x, ψ x ^ 2
      ≤ (∫ x, ∑ i, partialDeriv i ψ x ^ 2) + ∫ x, sutherlandPotential lam L x * ψ x ^ 2 :=
  (energy_ge_of_positive_solution (isOpen_ringChamber N L)
    ((contDiffOn_sutherlandState lam L).mono (ringChamber_subset hL))
    (fun _ hx => sutherlandState_pos (ringChamber_subset hL hx))
    (fun _ hx => sutherland_schrodinger lam L (ringChamber_subset hL hx)) hψ hc hsub).2

/-- **Calogero's energy is a lower bound** for particles in a fixed order. -/
theorem calogeroEnergy_mul_le (lam ω : ℝ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ lineChamber N) :
    calogeroEnergy lam ω N * ∫ x, ψ x ^ 2
      ≤ (∫ x, ∑ i, partialDeriv i ψ x ^ 2) + ∫ x, calogeroPotential lam ω x * ψ x ^ 2 :=
  (energy_ge_of_positive_solution (isOpen_lineChamber N)
    ((contDiffOn_calogeroState lam ω).mono lineChamber_subset)
    (fun _ hx => calogeroState_pos (lineChamber_subset hx))
    (fun _ hx => calogero_schrodinger lam ω (lineChamber_subset hx)) hψ hc hsub).2

private theorem coupling_max (lam : ℝ) :
    max lam (1 - lam) * (max lam (1 - lam) - 1) = lam * (lam - 1) := by
  rcases max_choice lam (1 - lam) with h | h <;> rw [h]
  ring

/-- The bound with the larger of `λ` and `1 - λ`. -/
theorem sutherlandEnergy_max_mul_le (lam : ℝ) (hL : 0 < L) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ ringChamber N L) :
    sutherlandEnergy (max lam (1 - lam)) L N * ∫ x, ψ x ^ 2
      ≤ (∫ x, ∑ i, partialDeriv i ψ x ^ 2) + ∫ x, sutherlandPotential lam L x * ψ x ^ 2 := by
  have h : sutherlandPotential (N := N) (max lam (1 - lam)) L = sutherlandPotential lam L := by
    funext x
    rw [sutherlandPotential, sutherlandPotential, mul_assoc 2, mul_assoc 2 lam, coupling_max]
  rw [← h]
  exact sutherlandEnergy_mul_le _ hL hψ hc hsub

/-- The bound with the larger of `λ` and `1 - λ`. -/
theorem calogeroEnergy_max_mul_le (lam ω : ℝ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ lineChamber N) :
    calogeroEnergy (max lam (1 - lam)) ω N * ∫ x, ψ x ^ 2
      ≤ (∫ x, ∑ i, partialDeriv i ψ x ^ 2) + ∫ x, calogeroPotential lam ω x * ψ x ^ 2 := by
  have h : calogeroPotential (N := N) (max lam (1 - lam)) ω = calogeroPotential lam ω := by
    funext x
    rw [calogeroPotential, calogeroPotential, mul_assoc 2, mul_assoc 2 lam, coupling_max]
  rw [← h]
  exact calogeroEnergy_mul_le _ _ hψ hc hsub

end PhysicsMath.QuantumMechanics.OneDimensionalGases
