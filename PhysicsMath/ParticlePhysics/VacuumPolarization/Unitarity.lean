module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonPairs
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Dispersion

/-!
# Unitarity: the cut of the vacuum polarization and the production of pairs

The imaginary part of the loop above the threshold is the total cross section of
`e⁺e⁻ → pair`, in which the same pair is produced as runs round the loop:

`-Im Π̂(s + i0) = s σ(s)/(4πα)`.

With the dispersion relation the running charge at spacelike momenta follows from the cross
section at timelike momenta: `α/α(Q) = 1 - (Q²/(4π² α)) ∫ σ(s)/(s + Q²) ds`.

## Physical assumptions
The golden rule and the amplitude of one photon of `DecaysAndCollisions/MuonPairs.lean`, in which
the incoming electron and positron have no mass, and the loop of `Tensor.lean`; no postulate is
added.

## Main results
- `unitarity`
- `inv_runningCharge_eq_integral_crossSection`

## References
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The absorptive part in terms of the cross section of the pair. -/
theorem absorptivePart_eq_crossSection (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {s μ σ : ℝ} (hμ : 0 ≤ μ) (hs : 4 * μ ^ 2 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q))
    (hσ : IsCrossSection s μ μ (photonSquare γ (e ^ 2 / s) vb ua uc vd) σ) :
    absorptivePart (e ^ 2 / (4 * π)) μ s = -(s * σ / (4 * π * (e ^ 2 / (4 * π)))) := by
  have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2).trans_lt hs
  rw [(isCrossSection_muonPair_iff h hcard e hμ hs hk hua hvb huc hvd).1 hσ, absorptivePart]
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have := Real.pi_pos.ne'
  field_simp

/-- **Unitarity**: `-Im Π̂(s + i0) = s σ(s)/(4πα)`, where `σ` is the total cross section of
`e⁺e⁻ → pair` for the pair of mass `μ` that runs round the loop. -/
theorem unitarity (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {s μ σ : ℝ} (hμ : 0 < μ) (hs : 4 * μ ^ 2 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q))
    (hσ : IsCrossSection s μ μ (photonSquare γ (e ^ 2 / s) vb ua uc vd) σ) :
    Tendsto (fun η : ℝ => (complexPolarization (e ^ 2 / (4 * π)) μ (s + η * I)).im) (𝓝[>] 0)
      (𝓝 (-(s * σ / (4 * π * (e ^ 2 / (4 * π)))))) := by
  rw [← absorptivePart_eq_crossSection h hcard e hμ.le hs hk hua hvb huc hvd hσ]
  exact tendsto_im_complexPolarization _ hμ.ne' hs

/-- **The running charge from the cross section**:
`α/α(Q) = 1 - (Q²/(4π² α)) ∫_{4μ²}^∞ σ(s)/(s + Q²) ds`, where `σ(s)` is the total cross section
of `e⁺e⁻ → pair` at the energy `√s`. -/
theorem inv_runningCharge_eq_integral_crossSection (h : IsGammaFamily γ)
    (hcard : Fintype.card n = 4) {e μ Q : ℝ} (he : e ≠ 0) (hμ : 0 < μ) {σ : ℝ → ℝ}
    {k : ℝ → Momentum} (hk : ∀ s, 4 * μ ^ 2 < s → ‖k s‖ = √s / 2)
    {ua vb : ℝ → Fin 2 → n → ℂ}
    (hua : ∀ s, 4 * μ ^ 2 < s → IsSpinorPair γ 0 (fourMomentum 0 (k s)) (ua s))
    (hvb : ∀ s, 4 * μ ^ 2 < s → IsSpinorPair γ 0 (fourMomentum 0 (-k s)) (vb s))
    {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q))
    (hσ : ∀ s, 4 * μ ^ 2 < s →
      IsCrossSection s μ μ (photonSquare γ (e ^ 2 / s) (vb s) (ua s) uc vd) (σ s)) :
    e ^ 2 / (4 * π) / runningCharge (e ^ 2 / (4 * π)) μ Q
      = 1 - Q ^ 2 / (4 * π ^ 2 * (e ^ 2 / (4 * π)))
        * ∫ s in Ioi (4 * μ ^ 2), σ s / (s + Q ^ 2) := by
  set α := e ^ 2 / (4 * π) with hα
  have hα0 : α ≠ 0 := div_ne_zero (pow_ne_zero 2 he) (by positivity)
  have hπ := Real.pi_pos.ne'
  have hq : -Q ^ 2 < 4 * μ ^ 2 := by
    have : 0 < 4 * μ ^ 2 := by positivity
    linarith [sq_nonneg Q]
  have hint : ∫ s in Ioi (4 * μ ^ 2), absorptivePart α μ s / (s * (s - -Q ^ 2))
      = -(4 * π * α)⁻¹ * ∫ s in Ioi (4 * μ ^ 2), σ s / (s + Q ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 4 * μ ^ 2 < s) => ?_
    have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2).trans_lt hs
    have hsQ : s + Q ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hs0 (sq_nonneg Q)).ne'
    rw [absorptivePart_eq_crossSection h hcard e hμ.le hs (hk s hs) (hua s hs) (hvb s hs) huc
      hvd (hσ s hs), ← hα, sub_neg_eq_add]
    field_simp
  rw [runningCharge, div_div_cancel₀ hα0, dispersion_relation α hμ.ne' hq, hint]
  field_simp

end PhysicsMath.ParticlePhysics.VacuumPolarization
