module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Horizon

/-!
# The mechanics of the horizon

For the Reissner–Nordström black hole (`Λ = 0`) with mass `M` and charge `Q` the horizon area is
`A = 4π r_+²`, and `r_s = κ M c²/(4π)`, `r_q² = κ Q²/(32π²) = r_+ r_-`. So the energy `M c²` as a
function of `A` and `Q` is `(4π/κ) (√(A/4π) + κ Q²/(32 π² √(A/4π)))`, and it obeys

`d(M c²) = (k/κ) dA + Φ dQ` (**first law**),  `M c² = 2 k A/κ + Φ Q` (**Smarr's formula**),

with the surface gravity `k` and the potential `Φ = Q/(4π r_+)` at the horizon.

If the area of horizons does not decrease (Hawking's area theorem, which is a hypothesis here and is
not proved), two uncharged black holes that merge into one without charge and rotation can radiate
at most the fraction `1 - 1/√2` of their energy. The corresponding laws of rotating black holes are
in `BlackHoles/Rotating/Mechanics.lean`.

## Physical assumptions
- The metric is the solution of the Einstein–Maxwell equations of `Charged/ReissnerNordstrom.lean`.
- For the collision: the area of the horizons does not decrease.

## Main definitions
- `horizonArea`, `horizonPotential`, `blackHoleEnergy`

## Main results
- `blackHoleEnergy_horizonArea_rPlus`: the energy of a black hole with the radius `r_s` is
  `4π r_s/κ`
- `hasFDerivAt_blackHoleEnergy`: the first law
- `blackHoleEnergy_eq_smarr`
- `radiatedFraction_le`: **Hawking's bound**

## References
- J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*,
  Commun. Math. Phys. 31, 161 (1973)
- L. Smarr, *Mass Formula for Kerr Black Holes*, Phys. Rev. Lett. 30, 71 (1973)
- S. W. Hawking, *Gravitational Radiation from Colliding Black Holes*, Phys. Rev. Lett. 26, 1344
  (1971)
-/

@[expose] public section

open scoped Topology
open Filter

namespace PhysicsMath.Relativity.BlackHoles

/-- The area `4π r_+²` of the horizon with the radius `r_+`. -/
noncomputable def horizonArea (rp : ℝ) : ℝ := 4 * Real.pi * rp ^ 2

/-- The electric potential `Φ = Q/(4π r_+)` at the horizon. -/
noncomputable def horizonPotential (rp Q : ℝ) : ℝ := Q / (4 * Real.pi * rp)

/-- The **energy `M c²` of a black hole** as a function of the area `A` of its horizon and its
charge `Q`: `4π r_s/κ` with `r_s = r_+ + r_-`, `r_+ = √(A/4π)` and `r_- = κ Q²/(32 π² r_+)`. -/
noncomputable def blackHoleEnergy (κ A Q : ℝ) : ℝ :=
  4 * Real.pi / κ * (√(A / (4 * Real.pi))
    + κ * Q ^ 2 / (32 * Real.pi ^ 2 * √(A / (4 * Real.pi))))

private theorem sqrt_horizonArea {rp : ℝ} (hrp : 0 ≤ rp) :
    √(horizonArea rp / (4 * Real.pi)) = rp := by
  rw [horizonArea, mul_div_cancel_left₀ _ (mul_ne_zero four_ne_zero Real.pi_ne_zero),
    Real.sqrt_sq hrp]

/-- The energy of a black hole with the horizons `r_+`, `r_-` is `4π (r_+ + r_-)/κ`. -/
theorem blackHoleEnergy_horizonArea {κ rp rm Q : ℝ} (hrp : 0 < rp)
    (h : rp * rm = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    blackHoleEnergy κ (horizonArea rp) Q = 4 * Real.pi * (rp + rm) / κ := by
  have h1 : κ * Q ^ 2 / (32 * Real.pi ^ 2 * rp) = rm := by
    rw [← div_div, ← h, mul_div_cancel_left₀ _ hrp.ne']
  rw [blackHoleEnergy, sqrt_horizonArea hrp.le, h1]
  ring

/-- **The mass of the black hole**: for `r_q² = κ Q²/(32π²)` the energy as a function of the area
of the outer horizon is `M c² = 4π r_s/κ`. -/
theorem blackHoleEnergy_horizonArea_rPlus {κ rs rq Q : ℝ} (h : 2 * |rq| ≤ rs)
    (hrs : 0 < rs) (hq : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    blackHoleEnergy κ (horizonArea (rPlus rs rq)) Q = 4 * Real.pi * rs / κ := by
  rw [blackHoleEnergy_horizonArea (rPlus_pos hrs) ((rPlus_mul_rMinus h).trans hq),
    rPlus_add_rMinus]

/-- **The first law of black hole mechanics**, `d(M c²) = (k/κ) dA + Φ dQ`: at the state with the
horizons `r_+`, `r_-`, the derivative of the energy in the area is `k/κ` and in the charge `Φ`. -/
theorem hasFDerivAt_blackHoleEnergy {κ rp rm Q : ℝ} (hκ : κ ≠ 0) (hrp : 0 < rp)
    (h : rp * rm = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    HasFDerivAt (fun p : ℝ × ℝ => blackHoleEnergy κ p.1 p.2)
      ((surfaceGravity rp rm / κ) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + horizonPotential rp Q • ContinuousLinearMap.snd ℝ ℝ ℝ) (horizonArea rp, Q) := by
  have hπ := Real.pi_ne_zero
  have h4 : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero four_ne_zero hπ
  set p : ℝ × ℝ := (horizonArea rp, Q) with hp
  have hs : √(p.1 / (4 * Real.pi)) = rp := sqrt_horizonArea hrp.le
  have hA : p.1 / (4 * Real.pi) ≠ 0 := by
    rw [hp]
    simp only [horizonArea, mul_div_cancel_left₀ _ h4]
    exact pow_ne_zero 2 hrp.ne'
  have hR : HasFDerivAt (fun p : ℝ × ℝ => √(p.1 / (4 * Real.pi)))
      ((1 / (2 * rp)) • (4 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 / (4 * Real.pi))
        ((4 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simp only [div_eq_inv_mul]
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul _
    have h2 := h1.sqrt hA
    rwa [hs] at h2
  have hQ : HasFDerivAt (fun p : ℝ × ℝ => κ * p.2 ^ 2)
      (κ • (2 * Q) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).const_mul κ).congr_fderiv ?_
    ext <;> simp [hp]
  have hD := hR.const_mul (32 * Real.pi ^ 2)
  have hD0 : 32 * Real.pi ^ 2 * √(p.1 / (4 * Real.pi)) ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) hrp.ne'
  have hInv := (hasDerivAt_inv hD0).comp_hasFDerivAt p hD
  have h := (hR.add (hQ.mul hInv)).const_mul (4 * Real.pi / κ)
  refine h.congr_fderiv ?_
  have hrm : rm = κ * Q ^ 2 / (32 * Real.pi ^ 2 * rp) := by
    rw [← div_div, ← ‹rp * rm = κ * Q ^ 2 / (32 * Real.pi ^ 2)›,
      mul_div_cancel_left₀ _ hrp.ne']
  have hp2 : p.2 = Q := rfl
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply, hs, hp2, surfaceGravity,
    horizonPotential, hrm]
  field_simp
  ring

/-- **Smarr's formula**, `M c² = 2 k A/κ + Φ Q`. -/
theorem blackHoleEnergy_eq_smarr {κ rp rm Q : ℝ} (hκ : κ ≠ 0) (hrp : 0 < rp)
    (h : rp * rm = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    blackHoleEnergy κ (horizonArea rp) Q
      = 2 * surfaceGravity rp rm * horizonArea rp / κ + horizonPotential rp Q * Q := by
  have hπ := Real.pi_ne_zero
  have hQ : Q ^ 2 = rp * rm * (32 * Real.pi ^ 2) / κ := by
    rw [h]
    field_simp
  have hΦ : horizonPotential rp Q * Q = Q ^ 2 / (4 * Real.pi * rp) := by
    rw [horizonPotential]
    ring
  rw [blackHoleEnergy_horizonArea hrp h, hΦ, hQ, surfaceGravity, horizonArea]
  field_simp
  ring

/-! ### Collisions -/

/-- **Hawking's bound for the collision of two uncharged black holes.** Let `E_i = M_i c²` be the
energies of the two black holes and `E` that of the final one, which like them is taken without
charge and rotation, and suppose the area of the horizon does not decrease, `A₁ + A₂ ≤ A`. Then
the radiated fraction of the energy is at most
`1 - √(E₁² + E₂²)/(E₁ + E₂)`, and hence at most `1 - 1/√2`. -/
theorem radiatedFraction_le {κ A A₁ A₂ : ℝ} (hκ : 0 < κ) (h1 : 0 < A₁) (h2 : 0 < A₂)
    (harea : A₁ + A₂ ≤ A) :
    let E := blackHoleEnergy κ A 0
    let E₁ := blackHoleEnergy κ A₁ 0
    let E₂ := blackHoleEnergy κ A₂ 0
    (E₁ + E₂ - E) / (E₁ + E₂) ≤ 1 - √(E₁ ^ 2 + E₂ ^ 2) / (E₁ + E₂)
      ∧ 1 - √(E₁ ^ 2 + E₂ ^ 2) / (E₁ + E₂) ≤ 1 - 1 / √2 := by
  intro E E₁ E₂
  have h4 : (0 : ℝ) < 4 * Real.pi := mul_pos four_pos Real.pi_pos
  have hE : ∀ B : ℝ, blackHoleEnergy κ B 0 = 4 * Real.pi / κ * √(B / (4 * Real.pi)) := fun B => by
    simp [blackHoleEnergy]
  have hpos : ∀ B : ℝ, 0 < B → 0 < blackHoleEnergy κ B 0 := fun B hB => by
    rw [hE]
    exact mul_pos (div_pos h4 hκ) (Real.sqrt_pos.2 (div_pos hB h4))
  have hsq : ∀ B : ℝ, 0 ≤ B → blackHoleEnergy κ B 0 ^ 2 = (4 * Real.pi / κ) ^ 2
      / (4 * Real.pi) * B := fun B hB => by
    rw [hE, mul_pow, Real.sq_sqrt (div_nonneg hB h4.le)]
    ring
  have hE1 : 0 < E₁ := hpos _ h1
  have hE2 : 0 < E₂ := hpos _ h2
  have hsum : 0 < E₁ + E₂ := add_pos hE1 hE2
  have hle : √(E₁ ^ 2 + E₂ ^ 2) ≤ E := by
    have hA : 0 < A := (add_pos h1 h2).trans_le harea
    refine Real.sqrt_le_iff.2 ⟨(hpos _ hA).le, ?_⟩
    rw [hsq _ h1.le, hsq _ h2.le, hsq _ hA.le, ← mul_add]
    exact mul_le_mul_of_nonneg_left harea (div_nonneg (sq_nonneg _) h4.le)
  have hhalf : (E₁ + E₂) / √2 ≤ √(E₁ ^ 2 + E₂ ^ 2) := by
    have h2' : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt two_pos.le]
    linear_combination (1 / 2 : ℝ) * sq_nonneg (E₁ - E₂)
  constructor
  · rw [sub_div, div_self hsum.ne']
    gcongr
  · refine sub_le_sub_left ?_ 1
    rw [le_div_iff₀ hsum]
    exact le_of_eq_of_le (by ring) hhalf

end PhysicsMath.Relativity.BlackHoles
