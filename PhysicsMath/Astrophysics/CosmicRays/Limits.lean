module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Electromagnetism.ChargesInFields.Motion

/-!
# Two limits on the energy of cosmic rays

A source can hold a particle only if the orbit in its magnetic field fits into it (Hillas), and
protons of very high energy lose energy by producing pions on the photons of the background
radiation (Greisen; Zatsepin and Kuzmin).

## Physical assumptions
- **Hillas**: the particle moves in a uniform field `b ẑ` without an electric field, by Newton's
  equation with the Lorentz force (`ChargesInFields/Motion.lean`) with the **inertial mass `E`**
  of a relativistic particle of energy `E` (an input: the speed, and so `E`, is constant). The
  momentum is `E v`. Units with `c = 1`, Heaviside–Lorentz charge.
- **GZK**: energy and momentum are conserved in `p + γ → p + π⁰`, and every particle obeys
  `E² = |P|² + m²`, `E ≥ 0`.

## Main results
- `momentum_le_of_orbit_in_source`: an orbit inside a disc of radius `R` across the field has
  `p_⊥ ≤ |q b| R`; for a relativistic particle `E_max = Z e B R c`
- `pairThreshold`: two particles have the invariant mass at least `m₁ + m₂`
- `exists_photoproduction_iff`: a head-on collision can produce the pion iff
  `2 ε (E + p) ≥ m_π (2 m_p + m_π)`
- `le_energy_of_photoproduction`: **at any angle it needs `E ≥ m_π (2 m_p + m_π)/(4ε)`**

## Not covered
Losses by radiation and the time of acceleration (which lower Hillas' limit), the resonances and
cross sections, and the spectrum of the background photons.

## References
- A. M. Hillas, *The origin of ultra-high-energy cosmic rays*, Annu. Rev. Astron. Astrophys.
  **22**, 425 (1984)
- K. Greisen, *End to the cosmic-ray spectrum?*, Phys. Rev. Lett. **16**, 748 (1966)
- G. T. Zatsepin, V. A. Kuz'min, *Upper limit of the spectrum of cosmic rays*, JETP Lett. **4**,
  78 (1966)
-/

@[expose] public section

open Real PhysicsMath.Electromagnetism.ChargesInFields PhysicsMath.Electromagnetism.Electrostatics
open scoped InnerProductSpace

namespace PhysicsMath.Astrophysics.CosmicRays

variable {q E b R ε p mp mπ : ℝ}

/-! ### The size of the source -/

/-- **Hillas' limit**: if the orbit of a particle of energy `E` in the field `b` stays within the
distance `R` of a line along the field, then its momentum across the field is at most `|q b| R`.
For a fast particle `p ≈ E`, so `E ≤ |q b| R` (`c = 1`). -/
theorem momentum_le_of_orbit_in_source {x v : ℝ → Space} (hE : 0 < E) (hq : q ≠ 0) (hb : b ≠ 0)
    (hR : 0 ≤ R)
    (h : IsChargeMotion q E (fun _ _ => ![0, 0, 0]) (fun _ _ => ![0, 0, b]) x v) (a : Space)
    (hin : ∀ t, (x t 0 - a 0) ^ 2 + (x t 1 - a 1) ^ 2 ≤ R ^ 2) :
    E * √(v 0 0 ^ 2 + v 0 1 ^ 2) ≤ |q * b| * R := by
  obtain ⟨hx, -⟩ := (isChargeMotion_uniform_iff hE.ne' hq hb 0 0 (x 0) (v 0)).1 ⟨h, rfl, rfl⟩
  set ω := q * b / E with hω
  have hω0 : ω ≠ 0 := div_ne_zero (mul_ne_zero hq hb) hE.ne'
  have hd : driftVelocity b 0 0 = 0 := by
    rw [driftVelocity_eq hb]
    funext i
    fin_cases i <;> simp
  rw [hd] at hx
  have h0 := hin 0
  have h1 := hin (π / ω)
  have hπ : ω * (π / ω) = π := by field_simp
  have e0 : x (π / ω) 0 = x 0 0 + 2 * v 0 1 / ω := by
    conv_lhs => rw [hx]
    simp only [uniformPosition, Matrix.cons_val_zero, Pi.zero_apply, hπ, sin_pi, cos_pi]
    ring
  have e1 : x (π / ω) 1 = x 0 1 - 2 * v 0 0 / ω := by
    conv_lhs => rw [hx]
    simp only [uniformPosition, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, hπ,
      sin_pi, cos_pi]
    ring
  rw [e0, e1] at h1
  have key : (v 0 0 ^ 2 + v 0 1 ^ 2) / ω ^ 2 ≤ R ^ 2 := by
    have e : (v 0 0 ^ 2 + v 0 1 ^ 2) / ω ^ 2 = (v 0 0 / ω) ^ 2 + (v 0 1 / ω) ^ 2 := by ring
    rw [e]
    rw [mul_div_assoc, mul_div_assoc] at h1
    nlinarith [sq_nonneg (x 0 0 - a 0 + v 0 1 / ω), sq_nonneg (x 0 1 - a 1 - v 0 0 / ω)]
  rw [div_le_iff₀ (by positivity)] at key
  have hs : √(v 0 0 ^ 2 + v 0 1 ^ 2) ≤ R * |ω| := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_abs]
    exact key
  calc E * √(v 0 0 ^ 2 + v 0 1 ^ 2) ≤ E * (R * |ω|) := mul_le_mul_of_nonneg_left hs hE.le
    _ = |q * b| * R := by
      rw [hω, abs_div, abs_of_pos hE]
      field_simp

/-! ### Pion production on the background light -/

/-- The energy `√(|P|² + m²)` of a particle of mass `m` and momentum `P`. -/
noncomputable def particleEnergy (m : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ := √(‖P‖ ^ 2 + m ^ 2)

/-- **The invariant mass of two particles is at least `m₁ + m₂`.** -/
theorem pairThreshold (m₁ m₂ : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) :
    (m₁ + m₂) ^ 2
      ≤ (particleEnergy m₁ P + particleEnergy m₂ Q) ^ 2 - ‖P + Q‖ ^ 2 := by
  have h1 : particleEnergy m₁ P ^ 2 = ‖P‖ ^ 2 + m₁ ^ 2 := sq_sqrt (by positivity)
  have h2 : particleEnergy m₂ Q ^ 2 = ‖Q‖ ^ 2 + m₂ ^ 2 := sq_sqrt (by positivity)
  have hP := norm_nonneg P
  have hQ := norm_nonneg Q
  have h : m₁ * m₂ + ‖P‖ * ‖Q‖ ≤ particleEnergy m₁ P * particleEnergy m₂ Q := by
    unfold particleEnergy
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (m₁ * ‖Q‖ - m₂ * ‖P‖)]
  rw [norm_add_sq_real]
  nlinarith [real_inner_le_norm P Q]

/-- The momentum `(k, 0, 0)` along the line of the collision. -/
noncomputable def alongLine (k : ℝ) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 k

private theorem norm_alongLine_sq (k : ℝ) : ‖alongLine k‖ ^ 2 = k ^ 2 := by
  rw [alongLine, PiLp.norm_single, norm_eq_abs, sq_abs]

/-- **A head-on collision** `p + γ → p + π⁰` of a proton of momentum `p` with a photon of energy
`ε`: final momenta that conserve energy and momentum exist iff
`m_π (2 m_p + m_π) ≤ 2 ε (E + p)`. -/
theorem exists_photoproduction_iff (hmp : 0 < mp) (hmπ : 0 ≤ mπ) (hp : 0 ≤ p) (hε : 0 ≤ ε) :
    (∃ P Q : EuclideanSpace ℝ (Fin 3), P + Q = alongLine (p - ε) ∧
        particleEnergy mp P + particleEnergy mπ Q = particleEnergy mp (alongLine p) + ε) ↔
      mπ * (2 * mp + mπ) ≤ 2 * ε * (particleEnergy mp (alongLine p) + p) := by
  set Ep := particleEnergy mp (alongLine p) with hEp
  have hsq : Ep ^ 2 = p ^ 2 + mp ^ 2 := by
    rw [hEp, particleEnergy, sq_sqrt (by positivity), norm_alongLine_sq]
  have hEp0 : 0 ≤ Ep := sqrt_nonneg _
  have hs : (Ep + ε) ^ 2 - (p - ε) ^ 2 = mp ^ 2 + 2 * ε * (Ep + p) := by linear_combination hsq
  constructor
  · rintro ⟨P, Q, hP, hE⟩
    have h := pairThreshold mp mπ P Q
    rw [hE, hP, norm_alongLine_sq, hs] at h
    linear_combination h
  · intro h
    set M := mp + mπ with hM
    have hM0 : 0 < M := by positivity
    -- both particles move with the same velocity, that of the total momentum
    set s := (Ep + ε) ^ 2 - (p - ε) ^ 2 with hsdef
    have hs0 : M ^ 2 ≤ s := by rw [hs]; linear_combination h
    -- the momentum in the frame of the centre of mass
    set k2 := (s - (mp + mπ) ^ 2) * (s - (mp - mπ) ^ 2) / (4 * s) with hk2
    have hspos : 0 < s := (pow_pos hM0 2).trans_le hs0
    have hk20 : 0 ≤ k2 := by
      refine div_nonneg (mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ?_)) (by positivity)
      refine le_trans ?_ hs0
      rw [hM]
      nlinarith [mul_nonneg hmp.le hmπ]
    set W := √s with hW
    have hW0 : 0 < W := sqrt_pos.2 hspos
    have hWs : W ^ 2 = s := sq_sqrt hspos.le
    set e1 := √(k2 + mp ^ 2) with he1
    set e2 := √(k2 + mπ ^ 2) with he2
    have he1s : e1 ^ 2 = k2 + mp ^ 2 := sq_sqrt (by positivity)
    have he2s : e2 ^ 2 = k2 + mπ ^ 2 := sq_sqrt (by positivity)
    have hk4 : 4 * s * k2 = (s - (mp + mπ) ^ 2) * (s - (mp - mπ) ^ 2) := by
      rw [hk2]
      field_simp
    have hA : e1 = (s + mp ^ 2 - mπ ^ 2) / (2 * W) := by
      have hnum : 0 ≤ s + mp ^ 2 - mπ ^ 2 := by nlinarith [mul_nonneg hmp.le hmπ]
      rw [he1, sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg hnum (by positivity)), ← sq,
        div_pow, mul_pow, hWs, eq_div_iff (by positivity)]
      linear_combination hk4
    have hB : e2 = (s + mπ ^ 2 - mp ^ 2) / (2 * W) := by
      have hnum : 0 ≤ s + mπ ^ 2 - mp ^ 2 := by nlinarith [mul_nonneg hmp.le hmπ]
      rw [he2, sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg hnum (by positivity)), ← sq,
        div_pow, mul_pow, hWs, eq_div_iff (by positivity)]
      linear_combination hk4
    have hsum : e1 + e2 = W := by
      rw [hA, hB, ← add_div, div_eq_iff (by positivity)]
      linear_combination (-2 : ℝ) * hWs
    -- boost the two back to back momenta `±k` along the line
    set k := √k2 with hk
    have hks : k ^ 2 = k2 := sq_sqrt hk20
    set P1 := (k * (Ep + ε) + e1 * (p - ε)) / W with hP1
    set P2 := (-k * (Ep + ε) + e2 * (p - ε)) / W with hP2
    have hen : ∀ (m e κ : ℝ), 0 ≤ e → κ ^ 2 = k2 → e ^ 2 = k2 + m ^ 2 →
        particleEnergy m (alongLine ((κ * (Ep + ε) + e * (p - ε)) / W))
          = (e * (Ep + ε) + κ * (p - ε)) / W := by
      intro m e κ he hκ hem
      have hnn : 0 ≤ e * (Ep + ε) + κ * (p - ε) := by
        have h1 : |κ| ≤ e := abs_le_of_sq_le_sq (by rw [hκ, hem]; nlinarith) he
        have h2 : |p - ε| ≤ Ep + ε := by
          have : p ≤ Ep := by
            have := abs_le_of_sq_le_sq (a := p) (b := Ep) (by nlinarith) hEp0
            exact (le_abs_self p).trans this
          rw [abs_le]
          constructor <;> linarith
        have h3 := mul_le_mul h1 h2 (abs_nonneg _) he
        rw [← abs_mul] at h3
        linarith [neg_abs_le (κ * (p - ε))]
      rw [particleEnergy, norm_alongLine_sq, sqrt_eq_iff_mul_self_eq (by positivity)
        (div_nonneg hnn hW0.le), ← sq, div_pow, div_pow, div_add' _ _ _ (pow_ne_zero 2 hW0.ne'),
        div_left_inj₀ (pow_ne_zero 2 hW0.ne'), hWs]
      linear_combination s * hκ - s * hem - (κ ^ 2 - e ^ 2) * hsdef
    refine ⟨alongLine P1, alongLine P2, ?_, ?_⟩
    · have e : P1 + P2 = p - ε := by
        rw [hP1, hP2, ← add_div, div_eq_iff hW0.ne']
        linear_combination (p - ε) * hsum
      rw [← e]
      simp only [alongLine, ← PiLp.single_add]
    · rw [hP1, hP2, hen mp e1 k (sqrt_nonneg _) hks he1s,
        hen mπ e2 (-k) (sqrt_nonneg _) (by rw [neg_sq, hks]) he2s, ← add_div,
        div_eq_iff hW0.ne']
      linear_combination (Ep + ε) * hsum

/-- **The threshold of Greisen, Zatsepin and Kuzmin**: a proton of momentum `p` can produce a pion on
a photon of momentum `k`, whatever the angle between them, only if its energy is at least
`m_π (2 m_p + m_π)/(4ε)`, `ε = |k|`. -/
theorem le_energy_of_photoproduction {p k P Q : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0)
    (hP : P + Q = p + k)
    (hE : particleEnergy mp P + particleEnergy mπ Q = particleEnergy mp p + ‖k‖) :
    mπ * (2 * mp + mπ) / (4 * ‖k‖) ≤ particleEnergy mp p := by
  have h := pairThreshold mp mπ P Q
  have hsq : particleEnergy mp p ^ 2 = ‖p‖ ^ 2 + mp ^ 2 := sq_sqrt (by positivity)
  have hpE : ‖p‖ ≤ particleEnergy mp p := le_sqrt_of_sq_le (by linarith [sq_nonneg mp])
  have hin : -inner ℝ p k ≤ particleEnergy mp p * ‖k‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm p k).trans
      (mul_le_mul_of_nonneg_right hpE (norm_nonneg k)))
  rw [hE, hP, norm_add_sq_real] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end PhysicsMath.Astrophysics.CosmicRays
