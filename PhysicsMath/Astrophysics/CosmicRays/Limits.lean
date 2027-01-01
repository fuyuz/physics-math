module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Electromagnetism.ChargesInFields.Motion
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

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
  `E² = |P|² + m²`, `E ≥ 0`: a particle of mass `m` and momentum `P` has the energy
  `shellEnergy m ‖P‖`.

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
  PhysicsMath.Mathematics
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

/-- **The invariant mass of two particles is at least `m₁ + m₂`.** -/
theorem pairThreshold (m₁ m₂ : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) :
    (m₁ + m₂) ^ 2
      ≤ (shellEnergy m₁ ‖P‖ + shellEnergy m₂ ‖Q‖) ^ 2 - ‖P + Q‖ ^ 2 := by
  have h1 := shellEnergy_sq m₁ ‖P‖
  have h2 := shellEnergy_sq m₂ ‖Q‖
  have h : m₁ * m₂ + ‖P‖ * ‖Q‖ ≤ shellEnergy m₁ ‖P‖ * shellEnergy m₂ ‖Q‖ := by
    unfold shellEnergy
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (m₁ * ‖Q‖ - m₂ * ‖P‖)]
  rw [norm_add_sq_real]
  nlinarith [real_inner_le_norm P Q]

/-- The momentum `(k, 0, 0)` along the line of the collision. -/
noncomputable def alongLine (k : ℝ) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 k

private theorem norm_alongLine_sq (k : ℝ) : ‖alongLine k‖ ^ 2 = k ^ 2 := by
  rw [alongLine, PiLp.norm_single, norm_eq_abs, sq_abs]

private theorem shellEnergy_norm_alongLine (m k : ℝ) :
    shellEnergy m ‖alongLine k‖ = shellEnergy m k := by
  rw [shellEnergy, norm_alongLine_sq, shellEnergy]

/-- A particle with the fraction `m/M` of the momentum `k` has the fraction `m/M` of the energy of
a particle of mass `M` and momentum `k`. -/
private theorem shellEnergy_share {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (k : ℝ) :
    shellEnergy m (m / M * k) = m / M * shellEnergy M k := by
  rw [shellEnergy, shellEnergy, ← sqrt_sq (div_nonneg hm hM.le), ← sqrt_mul (sq_nonneg _),
    sqrt_sq (div_nonneg hm hM.le)]
  congr 1
  field_simp

/-- **Above the threshold there are final states**: two particles on a line can have the total
momentum `k` and the total energy `E` if `(m₁ + m₂)² ≤ E² - k²`. With equal velocities their energy
is the smallest, `√(k² + (m₁+m₂)²)`, and it grows without bound with their relative momentum. -/
private theorem exists_momenta_of_threshold {m₁ m₂ E k : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : 0 < m₁ + m₂) (hE : 0 ≤ E) (h : (m₁ + m₂) ^ 2 ≤ E ^ 2 - k ^ 2) :
    ∃ p₁ p₂, p₁ + p₂ = k ∧ shellEnergy m₁ p₁ + shellEnergy m₂ p₂ = E := by
  set a := m₁ / (m₁ + m₂) * k with ha
  set b := m₂ / (m₁ + m₂) * k with hb
  have hab : a + b = k := by rw [ha, hb]; field_simp
  set f : ℝ → ℝ := fun t => shellEnergy m₁ (a + t) + shellEnergy m₂ (b - t) with hf
  have hf0 : f 0 ≤ E := by
    have e : f 0 = shellEnergy (m₁ + m₂) k := by
      simp only [hf, add_zero, sub_zero, ha, hb]
      rw [shellEnergy_share h₁ hM, shellEnergy_share h₂ hM, ← add_mul, ← add_div,
        div_self hM.ne', one_mul]
    rw [e, shellEnergy, sqrt_le_left hE]
    linarith
  set T := (E + |k|) / 2 with hT
  have hfT : E ≤ f T := by
    have habk : |a - b| ≤ |k| := by
      have e : a - b = (m₁ - m₂) / (m₁ + m₂) * k := by rw [ha, hb]; ring
      rw [e, abs_mul, abs_div, abs_of_pos hM]
      refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hM).2 ?_)
      rw [abs_le]
      constructor <;> linarith
    have l1 : a + T ≤ shellEnergy m₁ (a + T) := le_shellEnergy _ _
    have l2 : T - b ≤ shellEnergy m₂ (b - T) := by
      have e : shellEnergy m₂ (b - T) = shellEnergy m₂ (T - b) := by
        rw [shellEnergy, shellEnergy, sub_sq_comm]
      rw [e]
      exact le_shellEnergy _ _
    simp only [hf]
    linarith [neg_abs_le (a - b)]
  have hc : Continuous f :=
    ((continuous_shellEnergy m₁).comp (continuous_const_add a)).add
      ((continuous_shellEnergy m₂).comp (continuous_sub_left b))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show 0 ≤ T by positivity) hc.continuousOn ⟨hf0, hfT⟩
  exact ⟨a + t, b - t, by linear_combination hab, ht⟩

/-- **A head-on collision** `p + γ → p + π⁰` of a proton of momentum `p` with a photon of energy
`ε`: final momenta that conserve energy and momentum exist iff
`m_π (2 m_p + m_π) ≤ 2 ε (E + p)`. -/
theorem exists_photoproduction_iff (hmp : 0 < mp) (hmπ : 0 ≤ mπ) :
    (∃ P Q : EuclideanSpace ℝ (Fin 3), P + Q = alongLine (p - ε) ∧
        shellEnergy mp ‖P‖ + shellEnergy mπ ‖Q‖ = shellEnergy mp ‖alongLine p‖ + ε) ↔
      mπ * (2 * mp + mπ) ≤ 2 * ε * (shellEnergy mp ‖alongLine p‖ + p) := by
  rw [shellEnergy_norm_alongLine]
  set Ep := shellEnergy mp p with hEp
  have hsq : Ep ^ 2 = p ^ 2 + mp ^ 2 := shellEnergy_sq _ _
  have hs : (Ep + ε) ^ 2 - (p - ε) ^ 2 = mp ^ 2 + 2 * ε * (Ep + p) := by linear_combination hsq
  constructor
  · rintro ⟨P, Q, hP, hE⟩
    have h := pairThreshold mp mπ P Q
    rw [hE, hP, norm_alongLine_sq, hs] at h
    linear_combination h
  · intro h
    have hEpp : 0 < Ep + p := by
      have : |p| < Ep :=
        abs_lt_of_sq_lt_sq (by rw [hsq]; exact lt_add_of_pos_right _ (by positivity))
        (shellEnergy_nonneg _ _)
      linarith [neg_abs_le p]
    have hε : 0 ≤ ε := by
      have h0 : 0 ≤ 2 * ε * (Ep + p) := (mul_nonneg hmπ (by positivity)).trans h
      linarith [nonneg_of_mul_nonneg_left h0 hEpp]
    obtain ⟨p₁, p₂, hp, he⟩ := exists_momenta_of_threshold (E := Ep + ε) (k := p - ε) hmp.le hmπ
      (add_pos_of_pos_of_nonneg hmp hmπ) (add_nonneg (shellEnergy_nonneg _ _) hε)
      (by rw [hs]; linear_combination h)
    refine ⟨alongLine p₁, alongLine p₂, ?_, ?_⟩
    · rw [← hp]
      simp only [alongLine, ← PiLp.single_add]
    · rw [shellEnergy_norm_alongLine, shellEnergy_norm_alongLine, he]

/-- **The threshold of Greisen, Zatsepin and Kuzmin**: a proton of momentum `p` can produce a pion
on a photon of momentum `k`, whatever the angle between them, only if its energy is at least
`m_π (2 m_p + m_π)/(4ε)`, `ε = |k|`. -/
theorem le_energy_of_photoproduction {p k P Q : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0)
    (hP : P + Q = p + k)
    (hE : shellEnergy mp ‖P‖ + shellEnergy mπ ‖Q‖ = shellEnergy mp ‖p‖ + ‖k‖) :
    mπ * (2 * mp + mπ) / (4 * ‖k‖) ≤ shellEnergy mp ‖p‖ := by
  have h := pairThreshold mp mπ P Q
  have hsq := shellEnergy_sq mp ‖p‖
  have hpE : ‖p‖ ≤ shellEnergy mp ‖p‖ := le_shellEnergy _ _
  have hin : -inner ℝ p k ≤ shellEnergy mp ‖p‖ * ‖k‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm p k).trans
      (mul_le_mul_of_nonneg_right hpE (norm_nonneg k)))
  rw [hE, hP, norm_add_sq_real] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end PhysicsMath.Astrophysics.CosmicRays
