module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.Elliptic
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.Inspiral

/-!
# The decay of the orbit of a binary pulsar

The energy `-G m₁ m₂/(2a)` of an ellipse changes at the rate of the mean radiated power. With
Kepler's third law `4π² a³ = G M P_b²` the orbital period then changes at the rate
`P_b' = -(192π/5) (2πG/(c³ P_b))^(5/3) m₁ m₂ M^(-1/3) F(e)`.
For the binary pulsar PSR B1913+16 of Hulse and Taylor this gives a value between
`-2.41·10⁻¹²` and `-2.39·10⁻¹²`. Weisberg and Huang report the observed decay, after the
corrections for the motion of the galaxy, as `(-2.398 ± 0.004)·10⁻¹²`: an observation, not a
theorem.

## Physical assumptions
- A binary on an ellipse and its mean power, `Binaries/Elliptic.lean`, with its assumptions.
- **Balance of energy (adiabatic approximation)**: the energy of the ellipse changes at the rate
  of minus the mean power over one period, as if the orbit at each time were an ellipse of
  Newton's motion.
- The masses, the eccentricity and the period of the pulsar are measured inputs.

## Main definitions
- `orbitalPeriod G M a`, `periodDecayRate G c m₁ m₂ e P`

## Main results
- `hasDerivAt_orbitalPeriod`: the decay of the period from the balance of energy
- `periodDecayRate_hulseTaylor_mem`

## References
- R. A. Hulse, J. H. Taylor, *Discovery of a pulsar in a binary system*, Astrophys. J. **195**,
  L51 (1975)
- J. M. Weisberg, Y. Huang, *Relativistic Measurements from Timing the Binary Pulsar PSR B1913+16*,
  Astrophys. J. **829**, 55 (2016)
- P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, Phys.
  Rev. **131**, 435 (1963)
-/

@[expose] public section

open Set
open scoped Real

namespace PhysicsMath.Relativity.GravitationalWaves

/-- **Kepler's third law**: the period `2π √(a³/(G M))` of an ellipse. -/
noncomputable def orbitalPeriod (G M a : ℝ) : ℝ :=
  2 * π * √(a ^ 3 / (G * M))

/-- The rate `-(192π/5) (2πG/(c³ P))^(5/3) m₁ m₂ M^(-1/3) F(e)` of the change of the period. -/
noncomputable def periodDecayRate (G c m₁ m₂ e P : ℝ) : ℝ :=
  -(192 * π / 5) * (2 * π * G / (c ^ 3 * P)) ^ (5 / 3 : ℝ) * (m₁ * m₂)
    * (m₁ + m₂) ^ (-(1 / 3) : ℝ) * petersFactor e

/-- **The decay of the period**: if the energy of the orbit with the semi-major axis `a(t)` changes
at the rate of minus the mean power, then the period `P_b(t)` changes at the rate
`periodDecayRate`. The eccentricity enters through its value at the time `t`. -/
theorem hasDerivAt_orbitalPeriod {G c m₁ m₂ e : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁)
    (h2 : 0 < m₂) {a : ℝ → ℝ} {t d : ℝ} (ha : 0 < a t) (hd : HasDerivAt a d t)
    (hbal : HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s))
      (-ellipticMeanPower G c m₁ m₂ (a t) e) t) :
    HasDerivAt (fun s => orbitalPeriod G (m₁ + m₂) (a s))
      (periodDecayRate G c m₁ m₂ e (orbitalPeriod G (m₁ + m₂) (a t))) t := by
  have hM := add_pos h1 h2
  have hGM := mul_pos hG hM
  -- the derivative of the semi-major axis from the balance of energy
  have hE : HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s))
      (G * m₁ * m₂ / (2 * a t ^ 2) * d) t := by
    have h0 := ((hd.fun_inv ha.ne').const_mul (-(G * m₁ * m₂) / 2))
    have e' : (fun s => orbitEnergy G m₁ m₂ (a s))
        = fun s => -(G * m₁ * m₂) / 2 * (a s)⁻¹ := by
      funext s
      rw [orbitEnergy]
      ring
    rw [e']
    refine h0.congr_deriv ?_
    have := ha.ne'
    field_simp
  have hd' : d = -(64 / 5 * (G ^ 3 / c ^ 5) * (m₁ * m₂ * (m₁ + m₂)) / a t ^ 3)
      * petersFactor e := by
    have h := hE.unique hbal
    rw [ellipticMeanPower] at h
    have hk : G * m₁ * m₂ / (2 * a t ^ 2) ≠ 0 := by
      have := ha.ne'
      positivity
    refine mul_left_cancel₀ hk (h.trans ?_)
    have := ha.ne'
    have := hc.ne'
    field_simp
    ring
  -- the derivative of the period
  have hf : HasDerivAt (fun s => a s ^ 3 / (G * (m₁ + m₂)))
      (3 * a t ^ 2 * d / (G * (m₁ + m₂))) t := by
    exact (hd.fun_pow 3).div_const _
  have hpos : 0 < a t ^ 3 / (G * (m₁ + m₂)) := div_pos (pow_pos ha 3) hGM
  refine ((hf.sqrt hpos.ne').const_mul (2 * π)).congr_deriv ?_
  -- write everything with `Ω = √(G M/a³)` and the cube root `g` of `G M`
  set w : ℝ := (a t ^ 3 / (G * (m₁ + m₂))) ^ (1 / 6 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hpos _
  have hw6 : w ^ 6 = a t ^ 3 / (G * (m₁ + m₂)) := by
    rw [hw, ← Real.rpow_mul_natCast hpos.le]
    norm_num
  set g := (G * (m₁ + m₂)) ^ (1 / 3 : ℝ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hGM _
  have hg3 : g ^ 3 = G * (m₁ + m₂) := by
    rw [hg, ← Real.rpow_mul_natCast hGM.le]
    norm_num
  have hroot : √(a t ^ 3 / (G * (m₁ + m₂))) = w ^ 3 := by
    rw [← hw6, show w ^ 6 = (w ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hw0.le 3)]
  have haw : a t = g * w ^ 2 := by
    have h3 : a t ^ 3 = (g * w ^ 2) ^ 3 := by
      rw [mul_pow, hg3, show (w ^ 2) ^ 3 = w ^ 6 by ring, hw6]
      have := hG.ne'
      have := hM.ne'
      field_simp
    exact (pow_left_inj₀ ha.le (by positivity) three_ne_zero).1 h3
  have hrate : (2 * π * G / (c ^ 3 * orbitalPeriod G (m₁ + m₂) (a t))) ^ (5 / 3 : ℝ)
      = G ^ 2 / (c ^ 5 * w ^ 5 * G ^ (1 / 3 : ℝ)) := by
    have hbase : 2 * π * G / (c ^ 3 * orbitalPeriod G (m₁ + m₂) (a t))
        = G / (c ^ 3 * w ^ 3) := by
      rw [orbitalPeriod, hroot]
      have := Real.pi_ne_zero
      field_simp
    have hc5 : (c ^ 3) ^ (5 / 3 : ℝ) = c ^ 5 := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c 5]
      norm_num
    have hw5 : (w ^ 3) ^ (5 / 3 : ℝ) = w ^ 5 := by
      rw [← Real.rpow_natCast w 3, ← Real.rpow_mul hw0.le, ← Real.rpow_natCast w 5]
      norm_num
    have hG5 : G ^ (5 / 3 : ℝ) = G ^ 2 / G ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast G 2, ← Real.rpow_sub hG]
      norm_num
    rw [hbase, Real.div_rpow hG.le (by positivity),
      Real.mul_rpow (pow_nonneg hc.le _) (pow_nonneg hw0.le _), hc5, hw5, hG5]
    have := (Real.rpow_pos_of_pos hG (1 / 3)).ne'
    field_simp
  have hMr : G ^ (1 / 3 : ℝ) * (m₁ + m₂) ^ (1 / 3 : ℝ) = g := by
    rw [hg, Real.mul_rpow hG.le hM.le]
  have hMneg : (m₁ + m₂) ^ (-(1 / 3) : ℝ) = G ^ (1 / 3 : ℝ) / g := by
    rw [Real.rpow_neg hM.le, ← hMr]
    have := (Real.rpow_pos_of_pos hG (1 / 3)).ne'
    have := (Real.rpow_pos_of_pos hM (1 / 3)).ne'
    field_simp
  have hMg : m₁ + m₂ = g ^ 3 / G := by
    rw [hg3]
    have := hG.ne'
    field_simp
  rw [periodDecayRate, hrate, hMneg, hroot, hd', haw, hMg]
  have := hg0.ne'
  have := hw0.ne'
  have := hc.ne'
  have := hG.ne'
  have := (Real.rpow_pos_of_pos hG (1 / 3)).ne'
  field_simp
  ring

/-! ### The pulsar of Hulse and Taylor -/

/-- With the masses `μᵢ M` in units of a mass `M`, the decay rate depends on `G`, `c` and `M` only
through the time `T = G M/c³`. -/
theorem periodDecayRate_mul_mass {G c M μ₁ μ₂ e P : ℝ} (hG : 0 < G) (hc : 0 < c) (hM : 0 < M)
    (hμ : 0 < μ₁ + μ₂) (hP : 0 < P) :
    periodDecayRate G c (μ₁ * M) (μ₂ * M) e P
      = -(192 * π / 5) * (2 * π * (G * M / c ^ 3) / P) ^ (5 / 3 : ℝ) * (μ₁ * μ₂)
        * (μ₁ + μ₂) ^ (-(1 / 3) : ℝ) * petersFactor e := by
  have h1 : 2 * π * (G * M / c ^ 3) / P = 2 * π * G / (c ^ 3 * P) * M := by ring
  have h2 : M ^ (5 / 3 : ℝ) = M ^ 2 * M ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM]
    norm_num
  rw [periodDecayRate, h1, Real.mul_rpow (x := 2 * π * G / (c ^ 3 * P)) (by positivity) hM.le,
    h2, show μ₁ * M + μ₂ * M = (μ₁ + μ₂) * M by ring, Real.mul_rpow hμ.le hM.le]
  ring

/-- **PSR B1913+16**: with `G M_☉/c³ = 4.925490947·10⁻⁶ s`, the masses `1.438 M_☉` and
`1.390 M_☉`, the eccentricity `0.617134` and the period `27906.98 s`, the period changes at a rate
between `-2.41·10⁻¹²` and `-2.39·10⁻¹²`. (Observed, after the corrections for the motion in the
galaxy: `(-2.398 ± 0.004)·10⁻¹²`, Weisberg and Huang.) -/
theorem periodDecayRate_hulseTaylor_mem {G c M : ℝ} (hG : 0 < G) (hc : 0 < c) (hM : 0 < M)
    (h : G * M / c ^ 3 = 4.925490947e-6) :
    periodDecayRate G c (1.438 * M) (1.390 * M) 0.617134 27906.98
      ∈ Ioo (-2.41e-12) (-2.39e-12) := by
  rw [periodDecayRate_mul_mass hG hc hM (by norm_num) (by norm_num), h]
  set x : ℝ := (2 * π * 4.925490947e-6 / 27906.98) ^ (5 / 3 : ℝ) with hx
  set y : ℝ := (1.438 + 1.390 : ℝ) ^ (-(1 / 3) : ℝ) with hy
  set F : ℝ := petersFactor 0.617134 with hF
  set V : ℝ := 192 * π / 5 * x * (1.438 * 1.390) * y * F with hV
  have hπ := Real.pi_pos
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hb : (0 : ℝ) < 1 - 0.617134 ^ 2 := by norm_num
  have hF0 : 0 < F := by
    rw [hF, petersFactor]
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hb _)
  have hV0 : 0 < V := by positivity
  have hx3 : x ^ 3 = (2 * π * 4.925490947e-6 / 27906.98) ^ 5 := by
    rw [hx, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ 5]
    norm_num
  have hy3 : y ^ 3 = (1.438 + 1.390 : ℝ)⁻¹ := by
    rw [hy, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_neg_one]
    norm_num
  have hF2 : F ^ 2 = (1 + 73 / 24 * 0.617134 ^ 2 + 37 / 96 * 0.617134 ^ 4) ^ 2
      / (1 - 0.617134 ^ 2) ^ 7 := by
    rw [hF, petersFactor, div_pow, ← Real.rpow_mul_natCast hb.le,
      ← Real.rpow_natCast (1 - 0.617134 ^ 2) 7]
    norm_num
  have h6 : V ^ 6 = ((192 / 5) ^ 6 * (2 * 4.925490947e-6 / 27906.98) ^ 10
      * (1.438 * 1.390) ^ 6 * ((1.438 + 1.390 : ℝ)⁻¹) ^ 2
      * ((1 + 73 / 24 * 0.617134 ^ 2 + 37 / 96 * 0.617134 ^ 4) ^ 2
        / (1 - 0.617134 ^ 2) ^ 7) ^ 3) * π ^ 16 := by
    have e : V ^ 6 = (192 * π / 5) ^ 6 * (x ^ 3) ^ 2 * (1.438 * 1.390) ^ 6 * (y ^ 3) ^ 2
        * (F ^ 2) ^ 3 := by
      rw [hV]
      ring
    rw [e, hx3, hy3, hF2]
    ring
  have hlo : (2.39e-12 : ℝ) < V := by
    refine lt_of_pow_lt_pow_left₀ 6 hV0.le ?_
    rw [h6]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 16) (by norm_num))
    norm_num
  have hhi : V < (2.41e-12 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
    rw [h6]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hπ.le Real.pi_lt_d4.le 16) (by norm_num)) ?_
    norm_num
  have e : -(192 * π / 5) * x * (1.438 * 1.390) * y * F = -V := by
    rw [hV]
    ring
  rw [e]
  exact ⟨neg_lt_neg hhi, neg_lt_neg hlo⟩

end PhysicsMath.Relativity.GravitationalWaves
