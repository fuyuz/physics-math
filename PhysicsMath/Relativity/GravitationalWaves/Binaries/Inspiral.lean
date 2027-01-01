module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Astrophysics.AccretionDiscs.ThinDisc
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.Circular

/-!
# The inspiral of a circular binary

The energy of the waves is taken from the orbit. On a circle the radius then obeys
`a' = -β/a³`, `β = (64/5)(G³/c⁵) m₁ m₂ M`, so that `a⁴ = a₀⁴ - 4βt`: the bodies meet at
`t_c = 5 c⁵ a₀⁴/(256 G³ m₁ m₂ M)`. The orbital angular frequency grows as
`ω' = (96/5)(G ℳ/c³)^(5/3) ω^(11/3)` with the **chirp mass** `ℳ = (m₁m₂)^(3/5)/M^(1/5)`, the only
combination of the masses that the frequency shows.

## Physical assumptions
- A circular binary and its power `P`, `Binaries/Circular.lean`, with its assumptions.
- **Balance of energy (adiabatic approximation)**: the energy `-G m₁ m₂/(2a)` of the orbit changes
  at the rate `-P`, as if the orbit at each instant were a circle of Newton's motion. This needs
  `|a'| ≪ a ω`, that is `(64/5)(μ/M)(G M/(c² a))^(5/2) ≪ 1` (`shrinking_ratio`); it fails before
  the bodies meet.

## Main definitions
- `orbitEnergy G m₁ m₂ a`, `shrinkingConstant G c m₁ m₂`, `inspiralRadius`, `coalescenceTime`
- `chirpMass m₁ m₂`

## Main results
- `balance_iff`: the balance of energy is `a' = -β/a³`
- `hasDerivAt_inspiralRadius`, `eqOn_inspiralRadius`: the one solution with `a(0) = a₀`
- `shrinking_ratio`: how adiabatic the motion is
- `hasDerivAt_orbitalFrequency`, `orbitalFrequency_eq`, `orbitalFrequency_apply`: the chirp
- `chirp_time_left_mem`, `coalescenceTime_earth_sun`

## References
- P. C. Peters, *Gravitational Radiation and the Motion of Two Point Masses*, Phys. Rev. **136**,
  B1224 (1964)
- B. P. Abbott et al., *Observation of Gravitational Waves from a Binary Black Hole Merger*, Phys.
  Rev. Lett. **116**, 061102 (2016)
-/

@[expose] public section

open Set
open scoped Real

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The energy `-G m₁ m₂/(2a)` of a circular orbit of Newton's motion. -/
noncomputable def orbitEnergy (G m₁ m₂ a : ℝ) : ℝ :=
  -(G * m₁ * m₂) / (2 * a)

/-- The constant `β = (64/5)(G³/c⁵) m₁ m₂ M` in `a' = -β/a³`. -/
noncomputable def shrinkingConstant (G c m₁ m₂ : ℝ) : ℝ :=
  64 / 5 * (G ^ 3 / c ^ 5) * (m₁ * m₂ * (m₁ + m₂))

/-- The time `t_c = a₀⁴/(4β) = 5c⁵a₀⁴/(256 G³m₁m₂M)` at which the radius vanishes. -/
noncomputable def coalescenceTime (G c m₁ m₂ a₀ : ℝ) : ℝ :=
  5 * c ^ 5 * a₀ ^ 4 / (256 * G ^ 3 * (m₁ * m₂ * (m₁ + m₂)))

/-- The radius `(a₀⁴ - 4βt)^(1/4)` of the shrinking circle. -/
noncomputable def inspiralRadius (β a₀ t : ℝ) : ℝ :=
  (a₀ ^ 4 - 4 * β * t) ^ (4⁻¹ : ℝ)

/-- **The balance of energy** `dE/dt = -P` of a circular orbit is the equation `a' = -β/a³`. -/
theorem balance_iff {G c m₁ m₂ : ℝ} (hG : G ≠ 0) (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) {a : ℝ → ℝ}
    {t d : ℝ} (hd : HasDerivAt a d t) (ha : a t ≠ 0) :
    HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s)) (-circularPower G c m₁ m₂ (a t)) t ↔
      d = -shrinkingConstant G c m₁ m₂ / a t ^ 3 := by
  have h : HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s))
      (G * m₁ * m₂ / (2 * a t ^ 2) * d) t := by
    have h0 := ((hd.fun_inv ha).const_mul (-(G * m₁ * m₂) / 2))
    have e : (fun s => orbitEnergy G m₁ m₂ (a s))
        = fun s => -(G * m₁ * m₂) / 2 * (a s)⁻¹ := by
      funext s
      rw [orbitEnergy]
      ring
    rw [e]
    refine h0.congr_deriv ?_
    field_simp
  have hk : G * m₁ * m₂ / (2 * a t ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hG h1) h2) (mul_ne_zero two_ne_zero (pow_ne_zero _ ha))
  have hP : -circularPower G c m₁ m₂ (a t)
      = G * m₁ * m₂ / (2 * a t ^ 2) * (-shrinkingConstant G c m₁ m₂ / a t ^ 3) := by
    rw [circularPower, shrinkingConstant]
    field_simp
    ring
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · exact mul_left_cancel₀ hk ((h.unique h').trans hP)
  · rw [hP, ← h']
    exact h

private theorem inspiralRadius_pow {β a₀ t : ℝ} (h : 0 ≤ a₀ ^ 4 - 4 * β * t) :
    inspiralRadius β a₀ t ^ 4 = a₀ ^ 4 - 4 * β * t :=
  Real.rpow_inv_natCast_pow h (n := 4) (by norm_num)

theorem inspiralRadius_pos {β a₀ t : ℝ} (h : 0 < a₀ ^ 4 - 4 * β * t) :
    0 < inspiralRadius β a₀ t :=
  Real.rpow_pos_of_pos h _

theorem inspiralRadius_zero {β a₀ : ℝ} (h : 0 ≤ a₀) : inspiralRadius β a₀ 0 = a₀ := by
  rw [inspiralRadius, mul_zero, sub_zero]
  exact Real.pow_rpow_inv_natCast h (n := 4) (by norm_num)

/-- `inspiralRadius` solves `a' = -β/a³` as long as `a₀⁴ > 4βt`. -/
theorem hasDerivAt_inspiralRadius {β a₀ t : ℝ} (h : 0 < a₀ ^ 4 - 4 * β * t) :
    HasDerivAt (inspiralRadius β a₀) (-β / inspiralRadius β a₀ t ^ 3) t := by
  have h1 : HasDerivAt (fun s => a₀ ^ 4 - 4 * β * s) (-(4 * β)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * β)).const_sub (a₀ ^ 4)
  refine (h1.rpow_const (p := (4⁻¹ : ℝ)) (Or.inl h.ne')).congr_deriv ?_
  have hr := (inspiralRadius_pos h).ne'
  have e : (a₀ ^ 4 - 4 * β * t) ^ ((4⁻¹ : ℝ) - 1)
      = inspiralRadius β a₀ t / inspiralRadius β a₀ t ^ 4 := by
    rw [Real.rpow_sub_one h.ne', inspiralRadius_pow h.le, inspiralRadius]
  rw [e]
  field_simp

/-- **The only solution**: a positive solution of `a' = -β/a³` on `[0, T]` with `a(0) = a₀` is
`inspiralRadius`, that is `a⁴ = a₀⁴ - 4βt`. -/
theorem eqOn_inspiralRadius {β a₀ T : ℝ} {a : ℝ → ℝ} (h0 : a 0 = a₀)
    (hpos : ∀ t ∈ Icc 0 T, 0 < a t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt a (-β / a t ^ 3) t) :
    EqOn a (inspiralRadius β a₀) (Icc 0 T) := by
  intro t ht
  have hq : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => a s ^ 4 + 4 * β * s) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s => 4 * β * s) (4 * β) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * β)
    refine (((hd s hs).fun_pow 4).fun_add h1).congr_deriv ?_
    have := (hpos s hs).ne'
    push_cast
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := fun s => a s ^ 4 + 4 * β * s)
    (fun s hs => (hq s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hq s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  simp only [mul_zero, add_zero, h0] at hconst
  have h4 : a t ^ 4 = a₀ ^ 4 - 4 * β * t := by linear_combination hconst
  rw [inspiralRadius, ← h4]
  exact (Real.pow_rpow_inv_natCast (hpos t ht).le (n := 4) (by norm_num)).symm

/-- The radius stays positive exactly until `t_c`. -/
theorem sub_pos_iff_lt_coalescenceTime {G c m₁ m₂ a₀ t : ℝ} (hG : 0 < G) (hc : 0 < c)
    (h1 : 0 < m₁) (h2 : 0 < m₂) :
    0 < a₀ ^ 4 - 4 * shrinkingConstant G c m₁ m₂ * t ↔ t < coalescenceTime G c m₁ m₂ a₀ := by
  have hβ : 0 < shrinkingConstant G c m₁ m₂ := by
    unfold shrinkingConstant
    positivity
  have h : coalescenceTime G c m₁ m₂ a₀ = a₀ ^ 4 / (4 * shrinkingConstant G c m₁ m₂) := by
    have := (add_pos h1 h2).ne'
    unfold coalescenceTime shrinkingConstant
    field_simp
    ring
  rw [h, lt_div_iff₀ (by positivity), sub_pos, mul_comm t]

/-- **How adiabatic the inspiral is**: the radius changes in the time `1/ω` by the fraction
`|a'|/(a ω) = (64/5)(μ/M)(G M/(c² a))^(5/2)`. -/
theorem shrinking_ratio {G c m₁ m₂ a ω : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁)
    (h2 : 0 < m₂) (ha : 0 < a) (hω : 0 < ω) (h3 : ω ^ 2 * a ^ 3 = G * (m₁ + m₂)) :
    |-shrinkingConstant G c m₁ m₂ / a ^ 3| / (a * ω)
      = 64 / 5 * (m₁ * m₂ / (m₁ + m₂) / (m₁ + m₂))
        * √(G * (m₁ + m₂) / (c ^ 2 * a)) ^ 5 := by
  have hM := add_pos h1 h2
  have hβ : 0 < shrinkingConstant G c m₁ m₂ := by
    unfold shrinkingConstant
    positivity
  have hs : √(G * (m₁ + m₂) / (c ^ 2 * a)) = a * ω / c := by
    rw [← h3, show ω ^ 2 * a ^ 3 / (c ^ 2 * a) = (a * ω / c) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have hG3 : G = ω ^ 2 * a ^ 3 / (m₁ + m₂) := by
    rw [h3]
    field_simp
  rw [neg_div, abs_neg, abs_of_pos (div_pos hβ (pow_pos ha 3)), hs, shrinkingConstant, hG3]
  field_simp

/-! ### The chirp -/

/-- The chirp mass `ℳ = (m₁ m₂)^(3/5)/M^(1/5)`. -/
noncomputable def chirpMass (m₁ m₂ : ℝ) : ℝ :=
  (m₁ * m₂) ^ (3 / 5 : ℝ) / (m₁ + m₂) ^ (1 / 5 : ℝ)

/-- `ℳ^(5/3) = m₁ m₂/M^(1/3)`. -/
theorem chirpMass_rpow {m₁ m₂ : ℝ} (h1 : 0 < m₁) (h2 : 0 < m₂) :
    chirpMass m₁ m₂ ^ (5 / 3 : ℝ) = m₁ * m₂ / (m₁ + m₂) ^ (1 / 3 : ℝ) := by
  have hp := mul_pos h1 h2
  have hM := add_pos h1 h2
  rw [chirpMass, Real.div_rpow (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hM.le]
  norm_num

/-- The orbital angular frequency `ω = √(G M/a³)`: Kepler's angular velocity for `μ = G M`. -/
noncomputable def orbitalFrequency (G M a : ℝ) : ℝ :=
  PhysicsMath.Astrophysics.AccretionDiscs.keplerFrequency (G * M) a

/-- The constant `K = (G ℳ/c³)^(5/3)` of the chirp. -/
noncomputable def chirpConstant (G c m₁ m₂ : ℝ) : ℝ :=
  (G * chirpMass m₁ m₂ / c ^ 3) ^ (5 / 3 : ℝ)

theorem chirpConstant_pos {G c m₁ m₂ : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    0 < chirpConstant G c m₁ m₂ := by
  have hM := add_pos h1 h2
  unfold chirpConstant chirpMass
  positivity

/-- `K = G^(5/3) m₁ m₂/(M^(1/3) c⁵)`, written with the cube root `g = (G M)^(1/3)`. -/
theorem chirpConstant_eq {G c m₁ m₂ : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    chirpConstant G c m₁ m₂
      = G ^ 2 * m₁ * m₂ / (c ^ 5 * (G * (m₁ + m₂)) ^ (1 / 3 : ℝ)) := by
  have hM := add_pos h1 h2
  have hch : 0 ≤ chirpMass m₁ m₂ := by
    unfold chirpMass
    positivity
  have hc5 : (c ^ 3) ^ (5 / 3 : ℝ) = c ^ 5 := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c 5]
    norm_num
  have hG5 : G ^ (5 / 3 : ℝ) = G ^ 2 / G ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast G 2, ← Real.rpow_sub hG]
    norm_num
  rw [chirpConstant, Real.div_rpow (mul_nonneg hG.le hch) (pow_nonneg hc.le _),
    Real.mul_rpow hG.le hch, chirpMass_rpow h1 h2, hc5, hG5, Real.mul_rpow hG.le hM.le]
  have := (Real.rpow_pos_of_pos hG (1 / 3)).ne'
  have := (Real.rpow_pos_of_pos hM (1 / 3)).ne'
  field_simp

/-- **The chirp**: along the inspiral `ω' = (96/5)(G ℳ/c³)^(5/3) ω^(11/3)`. -/
theorem hasDerivAt_orbitalFrequency {G c m₁ m₂ : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁)
    (h2 : 0 < m₂) {a : ℝ → ℝ} {t : ℝ} (ha : 0 < a t)
    (hd : HasDerivAt a (-shrinkingConstant G c m₁ m₂ / a t ^ 3) t) :
    HasDerivAt (fun s => orbitalFrequency G (m₁ + m₂) (a s))
      (96 / 5 * chirpConstant G c m₁ m₂
        * orbitalFrequency G (m₁ + m₂) (a t) ^ (11 / 3 : ℝ)) t := by
  have hM := add_pos h1 h2
  have hGM := mul_pos hG hM
  have hf : HasDerivAt (fun s => G * (m₁ + m₂) / a s ^ 3)
      (G * (m₁ + m₂) * (3 * shrinkingConstant G c m₁ m₂ / a t ^ 7)) t := by
    have h0 := ((hd.fun_pow 3).fun_inv (pow_ne_zero 3 ha.ne')).const_mul (G * (m₁ + m₂))
    refine h0.congr_deriv ?_
    have := ha.ne'
    push_cast
    field_simp
  have hpos : 0 < G * (m₁ + m₂) / a t ^ 3 := div_pos hGM (pow_pos ha 3)
  refine (hf.sqrt hpos.ne').congr_deriv ?_
  -- write everything with `ω` and the cube root `g` of `G M`
  set ω := orbitalFrequency G (m₁ + m₂) (a t) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 hpos
  have hω2 : ω ^ 2 = G * (m₁ + m₂) / a t ^ 3 := Real.sq_sqrt hpos.le
  set g := (G * (m₁ + m₂)) ^ (1 / 3 : ℝ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hGM _
  have hg3 : g ^ 3 = G * (m₁ + m₂) := by
    rw [hg, ← Real.rpow_mul_natCast hGM.le]
    norm_num
  set w := ω ^ (1 / 3 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hω0 _
  have hw3 : w ^ 3 = ω := by
    rw [hw, ← Real.rpow_mul_natCast hω0.le]
    norm_num
  have h11 : ω ^ (11 / 3 : ℝ) = w ^ 11 := by
    rw [hw, ← Real.rpow_mul_natCast hω0.le]
    norm_num
  have haw : a t = g / w ^ 2 := by
    have h3 : a t ^ 3 = (g / w ^ 2) ^ 3 := by
      rw [div_pow, hg3, show (w ^ 2) ^ 3 = (w ^ 3) ^ 2 by ring, hw3, hω2]
      have := ha.ne'
      have := hGM.ne'
      field_simp
    exact (pow_left_inj₀ ha.le (by positivity) three_ne_zero).1 h3
  have hroot : √(G * (m₁ + m₂) / a t ^ 3) = w ^ 3 := by
    rw [hw3, hω, orbitalFrequency, PhysicsMath.Astrophysics.AccretionDiscs.keplerFrequency]
  have hm : m₁ * m₂ = chirpConstant G c m₁ m₂ * (c ^ 5 * g) / G ^ 2 := by
    rw [chirpConstant_eq hG hc h1 h2, ← hg]
    have := hg0.ne'
    have := hc.ne'
    have := hG.ne'
    field_simp
  have hMg : m₁ + m₂ = g ^ 3 / G := by
    rw [hg3]
    have := hG.ne'
    field_simp
  rw [hroot, h11, shrinkingConstant, hm, haw, hMg]
  have := hg0.ne'
  have := hw0.ne'
  have := hc.ne'
  have := hG.ne'
  field_simp
  ring

/-- **The frequency as a function of time**: let `ω > 0` solve `ω' = (96/5) K ω^(11/3)` on
`[0, T]` and let `t_c = (5/256) ω(0)^(-8/3)/K`. Then at every time of `[0, T]` the time that is left
is `t_c - t = (5/256) ω(t)^(-8/3)/K`, that is `ω(t) = (5/(256 (t_c - t)))^(3/8) K^(-3/8)`. With
`K = chirpConstant = (G ℳ/c³)^(5/3)` this is the chirp. -/
theorem orbitalFrequency_eq {K T tc : ℝ} (hK : 0 < K) {ω : ℝ → ℝ} (hpos : ∀ t ∈ Icc 0 T, 0 < ω t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt ω (96 / 5 * K * ω t ^ (11 / 3 : ℝ)) t)
    (h0 : tc = 5 / 256 * ω 0 ^ (-(8 / 3) : ℝ) / K) :
    ∀ t ∈ Icc 0 T, tc - t = 5 / 256 * ω t ^ (-(8 / 3) : ℝ) / K := by
  intro t ht
  have hq : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s => 5 / 256 * ω s ^ (-(8 / 3) : ℝ) / K + s) 0 s := by
    intro s hs
    have hw := hpos s hs
    have h1 := (hd s hs).rpow_const (p := (-(8 / 3) : ℝ)) (Or.inl hw.ne')
    refine (((h1.const_mul (5 / 256)).div_const K).fun_add (hasDerivAt_id' s)).congr_deriv ?_
    have e : ω s ^ (11 / 3 : ℝ) * ω s ^ ((-(8 / 3) : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add hw]
      norm_num
    generalize ω s ^ (11 / 3 : ℝ) = A at e ⊢
    generalize ω s ^ ((-(8 / 3) : ℝ) - 1) = B at e ⊢
    have := hK.ne'
    field_simp
    linear_combination (-768 : ℝ) * e
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := fun s => 5 / 256 * ω s ^ (-(8 / 3) : ℝ) / K + s)
    (fun s hs => (hq s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hq s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  simp only [add_zero, ← h0] at hconst
  linear_combination -hconst

/-- The chirp solved for the frequency: `ω(t) = (5/(256 (t_c - t)))^(3/8) K^(-3/8)`. -/
theorem orbitalFrequency_apply {K T tc : ℝ} (hK : 0 < K) {ω : ℝ → ℝ}
    (hpos : ∀ t ∈ Icc 0 T, 0 < ω t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt ω (96 / 5 * K * ω t ^ (11 / 3 : ℝ)) t)
    (h0 : tc = 5 / 256 * ω 0 ^ (-(8 / 3) : ℝ) / K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ω t = (5 / (256 * (tc - t))) ^ (3 / 8 : ℝ) * K ^ (-(3 / 8) : ℝ) := by
  have hw := hpos t ht
  have h : 5 / (256 * (tc - t)) = ω t ^ (8 / 3 : ℝ) * K := by
    rw [orbitalFrequency_eq hK hpos hd h0 t ht, Real.rpow_neg hw.le]
    have := (Real.rpow_pos_of_pos hw (8 / 3)).ne'
    have := hK.ne'
    field_simp
  rw [h, Real.mul_rpow (Real.rpow_nonneg hw.le _) hK.le, ← Real.rpow_mul hw.le, mul_assoc,
    ← Real.rpow_add hK]
  norm_num

/-! ### Numbers -/

/-- **The chirp of 2015**: with the chirp mass of `30` solar masses
(`G M_☉/c³ = 4.925490947·10⁻⁶ s`), a binary whose waves have the frequency `35` Hz — orbital
angular frequency `35π /s` — has between `0.16` and `0.18` seconds left. -/
theorem chirp_time_left_mem :
    5 / 256 * (35 * π) ^ (-(8 / 3) : ℝ) / (30 * 4.925490947e-6 : ℝ) ^ (5 / 3 : ℝ)
      ∈ Ioo (0.16 : ℝ) 0.18 := by
  set x : ℝ := 35 * π with hx
  set y : ℝ := 30 * 4.925490947e-6 with hy
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by norm_num [hy]
  set N : ℝ := x ^ (8 / 3 : ℝ) * y ^ (5 / 3 : ℝ) with hN
  have hN0 : 0 < N := mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hy0 _)
  have e : 5 / 256 * x ^ (-(8 / 3) : ℝ) / y ^ (5 / 3 : ℝ) = 5 / 256 / N := by
    rw [hN, Real.rpow_neg hx0.le]
    field_simp
  have h3 : N ^ 3 = x ^ 8 * y ^ 5 := by
    rw [hN, mul_pow, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hy0.le,
      ← Real.rpow_natCast x 8, ← Real.rpow_natCast y 5]
    norm_num
  have hx1 : 35 * 3.1415 ≤ x := by
    rw [hx]
    linarith [Real.pi_gt_d4]
  have hx2 : x ≤ 35 * 3.1416 := by
    rw [hx]
    linarith [Real.pi_lt_d4]
  have hlo : (0.11 : ℝ) < N := by
    refine lt_of_pow_lt_pow_left₀ 3 hN0.le ?_
    rw [h3]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hx1 8) (pow_nonneg hy0.le 5))
    norm_num [hy]
  have hhi : N < (0.12 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [h3]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx0.le hx2 8) (pow_nonneg hy0.le 5)) ?_
    norm_num [hy]
  rw [e]
  constructor
  · rw [lt_div_iff₀ hN0]
    linarith
  · rw [div_lt_iff₀ hN0]
    linarith

/-- **The earth and the sun**: by this formula alone the orbit would shrink to nothing only after
more than `10²³` years (of `3.156·10⁷ s`). -/
theorem coalescenceTime_earth_sun :
    1e23 * 3.156e7
      < coalescenceTime 6.6743e-11 299792458 1.98841e30 5.9722e24 149597870700 := by
  unfold coalescenceTime
  norm_num

end PhysicsMath.Relativity.GravitationalWaves
