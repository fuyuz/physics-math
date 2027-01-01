module

public import PhysicsMath.ClassicalMechanics.Kepler.CentralForce
public import PhysicsMath.ClassicalMechanics.Lagrangian.Examples.Kepler

/-!
# Kepler's first law

A particle of mass `m` in the potential `-k/‖x‖`, during an open interval of times. Besides the
energy and the angular momentum, the **eccentricity vector**
`e = (m/k) (‖v‖² x - ⟪x, v⟫ v) - x/‖x‖` is conserved. It is the Laplace–Runge–Lenz vector
`p × L - m k x/‖x‖` divided by `m k`; in three dimensions `e = (m/k) v × (x × v) - x/‖x‖`. For
`k > 0` it points from the centre to the point of the orbit that is nearest to the centre, the
periapsis, and its length is the eccentricity.

The orbit satisfies `‖x‖ + ⟪e, x⟫ = ℓ²/(m k)`, where `ℓ = m √(‖x‖²‖v‖² - ⟪x, v⟫²)` is the angular
momentum, and `‖e‖² = 1 + 2 E ℓ²/(m k²)`. For negative energy, which needs `k > 0`, it lies on an
ellipse with the centre of force in a focus: the sum of the distances from the two foci `0` and
`-2 a e` is `2 a`, with the semi-major axis `a = k/(2|E|)`. Together with `exists_mem_span`, the motion is in a plane through
both foci. If `ℓ = 0` the ellipse is degenerate, a segment (`‖e‖ = 1`).

## Physical assumptions
- The principle of stationary action on an open set of times, `IsStationaryOn` (from
  `Lagrangian/Postulates.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖`, with a fixed
centre. The constant `k` is positive for attraction and negative for repulsion.

## Main results
- `eccentricityVector_eq`: conservation of the Laplace–Runge–Lenz vector
- `orbit_eq`: the equation of the orbit, `‖x‖ + ⟪e, x⟫ = ℓ²/(m k)`
- `norm_eccentricityVector_sq`: `‖e‖² = 1 + 2 E ℓ²/(m k²)`
- `norm_le_of_energy_neg`: orbits of negative energy are bounded
- `norm_add_norm_eq`: the focal property of the ellipse

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Set
open scoped InnerProductSpace

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Kepler

open Newtonian Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m k : ℝ} {hm : 0 < m} {x : ℝ → E} {s : Set ℝ}

/-- The Lagrangian `m‖v‖²/2 + k/‖x‖` of a particle in the potential `-k/‖x‖`. -/
noncomputable abbrev keplerLagrangian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m k : ℝ) (hm : 0 < m) : Lagrangian E :=
  natural (kepler E m k hm) contDiffOn_potential_kepler

/-- The mechanical energy `m‖v‖²/2 - k/‖x‖`. -/
noncomputable def energy (m k : ℝ) (x v : E) : ℝ := m / 2 * ‖v‖ ^ 2 - k / ‖x‖

/-- The magnitude `ℓ = m √(‖x‖²‖v‖² - ⟪x, v⟫²)` of the angular momentum. -/
noncomputable def angularMomentumNorm (m : ℝ) (x v : E) : ℝ := m * √(arealSq x v)

/-- The **eccentricity vector** `(m/k) (‖v‖² x - ⟪x, v⟫ v) - x/‖x‖`: the Laplace–Runge–Lenz vector
divided by `m k`. -/
noncomputable def eccentricityVector (m k : ℝ) (x v : E) : E :=
  (m / k) • (‖v‖ ^ 2 • x - ⟪x, v⟫_ℝ • v) - ‖x‖⁻¹ • x

/-- `ℓ² = m² (‖x‖²‖v‖² - ⟪x, v⟫²)`. -/
theorem angularMomentumNorm_sq (m : ℝ) (x v : E) :
    angularMomentumNorm m x v ^ 2 = m ^ 2 * arealSq x v := by
  rw [angularMomentumNorm, mul_pow, Real.sq_sqrt (arealSq_nonneg x v)]

/-- **The equation of the orbit**, `‖x‖ + ⟪e, x⟫ = ℓ²/(m k)`. It is an identity between the
position and the velocity; along a motion `e` and `ℓ` are constants. -/
theorem orbit_eq (hk : k ≠ 0) {x v : E} (hx : x ≠ 0) :
    ‖x‖ + ⟪eccentricityVector m k x v, x⟫_ℝ = angularMomentumNorm m x v ^ 2 / (m * k) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [angularMomentumNorm_sq]
  simp only [eccentricityVector, arealSq, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm x v]
  field_simp
  ring

/-- **The eccentricity** is determined by energy and angular momentum:
`‖e‖² = 1 + 2 E ℓ²/(m k²)`. -/
theorem norm_eccentricityVector_sq (hk : k ≠ 0) {x v : E} (hx : x ≠ 0) :
    ‖eccentricityVector m k x v‖ ^ 2
      = 1 + 2 * energy m k x v * angularMomentumNorm m x v ^ 2 / (m * k ^ 2) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [angularMomentumNorm_sq, ← real_inner_self_eq_norm_sq]
  simp only [eccentricityVector, energy, arealSq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x v]
  simp only [real_inner_self_eq_norm_sq]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- A state of negative energy is away from the centre, where the potential has the Lean value `0`. -/
theorem ne_zero_of_energy_neg (hm : 0 < m) {x v : E} (hE : energy m k x v < 0) : x ≠ 0 := by
  rintro rfl
  have : 0 ≤ m / 2 * ‖v‖ ^ 2 := by positivity
  rw [energy, norm_zero, div_zero, sub_zero] at hE
  exact hE.not_ge this

omit [InnerProductSpace ℝ E] in
/-- Negative energy is possible only if the force is attractive. -/
theorem pos_of_energy_neg (hm : 0 < m) {x v : E} (hE : energy m k x v < 0) : 0 < k := by
  by_contra! hk
  have : 0 ≤ m / 2 * ‖v‖ ^ 2 := by positivity
  have := div_nonpos_of_nonpos_of_nonneg hk (norm_nonneg x)
  rw [energy] at hE
  linarith

omit [InnerProductSpace ℝ E] in
/-- Orbits of negative energy are **bounded**: `‖x‖ ≤ k/(-E)`. -/
theorem norm_le_of_energy_neg (hm : 0 < m) {x v : E} (hE : energy m k x v < 0) :
    ‖x‖ ≤ k / -energy m k x v := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_energy_neg hm hE)
  have h : -energy m k x v ≤ k / ‖x‖ := by
    have : 0 ≤ m / 2 * ‖v‖ ^ 2 := by positivity
    unfold energy
    linarith
  rw [le_div_iff₀ hn] at h
  rw [le_div_iff₀ (neg_pos.2 hE)]
  linarith

/-- With negative energy and nonzero angular momentum the eccentricity is smaller than `1`. -/
theorem norm_eccentricityVector_lt_one (hm : 0 < m) {x v : E}
    (hE : energy m k x v < 0) (hℓ : angularMomentumNorm m x v ≠ 0) :
    ‖eccentricityVector m k x v‖ < 1 := by
  have hk := (pos_of_energy_neg hm hE).ne'
  have h := norm_eccentricityVector_sq (m := m) (v := v) hk (ne_zero_of_energy_neg hm hE)
  have hk2 : 0 < m * k ^ 2 := by positivity
  have hℓ2 : 0 < angularMomentumNorm m x v ^ 2 := by positivity
  have hneg : 2 * energy m k x v * angularMomentumNorm m x v ^ 2 / (m * k ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hℓ2) hk2
  have h1 : ‖eccentricityVector m k x v‖ ^ 2 < 1 ^ 2 := by rw [h]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1

/-- **The focal property of the ellipse**: for negative energy, the distances of the particle from
the centre of force and from the point `-2 a e` add up to `2 a`, where `a = k/(-2 E)`. -/
theorem norm_add_norm_eq (hm : 0 < m) {x v : E} (hE : energy m k x v < 0) :
    ‖x‖ + ‖x + (2 * (k / (-2 * energy m k x v))) • eccentricityVector m k x v‖
      = 2 * (k / (-2 * energy m k x v)) := by
  have hk := pos_of_energy_neg hm hE
  have hx := ne_zero_of_energy_neg hm hE
  set a := k / (-2 * energy m k x v) with ha
  set e := eccentricityVector m k x v with he
  have hE2 : 0 < -2 * energy m k x v := by linarith
  have ha0 : 0 < a := div_pos hk hE2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have horb := orbit_eq (m := m) (v := v) hk.ne' hx
  have hecc := norm_eccentricityVector_sq (m := m) (v := v) hk.ne' hx
  rw [← he] at horb hecc
  set p := angularMomentumNorm m x v ^ 2 / (m * k) with hp
  -- `p = a (1 - e²)`
  have hpa : p + a * ‖e‖ ^ 2 = a := by
    rw [hecc, hp, ha]
    have hm' := hm.ne'
    have hk' := hk.ne'
    have hE0 := hE.ne
    field_simp
    ring
  -- the particle is at most `2 a` from the centre
  have hle : ‖x‖ ≤ 2 * a := by
    have h := norm_le_of_energy_neg hm hE
    have : k / -energy m k x v = 2 * a := by
      have hE0 := hE.ne
      rw [ha]
      field_simp
    rwa [this] at h
  have hsq : ‖x + (2 * a) • e‖ ^ 2 = (2 * a - ‖x‖) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    linear_combination (4 * a) * horb + (4 * a) * hpa
  have h := (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 hsq
  rw [h]
  ring

/-! ### Along a motion -/

section Motion

variable [CompleteSpace E]

/-- The inverse-square force is central. -/
theorem isCentral_kepler : IsCentral (kepler E m k hm) := fun _ hx =>
  ⟨_, force_kepler hx⟩

/-- Along a stationary path: the particle is away from the centre, and
`m a = -k x/‖x‖³`. -/
theorem newton_kepler (hx : IsStationaryOn (keplerLagrangian E m k hm) s x) {t : ℝ} (ht : t ∈ s) :
    x t ≠ 0 ∧ HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (deriv (deriv x) t) t
      ∧ deriv (deriv x) t = -(k / (m * ‖x t‖ ^ 3)) • x t := by
  obtain ⟨hmem, hd, hdd, h⟩ := newton_of_isStationaryOn hx ht
  have hmem' : x t ≠ 0 := hmem
  refine ⟨hmem', hd, hdd, ?_⟩
  rw [force_kepler hmem'] at h
  change m • deriv (deriv x) t = _ at h
  rw [← inv_smul_smul₀ hm.ne' (deriv (deriv x) t), h, smul_smul]
  congr 1
  ring

/-- **Conservation of energy** on an open interval of times. -/
theorem energy_eq (hx : IsStationaryOn (keplerLagrangian E m k hm) s x) (hs : IsPreconnected s)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    energy m k (x t₁) (deriv x t₁) = energy m k (x t₂) (deriv x t₂) := by
  refine eq_of_hasDerivAt_zero (f := fun t => energy m k (x t) (deriv x t)) hx.isOpen hs
    (fun t ht => ?_) h₁ h₂
  obtain ⟨h0, hd, hdd, ha⟩ := newton_kepler hx ht
  have hn : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnorm : HasDerivAt (fun r => ‖x r‖) (⟪x t, deriv x t⟫_ℝ / ‖x t‖) t := by
    have h := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    exact h.congr_deriv (by field_simp)
  refine ((hdd.norm_sq.const_mul (m / 2)).fun_sub
    ((hasDerivAt_const t k).fun_div hnorm hn)).congr_deriv ?_
  rw [ha, real_inner_smul_right, real_inner_comm (x t)]
  have hm' := hm.ne'
  field_simp
  ring

/-- **Conservation of angular momentum** on an open interval of times. -/
theorem angularMomentumNorm_eq (hx : IsStationaryOn (keplerLagrangian E m k hm) s x)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    angularMomentumNorm m (x t₁) (deriv x t₁) = angularMomentumNorm m (x t₂) (deriv x t₂) := by
  rw [angularMomentumNorm, angularMomentumNorm, arealSq_eq isCentral_kepler hx hs h₁ h₂]

/-- **Conservation of the Laplace–Runge–Lenz vector**: the eccentricity vector is the same at any
two times of an open interval. -/
theorem eccentricityVector_eq (hk : k ≠ 0)
    (hx : IsStationaryOn (keplerLagrangian E m k hm) s x) (hs : IsPreconnected s) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    eccentricityVector m k (x t₁) (deriv x t₁) = eccentricityVector m k (x t₂) (deriv x t₂) := by
  refine eq_of_hasDerivAt_zero (f := fun t => eccentricityVector m k (x t) (deriv x t)) hx.isOpen
    hs (fun t ht => ?_) h₁ h₂
  obtain ⟨h0, hd, hdd, ha⟩ := newton_kepler hx ht
  have hn : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnorm : HasDerivAt (fun r => ‖x r‖) (⟪x t, deriv x t⟫_ℝ / ‖x t‖) t := by
    have h := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    exact h.congr_deriv (by field_simp)
  refine (((hdd.norm_sq.fun_smul hd).fun_sub ((hd.inner ℝ hdd).fun_smul hdd)).const_smul (m / k)
    |>.fun_sub ((hnorm.fun_inv hn).fun_smul hd)).congr_deriv ?_
  simp only [ha, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (x t) (deriv x t)]
  have hm' := hm.ne'
  match_scalars <;> field_simp <;> ring

/-- **Kepler's first law**: along a motion with negative energy, the particle stays on the ellipse
with the foci `0` and `-2 a e`, where `a = k/(-2 E)` and `E` and `e` are the energy and the
eccentricity vector at any time `t₀`. -/
theorem ellipse (hx : IsStationaryOn (keplerLagrangian E m k hm) s x)
    (hs : IsPreconnected s) {t₀ t : ℝ} (h₀ : t₀ ∈ s) (ht : t ∈ s)
    (hE : energy m k (x t₀) (deriv x t₀) < 0) :
    ‖x t‖ + ‖x t + (2 * (k / (-2 * energy m k (x t₀) (deriv x t₀))))
        • eccentricityVector m k (x t₀) (deriv x t₀)‖
      = 2 * (k / (-2 * energy m k (x t₀) (deriv x t₀))) := by
  have hk := pos_of_energy_neg hm hE
  rw [energy_eq hx hs h₀ ht] at hE ⊢
  rw [eccentricityVector_eq hk.ne' hx hs h₀ ht]
  exact norm_add_norm_eq hm hE

end Motion

end PhysicsMath.ClassicalMechanics.Kepler
