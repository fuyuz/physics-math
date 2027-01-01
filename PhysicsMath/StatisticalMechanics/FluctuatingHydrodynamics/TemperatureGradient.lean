module

public import PhysicsMath.Mathematics.DampedModes
public import PhysicsMath.Mathematics.ForcedDecay
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Patterns.Convection

/-!
# Temperature fluctuations of a fluid in a temperature gradient

A mode of the transverse velocity and of the temperature, coupled by the gradient of the
temperature and by buoyancy:
`u' = -a u + c θ + noise`, `θ' = -b θ - g u + noise`, with `a = νk²`, `b = Dk²`. The noise is that
of equilibrium: alone it would give `⟨|u|²⟩ = U` and `⟨|θ|²⟩ = Θ`. The second moments
`P = ⟨|u|²⟩`, `X = ⟨uθ*⟩`, `Q = ⟨|θ|²⟩` then obey linear equations (`IsModeMoments`).

**Without gravity** (`c = 0`), `u` the velocity along the part `∇T₀⊥` of the gradient transverse
to `k` and `g = |∇T₀⊥|`, every solution tends to
`Q = Θ + |∇T₀⊥|² U/(D(ν+D)k⁴)` and `X = -|∇T₀⊥| U/((ν+D)k²)`: the fluctuations grow as `1/k⁴` at
long wavelengths, as seen by light scattering. The term vanishes for `k` parallel to the gradient.

**With gravity**, `c = αG s` and `g = β s`, with the expansion coefficient `α`, the gravity `G`,
the vertical temperature gradient `β` and `s` the sine of the angle between `k` and the vertical.
If `ab + cg > 0` every solution tends to the stationary values; if `ab + cg ≤ 0` there is no
stationary state. In a stable layer the added term stays finite as
`k → 0`; it diverges as the layer approaches the onset of instability; between free walls this is
Rayleigh's threshold `27π⁴/4`.

## Physical assumptions
Linear fluctuating hydrodynamics in Boussinesq's approximation: the random stress and heat flux
have their equilibrium strengths at the local temperature, the gradient is constant, and the modes
of different wave vectors do not couple. Only the second moments are used; their equations, which
follow from the stochastic equations by Itô's rule, are the input. The Boltzmann constant is `1`,
and `U = T/(ρV)` for the velocity.

## Main definitions
- `IsModeMoments`: the equations of the second moments
- `stationaryVelocity`, `stationaryCross`, `stationaryTemperature`: the stationary values
- `gradientPerpSq`: `|∇T₀⊥|²`

## Main results
- `isModeMoments_stationary`, `IsModeMoments.tendsto`: **the stationary state attracts**
- `stationary_moments_nonneg`: the stationary values of a stable mode are second moments
- `not_exists_stationary_moments`: no stationary state if `ab + cg ≤ 0`
- `IsModeMoments.tendsto_of_temperatureGradient`: **the `1/k⁴` law**
- `tendsto_temperature_excess_of_stable`: gravity makes the term finite at `k = 0`
- `tendsto_stationaryTemperature_onset`: divergence at the onset
- `forall_mode_stable_iff_rayleigh`, `IsModeMoments.tendsto_of_lt_rayleigh`: all modes are stable
  iff `Ra < 27π⁴/4`

## Not covered
Boundaries (beyond the free walls of the last theorem, without their noise), sound and the
correlations in real space.

## References
- T. R. Kirkpatrick, E. G. D. Cohen, J. R. Dorfman, *Light scattering by a fluid in a
  nonequilibrium steady state. I. Small gradients*, Phys. Rev. A **26**, 972 (1982)
- D. Ronis, I. Procaccia, I. Oppenheim, *Statistical mechanics of stationary states. III.
  Fluctuations in dense fluids with applications to light scattering*,
  Phys. Rev. A **19**, 1324 (1979)
-/

@[expose] public section

open Real Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.SelfOrganization
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {a b c g U Θ : ℝ} {P X Q : ℝ → ℝ}

/-- **The equations of the second moments** of `u' = -a u + c θ + noise`,
`θ' = -b θ - g u + noise` for `t ≥ 0`, with noise of the strengths `2aU` and `2bΘ`. -/
structure IsModeMoments (a b c g U Θ : ℝ) (P X Q : ℝ → ℝ) : Prop where
  /-- The rate of change of `P = ⟨|u|²⟩`. -/
  velocity : ∀ t, 0 ≤ t →
    HasDerivWithinAt P (-(2 * a) * P t + 2 * c * X t + 2 * a * U) (Ici 0) t
  /-- The rate of change of `X = ⟨uθ*⟩`. -/
  cross : ∀ t, 0 ≤ t →
    HasDerivWithinAt X (-g * P t - (a + b) * X t + c * Q t) (Ici 0) t
  /-- The rate of change of `Q = ⟨|θ|²⟩`. -/
  temperature : ∀ t, 0 ≤ t →
    HasDerivWithinAt Q (-(2 * b) * Q t - 2 * g * X t + 2 * b * Θ) (Ici 0) t

/-- The stationary value of `⟨|u|²⟩`. -/
noncomputable def stationaryVelocity (a b c g U Θ : ℝ) : ℝ :=
  U + c * b * (c * Θ - g * U) / ((a + b) * (a * b + c * g))

/-- The stationary value of `⟨uθ*⟩`. -/
noncomputable def stationaryCross (a b c g U Θ : ℝ) : ℝ :=
  a * b * (c * Θ - g * U) / ((a + b) * (a * b + c * g))

/-- The stationary value of `⟨|θ|²⟩`: the equilibrium value and the excess. -/
noncomputable def stationaryTemperature (a b c g U Θ : ℝ) : ℝ :=
  Θ + g * a * (g * U - c * Θ) / ((a + b) * (a * b + c * g))

/-- The stationary values solve the equations of the moments. -/
theorem isModeMoments_stationary (hab : a + b ≠ 0) (h : a * b + c * g ≠ 0) :
    IsModeMoments a b c g U Θ (fun _ => stationaryVelocity a b c g U Θ)
      (fun _ => stationaryCross a b c g U Θ) fun _ => stationaryTemperature a b c g U Θ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = a * b + c * g := ⟨_, rfl⟩
  refine ⟨fun t _ => (hasDerivWithinAt_const _ _ _).congr_deriv ?_,
    fun t _ => (hasDerivWithinAt_const _ _ _).congr_deriv ?_,
    fun t _ => (hasDerivWithinAt_const _ _ _).congr_deriv ?_⟩ <;>
  · simp only [stationaryVelocity, stationaryCross, stationaryTemperature, ← hΔ]
    rw [← hΔ] at h
    field_simp
    rw [hΔ]
    ring

/-- **The stationary values of a stable mode are second moments**: they form a positive
semidefinite matrix. -/
theorem stationary_moments_nonneg (ha : 0 < a) (hb : 0 < b) (hstab : 0 < a * b + c * g)
    (hU : 0 ≤ U) (hΘ : 0 ≤ Θ) (y z : ℝ) :
    0 ≤ stationaryVelocity a b c g U Θ * y ^ 2 + 2 * stationaryCross a b c g U Θ * y * z
      + stationaryTemperature a b c g U Θ * z ^ 2 := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = a * b + c * g := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := hΔ ▸ hstab
  have hs : 0 < a + b := add_pos ha hb
  have hsos : stationaryVelocity a b c g U Θ * y ^ 2 + 2 * stationaryCross a b c g U Θ * y * z
        + stationaryTemperature a b c g U Θ * z ^ 2
      = (U * a * ((b * y - g * z) ^ 2 + Δ * y ^ 2) + Θ * b * ((c * y + a * z) ^ 2 + Δ * z ^ 2))
        / ((a + b) * Δ) := by
    have := hs.ne'
    have := hΔ0.ne'
    simp only [stationaryVelocity, stationaryCross, stationaryTemperature, ← hΔ]
    field_simp
    rw [hΔ]
    ring
  rw [hsos]
  positivity

/-- The difference of two solutions solves the equations without noise. -/
private theorem IsModeMoments.sub {P' X' Q' : ℝ → ℝ} (h : IsModeMoments a b c g U Θ P X Q)
    (h' : IsModeMoments a b c g U Θ P' X' Q') :
    IsModeMoments a b c g 0 0 (P - P') (X - X') (Q - Q') := by
  refine ⟨fun t ht => ((h.velocity t ht).sub (h'.velocity t ht)).congr_deriv ?_,
    fun t ht => ((h.cross t ht).sub (h'.cross t ht)).congr_deriv ?_,
    fun t ht => ((h.temperature t ht).sub (h'.temperature t ht)).congr_deriv ?_⟩ <;>
  · simp only [Pi.sub_apply]
    ring

/-- Without noise the moments of a stable mode die out. -/
private theorem IsModeMoments.tendsto_zero (h : IsModeMoments a b c g 0 0 P X Q) (ha : 0 < a)
    (hb : 0 < b) (hstab : 0 < a * b + c * g) :
    Tendsto P atTop (𝓝 0) ∧ Tendsto X atTop (𝓝 0) ∧ Tendsto Q atTop (𝓝 0) := by
  have hs : 0 < a + b := add_pos ha hb
  -- `v = X' + (a + b) X` obeys a damped equation of second order
  set v := fun t => -g * P t + c * Q t with hv
  set v' := fun t => 2 * a * g * P t - 4 * c * g * X t - 2 * b * c * Q t with hv'
  have h1 : ∀ t, 0 ≤ t → HasDerivWithinAt v (v' t) (Ici 0) t := fun t ht => by
    refine (((h.velocity t ht).const_mul (-g)).add
      ((h.temperature t ht).const_mul c)).congr_deriv ?_
    simp only [hv']
    ring
  have h2 : ∀ t, 0 ≤ t → HasDerivWithinAt v'
      (-(2 * (a + b)) * v' t - 4 * (a * b + c * g) * v t) (Ici 0) t := fun t ht => by
    refine ((((h.velocity t ht).const_mul (2 * a * g)).sub
      ((h.cross t ht).const_mul (4 * c * g))).sub
      ((h.temperature t ht).const_mul (2 * b * c))).congr_deriv ?_
    simp only [hv, hv']
    ring
  have hroots : ∀ z : ℂ, z ^ 2 + ((2 * (a + b) : ℝ) : ℂ) * z
      + ((4 * (a * b + c * g) : ℝ) : ℂ) = 0 → z.re < 0 := by
    refine (forall_root_re_neg_iff_of_complex (by positivity) _).2 ?_
    rw [Complex.ofReal_im, Complex.ofReal_re]
    have : 0 < (2 * (a + b)) ^ 2 * (4 * (a * b + c * g)) :=
      mul_pos (pow_pos (mul_pos two_pos hs) 2) (mul_pos four_pos hstab)
    simpa using this
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have := (tendsto_zero_of_damped hroots (u := fun t => (v t : ℂ))
      (u' := fun t => (v' t : ℂ)) (fun t ht => (h1 t ht).ofReal_comp)
      (fun t ht => (h2 t ht).ofReal_comp.congr_deriv (by push_cast; ring))).1
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this
  have hX : Tendsto X atTop (𝓝 0) := by
    have := tendsto_of_hasDerivWithinAt_forced hs (y := X) (f := v)
      (fun t ht => (h.cross t ht).congr_deriv (by simp only [hv]; ring)) hvlim
    rwa [zero_div] at this
  refine ⟨?_, hX, ?_⟩
  · have := tendsto_of_hasDerivWithinAt_forced (mul_pos two_pos ha) (y := P)
      (f := fun t => 2 * c * X t)
      (fun t ht => (h.velocity t ht).congr_deriv (by ring)) (hX.const_mul _)
    rwa [mul_zero, zero_div] at this
  · have := tendsto_of_hasDerivWithinAt_forced (mul_pos two_pos hb) (y := Q)
      (f := fun t => -(2 * g) * X t)
      (fun t ht => (h.temperature t ht).congr_deriv (by ring)) (hX.const_mul _)
    rwa [mul_zero, zero_div] at this

/-- **Every solution of a stable mode tends to the stationary values.** -/
theorem IsModeMoments.tendsto (h : IsModeMoments a b c g U Θ P X Q) (ha : 0 < a) (hb : 0 < b)
    (hstab : 0 < a * b + c * g) :
    Tendsto P atTop (𝓝 (stationaryVelocity a b c g U Θ))
      ∧ Tendsto X atTop (𝓝 (stationaryCross a b c g U Θ))
      ∧ Tendsto Q atTop (𝓝 (stationaryTemperature a b c g U Θ)) := by
  obtain ⟨h1, h2, h3⟩ := (h.sub (isModeMoments_stationary (add_pos ha hb).ne'
    hstab.ne')).tendsto_zero ha hb hstab
  exact ⟨tendsto_sub_nhds_zero_iff.1 h1, tendsto_sub_nhds_zero_iff.1 h2,
    tendsto_sub_nhds_zero_iff.1 h3⟩

/-- **No stationary state for `ab + cg ≤ 0`**: no positive semidefinite matrix of second moments
makes all three rates of change vanish. -/
theorem not_exists_stationary_moments (ha : 0 < a) (hb : 0 < b) (hU : 0 ≤ U) (hΘ : 0 < Θ)
    (h : a * b + c * g ≤ 0) :
    ¬ ∃ P X Q : ℝ, (∀ y z : ℝ, 0 ≤ P * y ^ 2 + 2 * X * y * z + Q * z ^ 2)
      ∧ IsModeMoments a b c g U Θ (fun _ => P) (fun _ => X) fun _ => Q := by
  rintro ⟨P, X, Q, hpsd, hm⟩
  have hzero : ∀ {x y : ℝ}, HasDerivWithinAt (fun _ => x) y (Ici (0 : ℝ)) 0 → y = 0 :=
    fun hd => (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd
      (hasDerivWithinAt_const _ _ _)
  have h1 := hzero (hm.velocity 0 le_rfl)
  have h2 := hzero (hm.cross 0 le_rfl)
  have h3 := hzero (hm.temperature 0 le_rfl)
  -- the growth rate `λ ≥ 0` and the left eigenvector `(g, -(a + λ))`
  have hdisc : 0 ≤ (a + b) ^ 2 - 4 * (a * b + c * g) := by nlinarith [sq_nonneg (a + b)]
  set lam := (-(a + b) + √((a + b) ^ 2 - 4 * (a * b + c * g))) / 2 with hlam
  have hsq := sq_sqrt hdisc
  have hle : a + b ≤ √((a + b) ^ 2 - 4 * (a * b + c * g)) := by
    refine (le_sqrt (add_pos ha hb).le hdisc).2 ?_
    linarith
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    linarith
  have hchar : lam ^ 2 + (a + b) * lam + (a * b + c * g) = 0 := by
    rw [hlam]
    linear_combination hsq / 4
  have key : 2 * lam * (P * g ^ 2 + 2 * X * g * (-(a + lam)) + Q * (-(a + lam)) ^ 2)
      + (2 * a * U * g ^ 2 + 2 * b * Θ * (a + lam) ^ 2) = 0 := by
    linear_combination g ^ 2 * h1 - 2 * g * (a + lam) * h2 + (a + lam) ^ 2 * h3
      + (2 * Q * (a + lam) - 2 * X * g) * hchar
  have h4 := mul_nonneg (mul_nonneg two_pos.le hlam0) (hpsd g (-(a + lam)))
  have h5 : 0 ≤ 2 * a * U * g ^ 2 := by positivity
  have h6 : 0 < 2 * b * Θ * (a + lam) ^ 2 := by
    have : 0 < a + lam := add_pos_of_pos_of_nonneg ha hlam0
    positivity
  linarith

/-! ### A temperature gradient without gravity -/

theorem stationaryCross_of_no_gravity (ha : a ≠ 0) (hb : b ≠ 0) (g U Θ : ℝ) :
    stationaryCross a b 0 g U Θ = -(g * U) / (a + b) := by
  rw [stationaryCross, zero_mul, zero_mul, add_zero, zero_sub, mul_comm (a + b),
    mul_div_mul_left _ _ (mul_ne_zero ha hb)]

theorem stationaryTemperature_of_no_gravity (ha : a ≠ 0) (g b U Θ : ℝ) :
    stationaryTemperature a b 0 g U Θ = Θ + g ^ 2 * U / (b * (a + b)) := by
  rw [stationaryTemperature, zero_mul, zero_mul, add_zero, sub_zero,
    show g * a * (g * U) = a * (g ^ 2 * U) by ring,
    show (a + b) * (a * b) = a * (b * (a + b)) by ring, mul_div_mul_left _ _ ha]

variable {d : ℕ} {G k u : Fin d → ℝ}

/-- `|∇T₀⊥|²`, the square of the part of the gradient `G` that is transverse to `k`. -/
noncomputable def gradientPerpSq (G k : Fin d → ℝ) : ℝ :=
  ∑ i, (G i - (∑ j, G j * k j) / (∑ j, k j ^ 2) * k i) ^ 2

theorem gradientPerpSq_nonneg (G k : Fin d → ℝ) : 0 ≤ gradientPerpSq G k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A transverse velocity carries heat only along the transverse part of the gradient. -/
theorem sum_mul_gradient_of_transverse (hu : ∑ i, u i * k i = 0) (G : Fin d → ℝ) :
    ∑ i, u i * G i = ∑ i, u i * (G i - (∑ j, G j * k j) / (∑ j, k j ^ 2) * k i) := by
  simp only [mul_sub, mul_left_comm (u _), Finset.sum_sub_distrib, ← Finset.mul_sum, hu,
    mul_zero, sub_zero]

/-- The gradient has no effect on a mode with `k` parallel to it. -/
theorem gradientPerpSq_smul (G : Fin d → ℝ) {r : ℝ} (hr : r ≠ 0) :
    gradientPerpSq G (r • G) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (∑ j, G j ^ 2) 0 with h | h
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (G j)).1 h i
      (Finset.mem_univ i)
    simp [pow_eq_zero_iff two_ne_zero |>.1 this]
  have h1 : ∑ j, G j * (r • G) j = r * ∑ j, G j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ j, (r • G) j ^ 2 = r ^ 2 * ∑ j, G j ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, pow_eq_zero_iff two_ne_zero]
  field_simp
  ring

/-- **Fluctuations in a temperature gradient**: for the wave number squared `k2 > 0` every
solution tends to `⟨|θ|²⟩ = Θ + |∇T₀⊥|² U/(D(ν+D)k⁴)` and
`⟨uθ*⟩ = -|∇T₀⊥| U/((ν+D)k²)`. -/
theorem IsModeMoments.tendsto_of_temperatureGradient {ν D k2 : ℝ} (hν : 0 < ν) (hD : 0 < D)
    (hk : 0 < k2)
    (h : IsModeMoments (ν * k2) (D * k2) 0 (√(gradientPerpSq G k)) U Θ P X Q) :
    Tendsto Q atTop (𝓝 (Θ + gradientPerpSq G k * U / (D * (ν + D) * k2 ^ 2)))
      ∧ Tendsto X atTop (𝓝 (-(√(gradientPerpSq G k) * U) / ((ν + D) * k2))) := by
  have ha : 0 < ν * k2 := mul_pos hν hk
  have hb : 0 < D * k2 := mul_pos hD hk
  obtain ⟨-, hX, hQ⟩ := h.tendsto ha hb (by rw [zero_mul, add_zero]; exact mul_pos ha hb)
  rw [stationaryCross_of_no_gravity ha.ne' hb.ne', ← add_mul] at hX
  rw [stationaryTemperature_of_no_gravity ha.ne', sq_sqrt (gradientPerpSq_nonneg G k),
    show D * k2 * (ν * k2 + D * k2) = D * (ν + D) * k2 ^ 2 by ring] at hQ
  exact ⟨hQ, hX⟩

/-! ### With gravity -/

/-- **Gravity makes the excess finite at long wavelengths** in a stable layer: as `k² → 0` at a
fixed direction `s ≠ 0`, `⟨|θ|²⟩ - Θ → ν (βU - αGΘ)/((ν+D) αG)`. -/
theorem tendsto_temperature_excess_of_stable {ν D α G₀ β s : ℝ} (hν : 0 < ν) (hD : 0 < D)
    (hstab : 0 < α * G₀ * β) (hs : s ≠ 0) (U Θ : ℝ) :
    Tendsto (fun q => stationaryTemperature (ν * q) (D * q) (α * G₀ * s) (β * s) U Θ - Θ)
      (𝓝[>] 0) (𝓝 (ν * (β * U - α * G₀ * Θ) / ((ν + D) * (α * G₀)))) := by
  have hαG : α * G₀ ≠ 0 := left_ne_zero_of_mul hstab.ne'
  have hβ : β ≠ 0 := right_ne_zero_of_mul hstab.ne'
  have hs2 : 0 < s ^ 2 := by positivity
  set f := fun q : ℝ => β * s ^ 2 * ν * (β * U - α * G₀ * Θ)
    / ((ν + D) * (ν * D * q ^ 2 + α * G₀ * β * s ^ 2)) with hf
  have h0 : (ν + D) * (ν * D * (0 : ℝ) ^ 2 + α * G₀ * β * s ^ 2) ≠ 0 := by
    have : 0 < ν * D * (0 : ℝ) ^ 2 + α * G₀ * β * s ^ 2 := by
      have := mul_pos hstab hs2
      positivity
    positivity
  have hc : ContinuousAt f 0 := continuousAt_const.div (by fun_prop) h0
  have hval : f 0 = ν * (β * U - α * G₀ * Θ) / ((ν + D) * (α * G₀)) := by
    have hD' : ν + D ≠ 0 := by positivity
    simp only [hf]
    rw [zero_pow two_ne_zero, mul_zero, zero_add,
      div_eq_div_iff (mul_ne_zero hD' (mul_ne_zero (mul_ne_zero hαG hβ) hs2.ne'))
        (mul_ne_zero hD' hαG)]
    ring
  rw [← hval]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have h1 : 0 < ν * D * q ^ 2 + α * G₀ * β * s ^ 2 := by
    have := mul_pos hstab hs2
    positivity
  have h2 : ν * q * (D * q) + α * G₀ * s * (β * s) = ν * D * q ^ 2 + α * G₀ * β * s ^ 2 := by
    ring
  have h3 : ν + D ≠ 0 := by positivity
  rw [stationaryTemperature, add_sub_cancel_left, h2, ← add_mul, hf]
  have := h1.ne'
  have := hq.ne'
  field_simp

/-- **The fluctuations diverge at the onset**: as the gradient `g` approaches the value
`-ab/c` at which the mode becomes unstable, `⟨|θ|²⟩ → ∞`. -/
theorem tendsto_stationaryTemperature_onset (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hU : 0 ≤ U) (hΘ : 0 < Θ) :
    Tendsto (fun g => stationaryTemperature a b c g U Θ) (𝓝[>] (-(a * b / c))) atTop := by
  set g₀ := -(a * b / c) with hg₀
  have hg0 : g₀ < 0 := neg_neg_of_pos (by positivity)
  have hnum : Tendsto (fun g => g * a * (g * U - c * Θ) / (a + b)) (𝓝[>] g₀)
      (𝓝 (g₀ * a * (g₀ * U - c * Θ) / (a + b))) :=
    ((by fun_prop : Continuous fun g => g * a * (g * U - c * Θ) / (a + b)).tendsto
      g₀).mono_left nhdsWithin_le_nhds
  have hpos : 0 < g₀ * a * (g₀ * U - c * Θ) / (a + b) := by
    have h1 : g₀ * U - c * Θ < 0 :=
      sub_neg.2 ((mul_nonpos_of_nonpos_of_nonneg hg0.le hU).trans_lt (mul_pos hc hΘ))
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hg0 ha) h1) (add_pos ha hb)
  have hden : Tendsto (fun g => a * b + c * g) (𝓝[>] g₀) (𝓝[>] 0) := by
    have h0 : a * b + c * g₀ = 0 := by
      rw [hg₀]
      field_simp
      ring
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((by fun_prop : Continuous fun g => a * b + c * g).tendsto g₀).mono_left
        (nhdsWithin_le_nhds (s := Ioi g₀))
      rwa [h0] at this
    · filter_upwards [self_mem_nhdsWithin] with g (hg : g₀ < g)
      rw [mem_Ioi, ← h0]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hg hc) _
  have h := tendsto_atTop_add_const_left _ Θ
    (hnum.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hden))
  refine h.congr fun g => ?_
  rw [stationaryTemperature, Function.comp_apply, ← div_eq_mul_inv, div_div]

/-- **All modes between free walls are stable iff `Ra < 27π⁴/4`**, Rayleigh's threshold. In units
of the layer height and of the time of heat diffusion, with the vertical wave number `π`, the
horizontal one `q` and `K = q² + π²`: `a = Pr K`, `b = K`, `c = Pr Ra s`, `g = -s`,
`s = q/√K`. -/
theorem forall_mode_stable_iff_rayleigh {Pr Ra : ℝ} (hPr : 0 < Pr) :
    (∀ q : ℝ, q ≠ 0 → 0 < Pr * (q ^ 2 + π ^ 2) * (q ^ 2 + π ^ 2)
        + Pr * Ra * (q / √(q ^ 2 + π ^ 2)) * -(q / √(q ^ 2 + π ^ 2)))
      ↔ Ra < 27 * π ^ 4 / 4 := by
  have h : ∀ q : ℝ, q ≠ 0 → (0 < Pr * (q ^ 2 + π ^ 2) * (q ^ 2 + π ^ 2)
        + Pr * Ra * (q / √(q ^ 2 + π ^ 2)) * -(q / √(q ^ 2 + π ^ 2))
      ↔ Ra < (q ^ 2 + π ^ 2) ^ 3 / q ^ 2) := by
    intro q hq
    have hK : 0 < q ^ 2 + π ^ 2 := by positivity
    have hq2 : 0 < q ^ 2 := by positivity
    have heq : Pr * (q ^ 2 + π ^ 2) * (q ^ 2 + π ^ 2)
          + Pr * Ra * (q / √(q ^ 2 + π ^ 2)) * -(q / √(q ^ 2 + π ^ 2))
        = Pr * q ^ 2 / (q ^ 2 + π ^ 2) * ((q ^ 2 + π ^ 2) ^ 3 / q ^ 2 - Ra) := by
      rw [mul_neg, mul_assoc (Pr * Ra), div_mul_div_comm, mul_self_sqrt hK.le]
      have := hK.ne'
      field_simp
      ring
    rw [heq, mul_pos_iff_of_pos_left (div_pos (mul_pos hPr hq2) hK), sub_pos]
  constructor
  · intro hs
    have hq : π / √2 ≠ 0 := by positivity
    have hq2 : (π / √2) ^ 2 = π ^ 2 / 2 := by rw [div_pow, sq_sqrt two_pos.le]
    have := (h _ hq).1 (hs _ hq)
    rwa [(critical_rayleigh hq).2.2 hq2] at this
  · exact fun hRa q hq => (h q hq).2 (hRa.trans_le (critical_rayleigh hq).1)

/-- **Below Rayleigh's threshold every mode between free walls reaches a stationary state**, from
any initial second moments. -/
theorem IsModeMoments.tendsto_of_lt_rayleigh {Pr Ra q : ℝ} (hPr : 0 < Pr) (hq : q ≠ 0)
    (hRa : Ra < 27 * π ^ 4 / 4)
    (h : IsModeMoments (Pr * (q ^ 2 + π ^ 2)) (q ^ 2 + π ^ 2)
      (Pr * Ra * (q / √(q ^ 2 + π ^ 2))) (-(q / √(q ^ 2 + π ^ 2))) U Θ P X Q) :
    Tendsto Q atTop (𝓝 (stationaryTemperature (Pr * (q ^ 2 + π ^ 2)) (q ^ 2 + π ^ 2)
      (Pr * Ra * (q / √(q ^ 2 + π ^ 2))) (-(q / √(q ^ 2 + π ^ 2))) U Θ)) :=
  (h.tendsto (mul_pos hPr (by positivity)) (by positivity)
    ((forall_mode_stable_iff_rayleigh hPr).2 hRa q hq)).2.2

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
