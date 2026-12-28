module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ArccosExpansion
public import PhysicsMath.QuantumMechanics.OneDimension.Tunnelling

/-!
# Alpha decay: Gamow's theory and the law of Geiger and Nuttall

An alpha particle of energy `E` inside a nucleus of radius `R` is held back by the Coulomb
repulsion of the remaining nucleus, `V(r) = K/r` for `r > R` with `K = 2Ze²/(4πε₀)`. For an
s-wave, `u = rψ` obeys the Schrödinger equation on a line. The barrier of height `K/R > E` ends
at `r = K/E`, and the logarithm of the probability to pass it is, for `ħ → 0`,

`ħ log T → -2 ∫_R^{K/E} √(2m(K/r - E)) dr = -2K √(2m/E) (arccos √x - √(x(1-x)))`, `x = RE/K`.

For small `x` this is `-π K √(2m/E) + 4√(2mKR)`: the logarithm of the decay rate is linear in
`Z/√E` (Geiger and Nuttall). The factor `√E` in the denominator explains why lifetimes differ by
many orders of magnitude for energies that differ by a factor of two.

## Physical assumptions
- A model: the alpha particle moves in a given potential, which is `K/r` between `R` and the
  turning point `K/E`. In the one-dimensional scattering problem treated here the potential is
  zero elsewhere, both inside the nucleus and beyond the turning point.
- Gamow's picture of the decay rate: the number of times per second that the particle meets the
  barrier, times the transmission probability. **This is a model and is not derived.**

## Main definitions
- `coulombBarrier m K R E`: the barrier as a `Scatterer`
- `gamowExponent m K R E`: `2 ∫_R^{K/E} √(2m(K/r - E)) dr`

## Main results
- `hasDerivAt_sWave`: `ψ = u/r` solves the radial equation
- `gamowExponent_eq`: the closed form
- `tendsto_mul_log_transmission_coulomb`: **the transmission through the Coulomb barrier**
- `gamowExponent_eq_geigerNuttall`: **the law of Geiger and Nuttall** with a bound of the error
- `tendsto_mul_log_rate`: the logarithm of Gamow's decay rate

## Not covered
Resonances and the exponential law of the decay derived from the wave equation; the nuclear
potential inside `R`; angular momentum of the alpha particle; the formation of the alpha particle
in the nucleus; deformed nuclei.

## References
- G. Gamow, *Zur Quantentheorie des Atomkernes*, Z. Phys. **51**, 204 (1928)
- R. W. Gurney, E. U. Condon, *Wave mechanics and radioactive disintegration*, Nature **122**, 439
  (1928)
- H. Geiger, J. M. Nuttall, *The ranges of the α particles from various radioactive substances and
  a relation between range and period of transformation*, Phil. Mag. **22**, 613 (1911)
-/

@[expose] public section

open Set MeasureTheory Filter Topology Real

namespace PhysicsMath.NuclearPhysics

open PhysicsMath.QuantumMechanics.OneDimension PhysicsMath.Mathematics

/-- **s-waves**: if `u'' = c u` at `r ≠ 0`, then `ψ = u/r` satisfies `ψ'' + (2/r) ψ' = c ψ`
there, which is `Δψ = c ψ` for a function of the radius. With `c = (2m/ħ²)(V - E)` this is the
radial Schrödinger equation. -/
theorem hasDerivAt_sWave {u du : ℝ → ℝ} {c r : ℝ} (hr : r ≠ 0)
    (hu : ∀ᶠ s in 𝓝 r, HasDerivAt u (du s) s) (hdu : HasDerivAt du (c * u r) r) :
    ∃ dψ : ℝ → ℝ, (∀ᶠ s in 𝓝 r, HasDerivAt (fun s => u s / s) (dψ s) s) ∧
      HasDerivAt dψ (c * (u r / r) - 2 / r * dψ r) r := by
  refine ⟨fun s => (du s * s - u s * 1) / s ^ 2, ?_, ?_⟩
  · filter_upwards [hu, isOpen_ne.mem_nhds hr] with s hs h0
    exact hs.div (hasDerivAt_id s) h0
  · have h1 := (hdu.mul (hasDerivAt_id r)).sub (hu.self_of_nhds.mul_const 1)
    refine (h1.div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id]
    field_simp
    ring

/-- The **Coulomb barrier** `K/r` between the radius `R` of the nucleus and the turning point
`K/E`, for a particle of mass `m`. -/
noncomputable def coulombBarrier (m K R E : ℝ) (hm : 0 < m) (hR : 0 < R) (h : R ≤ K / E) :
    Scatterer where
  mass := m
  mass_pos := hm
  left := R
  right := K / E
  left_le_right := h
  inner := fun r => K / max r R
  continuous_inner := continuous_const.div₀ (continuous_id.max continuous_const)
    fun _ => (lt_max_of_lt_right hR).ne'

/-- **Gamow's exponent** `2 ∫_R^{K/E} √(2m(K/r - E)) dr`; `ħ log T` tends to its negative. -/
noncomputable def gamowExponent (m K R E : ℝ) : ℝ :=
  2 * ∫ r in R..K / E, √(2 * m * (K / r - E))

variable {m K R E : ℝ}

/-- The turning point `K/E` lies outside the nucleus if `RE ≤ K`. -/
theorem le_div_of_radius (hE : 0 < E) (hx : R * E ≤ K) : R ≤ K / E := (le_div_iff₀ hE).2 hx

/-- The **closed form** of Gamow's exponent, with `x = RE/K`. -/
theorem gamowExponent_eq (hm : 0 < m) (hK : 0 < K) (hR : 0 < R) (hE : 0 < E) (hx : R * E ≤ K) :
    gamowExponent m K R E = 2 * K * √(2 * m / E)
      * (arccos √(R * E / K) - √(R * E / K * (1 - R * E / K))) := by
  set r₁ := K / E with hr₁
  have hr₁0 : 0 < r₁ := div_pos hK hE
  have hRr : R ≤ r₁ := le_div_of_radius hE hx
  set G : ℝ → ℝ := fun r => r₁ * (arccos √(r / r₁) - √(r / r₁) * √(1 - √(r / r₁) ^ 2)) with hG
  have hGc : Continuous G := by
    have c : Continuous fun r => √(r / r₁) := (continuous_id.div_const r₁).sqrt
    exact continuous_const.mul ((continuous_arccos.comp c).sub
      (c.mul (continuous_const.sub (c.pow 2)).sqrt))
  have dG : ∀ r ∈ Ioo R r₁, HasDerivAt G (-√(r₁ / r - 1)) r := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr.1
    set y := √(r / r₁) with hy
    have hy0 : 0 < y := sqrt_pos.2 (div_pos hr0 hr₁0)
    have hy2 : y ^ 2 = r / r₁ := sq_sqrt (div_pos hr0 hr₁0).le
    have hy1 : y < 1 := by
      have : r / r₁ < 1 := (div_lt_one hr₁0).2 hr.2
      nlinarith
    have hpos : 0 < 1 - y ^ 2 := by nlinarith
    have hs : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := sq_sqrt hpos.le
    have hs0 : √(1 - y ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
    have dy : HasDerivAt (fun r => √(r / r₁)) (1 / r₁ / (2 * y)) r :=
      ((hasDerivAt_id r).div_const r₁).sqrt (div_pos hr0 hr₁0).ne'
    have dv := (dy.fun_pow 2).const_sub 1
    have h := (((hasDerivAt_arccos (by linarith : y ≠ -1) hy1.ne).comp r dy).sub
      (dy.mul (dv.sqrt hpos.ne'))).const_mul r₁
    refine h.congr_deriv ?_
    have key : √(r₁ / r - 1) = √(1 - y ^ 2) / y := by
      have : r₁ / r - 1 = (1 - y ^ 2) / y ^ 2 := by
        rw [hy2]
        field_simp
      rw [this, sqrt_div' _ (sq_nonneg _), sqrt_sq hy0.le]
    rw [key, ← hy]
    have := hr₁0.ne'
    have := hy0.ne'
    push_cast
    field_simp
    linear_combination hs
  have hfc : ContinuousOn (fun r => √(r₁ / r - 1)) (Icc R r₁) :=
    ((continuousOn_const.div continuousOn_id
      fun r (hr : r ∈ Icc R r₁) => (hR.trans_le hr.1).ne').sub continuousOn_const).sqrt
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRr hGc.continuousOn dG
    (hfc.neg.intervalIntegrable_of_Icc hRr)
  rw [intervalIntegral.integral_neg] at ftc
  have hG1 : G r₁ = 0 := by
    simp [hG, div_self hr₁0.ne']
  have hx0 : 0 ≤ R * E / K := by positivity
  have hRx : R / r₁ = R * E / K := by
    rw [hr₁]
    field_simp
  have hGR : G R = r₁ * (arccos √(R * E / K) - √(R * E / K * (1 - R * E / K))) := by
    simp only [hG]
    rw [hRx, sq_sqrt hx0, ← sqrt_mul hx0]
  have integrand : ∫ r in R..r₁, √(2 * m * (K / r - E))
      = √(2 * m * E) * ∫ r in R..r₁, √(r₁ / r - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hRr] at hr
    have hr0 : r ≠ 0 := (hR.trans_le hr.1).ne'
    have : 2 * m * (K / r - E) = 2 * m * E * (r₁ / r - 1) := by
      rw [hr₁]
      field_simp
    simp only [this]
    exact sqrt_mul (by positivity) _
  have pref : √(2 * m * E) * r₁ = K * √(2 * m / E) := by
    have : 2 * m * E = 2 * m / E * E ^ 2 := by field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq hE.le, hr₁]
    field_simp
  rw [gamowExponent, ← hr₁, integrand,
    show ∫ r in R..r₁, √(r₁ / r - 1) = G R by linarith, hGR]
  linear_combination 2 * (arccos √(R * E / K) - √(R * E / K * (1 - R * E / K))) * pref

/-- **The law of Geiger and Nuttall**: Gamow's exponent is `πK√(2m/E) - 4√(2mKR)` up to a term
`ρ` with `0 ≤ ρ ≤ (4/3) K √(2m/E) x^{3/2}`, `x = RE/K`. -/
theorem gamowExponent_eq_geigerNuttall (hm : 0 < m) (hK : 0 < K) (hR : 0 < R) (hE : 0 < E)
    (hx : R * E ≤ K) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 4 / 3 * K * √(2 * m / E) * √(R * E / K) ^ 3 ∧
      gamowExponent m K R E = π * K * √(2 * m / E) - 4 * √(2 * m * K * R) + ρ := by
  have hx0 : 0 ≤ R * E / K := by positivity
  set y := √(R * E / K) with hy
  have hy2 : y ^ 2 = R * E / K := sq_sqrt hx0
  have hy1 : y ≤ 1 := by
    have : R * E / K ≤ 1 := (div_le_one hK).2 hx
    nlinarith [sqrt_nonneg (R * E / K)]
  obtain ⟨low, up⟩ := arccos_sub_mul_sqrt_bounds (sqrt_nonneg (R * E / K)) hy1
  rw [← hy] at low up
  have root : √(R * E / K * (1 - R * E / K)) = y * √(1 - y ^ 2) := by
    rw [sqrt_mul hx0, ← hy, hy2]
  have pref : K * √(2 * m / E) * y = √(2 * m * K * R) := by
    have : 2 * m * K * R = K ^ 2 * (2 * m / E * (R * E / K)) := by field_simp
    rw [this, sqrt_mul (sq_nonneg K), sqrt_sq hK.le, sqrt_mul (by positivity), ← hy]
    ring
  have hA : 0 ≤ K * √(2 * m / E) := mul_nonneg hK.le (sqrt_nonneg _)
  refine ⟨2 * (K * √(2 * m / E)) * (arccos y - y * √(1 - y ^ 2) - (π / 2 - 2 * y)),
    mul_nonneg (mul_nonneg zero_le_two hA) (sub_nonneg.2 low), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (b := arccos y - y * √(1 - y ^ 2) - (π / 2 - 2 * y))
      (c := 2 / 3 * y ^ 3) (by linarith) (mul_nonneg zero_le_two hA)).trans_eq (by ring)
  · rw [gamowExponent_eq hm hK hR hE hx, ← hy, root]
    linear_combination (-4 : ℝ) * pref

/-- **Tunnelling through the Coulomb barrier**: `ħ log T` tends to minus Gamow's exponent. -/
theorem tendsto_mul_log_transmission_coulomb (hm : 0 < m) (hR : 0 < R) (hE : 0 < E)
    (hx : R * E ≤ K) :
    Tendsto (fun ħ => ħ * log
        ((coulombBarrier m K R E hm hR (le_div_of_radius hE hx)).transmission ħ E))
      (𝓝[>] 0) (𝓝 (-gamowExponent m K R E)) := by
  set S := coulombBarrier m K R E hm hR (le_div_of_radius hE hx) with hS
  have inner : ∀ r ∈ Icc R (K / E), S.inner r = K / r := fun r hr => by
    simp only [hS, coulombBarrier, max_eq_left hr.1]
  have above : ∀ r ∈ Icc S.left S.right, E ≤ S.inner r := by
    intro r hr
    have hr' : r ∈ Icc R (K / E) := hr
    rw [inner r hr', le_div_iff₀ (hR.trans_le hr'.1), mul_comm]
    exact (le_div_iff₀ hE).1 hr'.2
  have e : -gamowExponent m K R E = -2 * ∫ r in S.left..S.right, S.momentum E r := by
    have l : S.left = R := by simp only [hS, coulombBarrier]
    have u : S.right = K / E := by simp only [hS, coulombBarrier]
    have mass : S.mass = m := by simp only [hS, coulombBarrier]
    have c : ∫ r in R..K / E, S.momentum E r = ∫ r in R..K / E, √(2 * m * (K / r - E)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (le_div_of_radius hE hx)] at hr
      simp only [Scatterer.momentum, inner r hr, mass]
    rw [l, u, c, gamowExponent, neg_mul]
  rw [e]
  exact S.tendsto_mul_log_transmission hE above

/-- **Gamow's model of the decay rate**: the particle meets the barrier `f` times per second, and
passes each time with the probability `T`. This is a model, not derived from the Schrödinger
equation. -/
noncomputable def gamowRate (f T : ℝ) : ℝ := f * T

/-- The logarithm of Gamow's decay rate is, for `ħ → 0`, minus Gamow's exponent divided by `ħ`;
the frequency `f` does not contribute in this order. -/
theorem tendsto_mul_log_rate (hm : 0 < m) (hR : 0 < R) (hE : 0 < E) (hx : R * E ≤ K) {f : ℝ}
    (hf : f ≠ 0) :
    Tendsto (fun ħ => ħ * log (gamowRate f
        ((coulombBarrier m K R E hm hR (le_div_of_radius hE hx)).transmission ħ E)))
      (𝓝[>] 0) (𝓝 (-gamowExponent m K R E)) := by
  have h0 : Tendsto (fun ħ : ℝ => ħ * log f) (𝓝[>] 0) (𝓝 0) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (log f)
  have h := h0.add (tendsto_mul_log_transmission_coulomb hm hR hE hx)
  rw [zero_add] at h
  refine h.congr fun ħ => ?_
  rw [gamowRate, log_mul hf (Scatterer.transmission_pos _ _ _).ne', mul_add]

end PhysicsMath.NuclearPhysics
