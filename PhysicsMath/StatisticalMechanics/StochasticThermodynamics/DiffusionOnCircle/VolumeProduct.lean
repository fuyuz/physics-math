module

public import PhysicsMath.Mathematics.ConvexGaugeLimit
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.FromCurve
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.UnconditionalBound

/-!
# Weakly driven clocks and Mahler's inequality in the plane

Let `u(θ) = e^{iθ}/g(θ)` be a strictly convex curve around the origin. It is the amplitude of a mode
of a diffusion on a circle with any small ratio `ε` of the frequency and the decay rate `λ_R`
(`FromCurve.lean`). For `ε → 0` the driving is weak, the affinity `A` tends to zero, and

  **`λ_R A/J → ∫ 1/g² · ∫ (g² - g'²)`**

with the stationary current `J`. The first integral is twice the area of the convex body `C` that is
bounded by the curve. The second one is twice the area of its polar body, the set of all `y` with
`⟨x, y⟩ ≤ 1` for all `x` in `C`: its support function is `g`. So for weak driving `λ_R A/J` is four
times the product of the two areas, and the bound `λ_R ≥ 27 J/A` of `UnconditionalBound.lean` gives

  `∫ 1/g² · ∫ (g² - g'²) ≥ 27`.

This is Mahler's inequality in the plane, `|C| |C°| ≥ 27/4`, for bodies with a boundary of class
`C²` and positive curvature; equality holds for triangles with the centre of mass at the origin,
which are not of this class (Meyer 1991). The connection with the modes of diffusions was not found
in the literature in a search in January 2027.

## Physical assumptions
Those of `Basic.lean`; drift and diffusion coefficient are constructed.

Not covered: the formulas for the two areas (the theorems are about the integrals), bodies with
corners or sides, and the case of equality.

## Main results
- `exists_diffusion_weakly_driven`: weakly driven diffusions with a given curve
- `twentySeven_le_integral_mul_integral`: **Mahler's inequality in the plane**, for smooth bodies

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- M. Meyer, *Convex bodies with minimal volume product in ℝ²*, Monatsh. Math. **112**, 297 (1991)
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {g : ℝ → ℝ}

/-- **Weakly driven diffusions with a given curve**: for a strictly convex curve
`u(θ) = e^{iθ}/g(θ)` around the origin there are diffusions on a circle with the mode `u P`, where
`P` is the stationary density, with an arbitrarily small affinity and with `λ_R A/J` as close as
desired to `∫ 1/g² · ∫ (g² - g'²)`. -/
theorem exists_diffusion_weakly_driven (hg : IsConvexGauge g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f T P : ℝ → ℝ) (J : ℝ) (lam : ℂ) (c : ℝ → ℂ), IsRatchetLandscape f T (2 * π)
      ∧ IsStationaryRatchet f T (2 * π) P J ∧ ∫ x in 0..2 * π, P x = 1
      ∧ IsDiffusionMode f T (2 * π) lam (fun x => gaugeCurve g x * P x) c ∧ lam.im ≠ 0 ∧ 0 < J
      ∧ 0 < affinity f T (2 * π) ∧ affinity f T (2 * π) < δ
      ∧ |-lam.re * affinity f T (2 * π) / J
        - (∫ x in 0..2 * π, (g x ^ 2)⁻¹) * ∫ x in 0..2 * π, (g x ^ 2 - deriv g x ^ 2)| < δ := by
  obtain ⟨r, hr, h⟩ := hg.exists_forall_add_pos
  have hex : ∀ ε, 0 < ε → ε < r → ∃ v, IsGaugeSolution g ε (2 * π) v := fun ε h1 h2 =>
    hg.exists_isGaugeSolution (h ε ⟨by linarith, h2.le⟩) h1 two_pi_pos hg.periodic
  choose! v hv using hex
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  have h1 := hg.tendsto_integral_mul_integral (hsmall.mono fun ε hε => hv ε hε.1 hε.2)
  obtain ⟨ε, hε, h2, h3⟩ := (hsmall.and (((hg.tendsto_mul_integral_gaugeWeight.mono_left
    nhdsWithin_le_nhds).eventually_lt_const hδ).and
      (h1.eventually (Metric.ball_mem_nhds _ hδ)))).exists
  have hpos := h ε ⟨by linarith [hε.1], hε.2.le⟩
  obtain ⟨f, T, P, J, c, k1, k2, k3, k4, k5, k6⟩ :=
    exists_diffusion_of_isGaugeSolution hg hpos (hv ε hε.1 hε.2)
  have hA : 0 < affinity f T (2 * π) := by
    rw [k5]
    exact mul_pos hε.1 (hg.integral_gaugeWeight_pos hpos two_pi_pos)
  have hre : (-(1 + ε * Complex.I)).re = -1 := by simp
  have him : (-(1 + ε * Complex.I)).im = -ε := by simp
  refine ⟨f, T, P, J, _, c, k1, k2, k3, k4, ?_, (k2.current_pos_iff k1 k3).2 hA, hA,
    by rwa [k5], ?_⟩
  · rw [him]
    exact neg_ne_zero.2 hε.1.ne'
  · rwa [hre, neg_neg, one_mul, k5, k6, div_inv_eq_mul, ← Real.dist_eq]

/-- **Mahler's inequality in the plane**, for a convex body with the origin inside and with a
boundary `e^{iθ}/g(θ)` of class `C²` and positive curvature: `∫ 1/g² · ∫ (g² - g'²) ≥ 27`. The
first integral is twice the area of the body and the second one twice the area of its polar body, so
the product of the two areas is at least `27/4`. It follows from the bound `27 J/A ≤ λ_R` for the
modes of weakly driven diffusions. -/
theorem twentySeven_le_integral_mul_integral (hg : IsConvexGauge g) :
    27 ≤ (∫ x in 0..2 * π, (g x ^ 2)⁻¹) * ∫ x in 0..2 * π, (g x ^ 2 - deriv g x ^ 2) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨f, T, P, J, lam, c, h1, h2, h3, h4, h5, hJ, hA, -, h6⟩ :=
    exists_diffusion_weakly_driven hg hδ
  have h7 := h4.twentySeven_mul_abs_current_le h1 h2 h3 h5
  rw [abs_of_pos hJ, abs_of_pos hA, ← le_div_iff₀ hJ] at h7
  linarith [lt_of_abs_lt h6]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
