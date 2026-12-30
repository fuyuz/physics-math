module

public import PhysicsMath.CondensedMatter.InteractingElectrons.ExchangeEnergy
public import PhysicsMath.Electromagnetism.Matter.Response

/-!
# Plasma oscillations of the electron gas

The response of free electrons to a potential of wave vector `q` and frequency `ω` is

`χ(q, ω) = 2 ∫ d³k/(2π)³ (f_k - f_{k+q}) (ε_{k+q} - ε_k) / ((ε_{k+q} - ε_k)² - (ħω)²)`,

with `ε_k = ħ²k²/2m`, for the occupation `f` of each spin state. For `ω ≠ 0` and `q → 0`,
`χ/q² → -n/(mω²)`, so the dielectric function `ε(q, ω) = 1 + (4πg/q²) χ(q, ω)` tends to
`1 - ω_p²/ω²` with `ω_p² = 4πg n/m`: it is that of a cold plasma, although the electrons are
degenerate. Behind this is **the sum rule**
`∫ (f_k - f_{k+q}) (ε_{k+q} - ε_k) = (ħ²q²/m) ∫ f`, which holds in every state.

## Physical assumptions
- **The self-consistent (random phase) approximation** of `Screening.lean`, with the response of
  free electrons at the frequency `ω`. The formula for `χ` is an input.
- For the limit of `χ` the occupation vanishes outside a ball of momentum space, as the Fermi sea
  does: then no denominator vanishes for small `q`.

## Main definitions
- `bandDifference ħ m k q = ε_{k+q} - ε_k`, `dynamicSusceptibility ħ m f q ω`,
  `dynamicDielectric g ħ m f q ω`

## Main results
- `sum_rule`
- `tendsto_susceptibility_div_sq`, `tendsto_dynamicDielectric`
- `tendsto_dynamicDielectric_fermiSea`: for the Fermi sea, `1 - ω_p²/ω²`
- `plasma_dielectric_eq_drude`: the dielectric function of the cold plasma of the library

## References
- D. Bohm, D. Pines, *A Collective Description of Electron Interactions: III. Coulomb
  Interactions in a Degenerate Electron Gas*, Phys. Rev. 92, 609 (1953)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.InteractingElectrons

open MeasureTheory Set Filter Metric
open scoped Real Topology

/-- Momentum space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

variable {ħ m g ω R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The energy `ε_{k+q} - ε_k` of the excitation of an electron from `k` to `k + q`. -/
noncomputable def bandDifference (ħ m : ℝ) (k q : E₃) : ℝ :=
  ħ ^ 2 * ‖k + q‖ ^ 2 / (2 * m) - ħ ^ 2 * ‖k‖ ^ 2 / (2 * m)

/-- The second difference of the band `ħ²k²/2m` does not depend on `k`. -/
theorem bandDifference_add_neg (ħ m : ℝ) (k q : E₃) :
    bandDifference ħ m k q + bandDifference ħ m k (-q) = ħ ^ 2 * ‖q‖ ^ 2 / m := by
  rw [bandDifference, bandDifference, norm_add_sq_real, ← sub_eq_add_neg, norm_sub_sq_real]
  ring

theorem bandDifference_sub (ħ m : ℝ) (k q : E₃) :
    bandDifference ħ m (k - q) q = -bandDifference ħ m k (-q) := by
  rw [bandDifference, bandDifference, sub_add_cancel, ← sub_eq_add_neg, neg_sub]

private theorem continuous_bandDifference (ħ m : ℝ) (q : E₃) :
    Continuous fun k : E₃ => bandDifference ħ m k q := by
  unfold bandDifference
  fun_prop

/-- **The sum rule**: `∫ (f_k - f_{k+q}) (ε_{k+q} - ε_k) d³k = (ħ²q²/m) ∫ f d³k` for every
occupation with a finite number of electrons and a finite kinetic energy. -/
theorem sum_rule (ħ m : ℝ) (hf : Integrable f) (hE : Integrable fun k => ‖k‖ ^ 2 * f k)
    (q : E₃) :
    ∫ k, (f k - f (k + q)) * bandDifference ħ m k q = ħ ^ 2 * ‖q‖ ^ 2 / m * ∫ k, f k := by
  have int : ∀ p : E₃, Integrable fun k => f k * bandDifference ħ m k p := by
    intro p
    have moment : Integrable fun k => ‖k‖ * f k := by
      refine (hf.norm.add hE.norm).mono'
        (continuous_norm.aestronglyMeasurable.mul hf.1) (ae_of_all _ fun k => ?_)
      rw [norm_mul, norm_norm, Pi.add_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖k‖)]
      have : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg (‖k‖ - 1)]
      nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg (f k))]
    have inner : Integrable fun k => inner ℝ k p * f k := by
      refine (moment.norm.mul_const ‖p‖).mono'
        ((continuous_id.inner continuous_const).aestronglyMeasurable.mul hf.1)
        (ae_of_all _ fun k => ?_)
      rw [norm_mul, norm_mul, norm_norm, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm k p) (norm_nonneg _)
    refine ((inner.const_mul (ħ ^ 2 / m)).add (hf.const_mul (ħ ^ 2 * ‖p‖ ^ 2 / (2 * m)))).congr
      (ae_of_all _ fun k => ?_)
    simp only [Pi.add_apply, bandDifference, norm_add_sq_real]
    ring
  have shifted : Integrable fun k => f (k + q) * bandDifference ħ m k q := by
    refine ((int (-q)).neg.comp_add_right q).congr (ae_of_all _ fun k => ?_)
    have e := bandDifference_sub ħ m (k + q) q
    rw [add_sub_cancel_right] at e
    simp only [Pi.neg_apply]
    rw [e, mul_neg]
  have move : ∫ k, f (k + q) * bandDifference ħ m k q
      = -∫ k, f k * bandDifference ħ m k (-q) := by
    rw [← integral_neg, ← integral_sub_right_eq_self
      (fun k => f (k + q) * bandDifference ħ m k q) q]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [sub_add_cancel, bandDifference_sub, mul_neg]
  simp only [sub_mul]
  rw [integral_sub (int q) shifted, move, sub_neg_eq_add, ← integral_add (int q) (int (-q)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← mul_add, bandDifference_add_neg, mul_comm]

/-! ### The response at a frequency -/

/-- The **susceptibility** of free electrons at the wave vector `q` and the frequency `ω`. -/
noncomputable def dynamicSusceptibility (ħ m : ℝ) (f : E₃ → ℝ) (q : E₃) (ω : ℝ) : ℝ :=
  2 * (∫ k, (f k - f (k + q)) * bandDifference ħ m k q
    / (bandDifference ħ m k q ^ 2 - (ħ * ω) ^ 2)) / (2 * π) ^ 3

/-- The dielectric function `1 + (4πg/q²) χ(q, ω)` of the self-consistent approximation. -/
noncomputable def dynamicDielectric (g ħ m : ℝ) (f : E₃ → ℝ) (q : E₃) (ω : ℝ) : ℝ :=
  1 + 4 * π * g / ‖q‖ ^ 2 * dynamicSusceptibility ħ m f q ω

/-- For small `q` the energy of an excitation from the ball of radius `R + 1` is at most `|w|/2`. -/
private theorem eventually_abs_bandDifference_le (ħ m R : ℝ) {w : ℝ} (w0 : w ≠ 0) :
    ∀ᶠ q : E₃ in 𝓝 0, ∀ k : E₃, ‖k‖ ≤ R + 1 → |bandDifference ħ m k q| ≤ |w| / 2 := by
  have c : Tendsto (fun q : E₃ => ħ ^ 2 / (2 * |m|) * ((2 * |R + 1| + ‖q‖) * ‖q‖)) (𝓝 0)
      (𝓝 0) := by
    have c' : Continuous fun q : E₃ => ħ ^ 2 / (2 * |m|) * ((2 * |R + 1| + ‖q‖) * ‖q‖) := by
      fun_prop
    simpa using c'.tendsto 0
  filter_upwards [c.eventually_le_const (show 0 < |w| / 2 by positivity)] with q hq k hk
  refine le_trans ?_ hq
  have e : bandDifference ħ m k q = ħ ^ 2 / (2 * m) * ((‖k + q‖ - ‖k‖) * (‖k + q‖ + ‖k‖)) := by
    rw [bandDifference]
    ring
  have h1 : |‖k + q‖ - ‖k‖| ≤ ‖q‖ :=
    (abs_norm_sub_norm_le _ _).trans_eq (by rw [add_sub_cancel_left])
  have h2 : ‖k + q‖ + ‖k‖ ≤ 2 * |R + 1| + ‖q‖ := by
    linarith [norm_add_le k q, le_abs_self (R + 1)]
  rw [e, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ħ),
    abs_two, abs_of_nonneg (by positivity : 0 ≤ ‖k + q‖ + ‖k‖), mul_comm (2 * |R + 1| + ‖q‖)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
    (by positivity)

private theorem sq_sub_sq_le {a w : ℝ} (ha : |a| ≤ |w| / 2) : a ^ 2 - w ^ 2 ≤ -(3 / 4 * w ^ 2) := by
  have := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs, div_pow, sq_abs] at this
  linarith

/-- The factor of the occupation `f k` in the susceptibility after the shift `k ↦ k - q`. -/
private noncomputable def shiftedKernel (ħ m w : ℝ) (q k : E₃) : ℝ :=
  (bandDifference ħ m k q * bandDifference ħ m k (-q) - w ^ 2)
    / ((bandDifference ħ m k q ^ 2 - w ^ 2) * (bandDifference ħ m k (-q) ^ 2 - w ^ 2))

/-- The susceptibility after the shift `k ↦ k - q` in its second term. -/
private theorem dynamicSusceptibility_div_sq_eq (hf : Integrable f)
    (hR : ∀ k, R < ‖k‖ → f k = 0) {w : ℝ} (hw : ħ * ω = w) (w0 : w ≠ 0) {q : E₃} (q0 : q ≠ 0)
    (h1 : ∀ k : E₃, ‖k‖ ≤ R + 1 → |bandDifference ħ m k q| ≤ |w| / 2)
    (h2 : ∀ k : E₃, ‖k‖ ≤ R + 1 → |bandDifference ħ m k (-q)| ≤ |w| / 2) :
    dynamicSusceptibility ħ m f q ω / ‖q‖ ^ 2
      = 2 * (ħ ^ 2 / m * ∫ k, f k * shiftedKernel ħ m w q k) / (2 * π) ^ 3 := by
  have w2 : 0 < w ^ 2 := by positivity
  have denom : ∀ a : ℝ, |a| ≤ |w| / 2 → a ^ 2 - w ^ 2 ≤ -(3 / 4 * w ^ 2) := fun _ =>
    sq_sub_sq_le
  set G : E₃ → E₃ → ℝ := fun p k =>
    f k * (bandDifference ħ m k p / (bandDifference ħ m k p ^ 2 - w ^ 2)) with hG
  have bound : ∀ p : E₃, (∀ k : E₃, ‖k‖ ≤ R + 1 → |bandDifference ħ m k p| ≤ |w| / 2) →
      Integrable (G p) := by
    intro p hp
    have c := (continuous_bandDifference ħ m p).measurable
    refine (hf.norm.mul_const (|w| / 2 / (3 / 4 * w ^ 2))).mono'
      (hf.1.mul (c.div ((c.pow_const 2).sub_const _)).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [norm_mul]
    by_cases hk : ‖k‖ ≤ R + 1
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have d := denom _ (hp k hk)
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by linarith : bandDifference ħ m k p ^ 2 - w ^ 2 < 0)]
      exact div_le_div₀ (by positivity) (hp k hk) (by positivity) (by linarith)
    · rw [hR k (by linarith [not_le.1 hk]), norm_zero, zero_mul, zero_mul]
  have i1 := bound q h1
  have i2 := bound (-q) h2
  have shift : ∀ k, f (k + q) * (bandDifference ħ m k q
      / (bandDifference ħ m k q ^ 2 - w ^ 2)) = -G (-q) (k + q) := by
    intro k
    have e := bandDifference_sub ħ m (k + q) q
    rw [add_sub_cancel_right] at e
    simp only [hG, e, neg_sq, neg_div, mul_neg]
  have i3 : Integrable fun k => -G (-q) (k + q) := (i2.comp_add_right q).neg
  have split : ∫ k, (f k - f (k + q)) * bandDifference ħ m k q
        / (bandDifference ħ m k q ^ 2 - w ^ 2)
      = ∫ k, (G q k + G (-q) k) := by
    have e : ∀ k, (f k - f (k + q)) * bandDifference ħ m k q
        / (bandDifference ħ m k q ^ 2 - w ^ 2) = G q k - -G (-q) (k + q) := fun k => by
      rw [← shift]
      simp only [hG]
      ring
    simp only [e]
    rw [integral_sub i1 i3, integral_neg, integral_add_right_eq_self (G (-q)) q, sub_neg_eq_add,
      integral_add i1 i2]
  have sum : ∀ k, G q k + G (-q) k = ħ ^ 2 * ‖q‖ ^ 2 / m * (f k * shiftedKernel ħ m w q k) := by
    intro k
    by_cases hk : ‖k‖ ≤ R + 1
    · have d1 := denom _ (h1 k hk)
      have d2 := denom _ (h2 k hk)
      have n1 : bandDifference ħ m k q ^ 2 - w ^ 2 ≠ 0 := by
        exact (by linarith : bandDifference ħ m k q ^ 2 - w ^ 2 < 0).ne
      have n2 : bandDifference ħ m k (-q) ^ 2 - w ^ 2 ≠ 0 := by
        exact (by linarith : bandDifference ħ m k (-q) ^ 2 - w ^ 2 < 0).ne
      rw [← bandDifference_add_neg ħ m k q]
      simp only [hG, shiftedKernel]
      rw [← mul_add, div_add_div _ _ n1 n2]
      ring
    · simp only [hG, hR k (by linarith [not_le.1 hk]), zero_mul, add_zero, mul_zero]
  have qq : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 q0)
  rw [dynamicSusceptibility, hw, split]
  simp only [sum, integral_const_mul]
  field_simp

/-- The limit of the integral as `q → 0`, by dominated convergence. -/
private theorem tendsto_integral_mul_shiftedKernel (hf : Integrable f)
    (hR : ∀ k, R < ‖k‖ → f k = 0) (ħ m : ℝ) {w : ℝ} (w0 : w ≠ 0) :
    Tendsto (fun q => ∫ k, f k * shiftedKernel ħ m w q k) (𝓝[≠] 0)
      (𝓝 (∫ k, f k * (-(w ^ 2)⁻¹))) := by
  have w2 : 0 < w ^ 2 := by positivity
  have small := eventually_abs_bandDifference_le ħ m R w0
  have smallneg : ∀ᶠ q : E₃ in 𝓝 0, ∀ k : E₃, ‖k‖ ≤ R + 1 →
      |bandDifference ħ m k (-q)| ≤ |w| / 2 :=
    ((continuous_neg (G := E₃)).tendsto' 0 0 neg_zero).eventually small
  have mF : ∀ q, AEStronglyMeasurable (fun k => f k * shiftedKernel ħ m w q k) := fun q => by
    have c1 := (continuous_bandDifference ħ m q).measurable
    have c2 := (continuous_bandDifference ħ m (-q)).measurable
    exact hf.1.mul (((c1.mul c2).sub_const _).div
      (((c1.pow_const 2).sub_const _).mul ((c2.pow_const 2).sub_const _))).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => ‖f k‖ * ((w ^ 2 / 4 + w ^ 2) / (3 / 4 * w ^ 2) ^ 2))
    (Eventually.of_forall mF) ?_ (hf.norm.mul_const _) (ae_of_all _ fun k => ?_)
  · filter_upwards [nhdsWithin_le_nhds small, nhdsWithin_le_nhds smallneg] with q h1 h2
    refine ae_of_all _ fun k => ?_
    rw [norm_mul]
    by_cases hk : ‖k‖ ≤ R + 1
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have d1 := sq_sub_sq_le (h1 k hk)
      have d2 := sq_sub_sq_le (h2 k hk)
      have num : |bandDifference ħ m k q * bandDifference ħ m k (-q) - w ^ 2|
          ≤ w ^ 2 / 4 + w ^ 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_pos w2).le)
        rw [abs_mul]
        refine (mul_le_mul (h1 k hk) (h2 k hk) (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [← sq, div_pow, sq_abs]
        ring
      simp only [shiftedKernel]
      rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by linarith : bandDifference ħ m k q ^ 2 - w ^ 2 < 0),
        abs_of_neg (by linarith : bandDifference ħ m k (-q) ^ 2 - w ^ 2 < 0), sq (3 / 4 * w ^ 2)]
      exact div_le_div₀ (by positivity) num (by positivity)
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
    · rw [hR k (by linarith [not_le.1 hk]), norm_zero, zero_mul, zero_mul]
  · refine Tendsto.const_mul _ ?_
    have c : ContinuousAt (fun q => shiftedKernel ħ m w q k) 0 := by
      have c1 : Continuous fun q : E₃ => bandDifference ħ m k q := by
        unfold bandDifference
        fun_prop
      have c2 : Continuous fun q : E₃ => bandDifference ħ m k (-q) := c1.comp continuous_neg
      unfold shiftedKernel
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      have z : bandDifference ħ m k 0 = 0 := by simp [bandDifference]
      simp [z, w0]
    have v : shiftedKernel ħ m w 0 k = -(w ^ 2)⁻¹ := by
      have z : bandDifference ħ m k 0 = 0 := by simp [bandDifference]
      simp only [shiftedKernel, neg_zero, z]
      field_simp
      ring
    exact v ▸ c.tendsto.mono_left nhdsWithin_le_nhds

/-- **The long-wavelength limit**: `χ(q, ω)/q² → -n/(mω²)` with the density `n = 2 ∫ f/(2π)³`
of both spin states. -/
theorem tendsto_susceptibility_div_sq (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    (hf : Integrable f) (hR : ∀ k, R < ‖k‖ → f k = 0) :
    Tendsto (fun q => dynamicSusceptibility ħ m f q ω / ‖q‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (-(2 * (∫ k, f k) / (2 * π) ^ 3 / (m * ω ^ 2)))) := by
  have w0 : ħ * ω ≠ 0 := mul_ne_zero hħ hω
  have small := eventually_abs_bandDifference_le ħ m R w0
  have smallneg : ∀ᶠ q : E₃ in 𝓝 0, ∀ k : E₃, ‖k‖ ≤ R + 1 →
      |bandDifference ħ m k (-q)| ≤ |ħ * ω| / 2 :=
    ((continuous_neg (G := E₃)).tendsto' 0 0 neg_zero).eventually small
  have identity : ∀ᶠ q : E₃ in 𝓝[≠] 0, dynamicSusceptibility ħ m f q ω / ‖q‖ ^ 2
      = 2 * (ħ ^ 2 / m * ∫ k, f k * shiftedKernel ħ m (ħ * ω) q k) / (2 * π) ^ 3 := by
    filter_upwards [nhdsWithin_le_nhds small, nhdsWithin_le_nhds smallneg,
      self_mem_nhdsWithin] with q h1 h2 (q0 : q ≠ 0)
    exact dynamicSusceptibility_div_sq_eq hf hR rfl w0 q0 h1 h2
  have final := (((tendsto_integral_mul_shiftedKernel hf hR ħ m w0).const_mul
    (ħ ^ 2 / m)).const_mul 2).div_const ((2 * π) ^ 3)
  have value : 2 * (ħ ^ 2 / m * ∫ k, f k * (-((ħ * ω) ^ 2)⁻¹)) / (2 * π) ^ 3
      = -(2 * (∫ k, f k) / (2 * π) ^ 3 / (m * ω ^ 2)) := by
    rw [integral_mul_const]
    have := Real.pi_ne_zero
    field_simp
  rw [value] at final
  exact final.congr' (identity.mono fun q h => h.symm)

/-- **The dielectric function at long wavelengths** is `1 - ω_p²/ω²` with `ω_p² = 4πg n/m`. -/
theorem tendsto_dynamicDielectric (g : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    (hf : Integrable f) (hR : ∀ k, R < ‖k‖ → f k = 0) :
    Tendsto (fun q => dynamicDielectric g ħ m f q ω) (𝓝[≠] 0)
      (𝓝 (1 - 4 * π * g * (2 * (∫ k, f k) / (2 * π) ^ 3) / m / ω ^ 2)) := by
  have h := ((tendsto_susceptibility_div_sq hħ hm hω hf hR).const_mul (4 * π * g)).const_add 1
  have value : 1 + 4 * π * g * -(2 * (∫ k, f k) / (2 * π) ^ 3 / (m * ω ^ 2))
      = 1 - 4 * π * g * (2 * (∫ k, f k) / (2 * π) ^ 3) / m / ω ^ 2 := by ring
  rw [value] at h
  refine h.congr fun q => ?_
  rw [dynamicDielectric]
  ring

/-- **The electron gas has the plasma frequency of a cold plasma**: for the Fermi sea of radius
`k_F`, with the density `n = k_F³/(3π²)`, `ε(q, ω) → 1 - ω_p²/ω²` with `ω_p² = 4πg n/m`. -/
theorem tendsto_dynamicDielectric_fermiSea (g : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    (kF : ℝ) :
    Tendsto (fun q => dynamicDielectric g ħ m ((ball (0 : E₃) kF).indicator fun _ => 1) q ω)
      (𝓝[≠] 0) (𝓝 (1 - 4 * π * g * (2 * spinDensity kF) / m / ω ^ 2)) := by
  have int : Integrable ((ball (0 : E₃) kF).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have h := tendsto_dynamicDielectric g hħ hm hω int (R := kF) fun k hk =>
    indicator_of_notMem (fun h => (mem_ball_zero_iff.1 h).not_gt hk) _
  have e : 2 * spinDensity kF = 2 * (∫ _ in ball (0 : E₃) kF, (1 : ℝ)) / (2 * π) ^ 3 := by
    rw [spinDensity, mul_div_assoc]
  rw [integral_indicator measurableSet_ball] at h
  rw [e]
  exact h

/-- The limit is the dielectric function of the cold plasma without friction of the library,
with the charge `e`, `g = e²/4π`. -/
theorem plasma_dielectric_eq_drude (n e : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    ((1 - 4 * π * (e ^ 2 / (4 * π)) * n / m / ω ^ 2 : ℝ) : ℂ)
      = Electromagnetism.Matter.drudePermittivity n e m 0 ω := by
  have := Real.pi_ne_zero
  have e1 : 4 * π * (e ^ 2 / (4 * π)) = e ^ 2 := by field_simp
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  rw [e1, Electromagnetism.Matter.drudePermittivity, Electromagnetism.Matter.drudeConductivity]
  push_cast
  have := Complex.I_ne_zero
  field_simp
  ring

end PhysicsMath.CondensedMatter.InteractingElectrons
