module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.StatisticalMechanics.Fluids.VirialExpansion

/-!
# The virial equation of a repulsive gas to second order, uniformly in the volume

The mean density and the pressure of the gas of `VirialExpansion.lean`, and hence the pressure as
a function of the density, with errors of third order **with the same constant in every volume**.
Everything is exact.

## Physical assumptions
- A repulsive pair interaction with integrable `f = e - 1` (inputs that describe the system).
- The pressure of a region is defined by `p V/T = log Ξ` (see `GrandCanonical.lean`).

## Main results
- `meanDensity_expansion`, `pressure_expansion`: `N̄/V = z + 2 b₂ z² + r`, `p/T = z + b₂ z² + s`
  with `0 ≤ r ≤ (3/2) C² z³`, `0 ≤ s ≤ ½ C² z³`
- `abs_virial_le`: `|p/T - ρ + b₂(Λ) ρ²| ≤ 12 C² ρ³` for `z C ≤ ½`

## Not covered
Higher virial coefficients, convergence of the expansion, interactions with an attractive part.

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
- J. Groeneveld, *Two theorems on classical many-particle systems*, Phys. Lett. **3**, 50 (1962)
-/

@[expose] public section

open MeasureTheory Finset Real Set PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasureSpace X] {e : X → ℝ} {z : ℝ} {Λ : Set X}
  [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]

/-! ### The mean density and the pressure -/

omit [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] in
private theorem IsRepulsive.integrable_mayer (h : IsRepulsive e) (hΛ : volume Λ ≠ ⊤) :
    Integrable (fun x => ∫ y in Λ, |e (x - y) - 1|) (volume.restrict Λ) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hm : Measurable fun p : X × X => |e (p.1 - p.2) - 1| :=
    ((h.measurable.comp (measurable_fst.sub measurable_snd)).sub_const 1).norm
  refine .of_bound (StronglyMeasurable.integral_prod_right'
    (f := fun p : X × X => |e (p.1 - p.2) - 1|)
    hm.stronglyMeasurable).aestronglyMeasurable ((volume.restrict Λ).real Set.univ)
    (ae_of_all _ fun x => ?_)
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans_eq
    (one_mul _)
  rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.2 (h.le_one _))]
  linarith [h.nonneg (x - y)]

omit [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] in
/-- `∫∫_{Λ²} |f| = -2 b₂(Λ) V`. -/
private theorem IsRepulsive.integral_mayer (h : IsRepulsive e) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| = -(2 * virialCoefficient e Λ * volume.real Λ) := by
  have hV' : volume.real Λ ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hV, hΛ⟩
  have h1 : ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| = -∫ x in Λ, ∫ y in Λ, (e (x - y) - 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y =>
      abs_of_nonpos (sub_nonpos.2 (h.le_one _)))
  rw [h1, virialCoefficient]
  field_simp

/-- **The virial coefficient is negative and bounded** by the integral of Mayer's function, in
every region: `-C/2 ≤ b₂(Λ) ≤ 0`. -/
theorem virialCoefficient_mem_Icc (h : IsRepulsive e) (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) :
    virialCoefficient e Λ ∈ Set.Icc (-(mayerIntegral e / 2)) 0 := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  have h1 := h.integral_mayer hV hΛ
  have h2 : 0 ≤ ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| :=
    integral_nonneg fun x => integral_nonneg fun y => abs_nonneg _
  have h3 : ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| ≤ mayerIntegral e * volume.real Λ := by
    refine (integral_mono (h.integrable_mayer hΛ) (integrable_const _)
      fun x => h.setIntegral_le x).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [h1] at h2 h3
  constructor <;> nlinarith

/-- **The mean density to second order**: `N̄/V = z + 2 b₂ z² + r` with
`0 ≤ r ≤ (3/2) C² z³`. -/
theorem meanDensity_expansion (h : IsRepulsive e) (hz : 0 ≤ z) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    meanDensity (volume.restrict Λ) e (volume.real Λ) z
        - (z + 2 * virialCoefficient e Λ * z ^ 2)
      ∈ Set.Icc 0 (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  set μ := volume.restrict Λ with hμ
  set V := volume.real Λ with hVdef
  have hs := h.isStableFactor
  have hN : meanNumber μ e z = ∫ x, correlationDensity μ e z ![x] ∂μ :=
    meanNumber_eq_integral hs z
  have hρ := hs.integrable_density (μ := μ) z
  have hm := h.integrable_mayer hΛ
  have hg : Integrable (fun x => z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|) μ :=
    (integrable_const z).sub (hm.const_mul _)
  have hgi : ∫ x, (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|) ∂μ
      = V * (z + 2 * virialCoefficient e Λ * z ^ 2) := by
    rw [integral_sub (integrable_const z) (hm.const_mul _), integral_const, integral_const_mul,
      h.integral_mayer hV hΛ, measureReal_restrict_apply_univ, smul_eq_mul, ← hVdef]
    ring
  have hr : meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)
      = ∫ x, (correlationDensity μ e z ![x] - (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|)) ∂μ := by
    rw [integral_sub hρ hg, hN, hgi]
  have h0 : 0 ≤ meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2) := by
    rw [hr]
    exact integral_nonneg fun x => (density_expansion h hz hΛ x).1.1
  have h1 : meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)
      ≤ V * (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
    rw [hr]
    refine (integral_mono (hρ.sub hg) (integrable_const _)
      fun x => (density_expansion h hz hΛ x).1.2).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have h2 : meanDensity μ e V z - (z + 2 * virialCoefficient e Λ * z ^ 2)
      = (meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)) / V := by
    rw [meanDensity]; field_simp
  rw [h2]
  exact ⟨div_nonneg h0 hV'.le, (div_le_iff₀ hV').2 (h1.trans_eq (mul_comm _ _))⟩

/-- **The pressure to second order**: `p/T = log Ξ/V = z + b₂ z² + s` with
`0 ≤ s ≤ ½ C² z³`. -/
theorem pressure_expansion (h : IsRepulsive e) (hz : 0 ≤ z) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    log (partitionSum (volume.restrict Λ) e z) / volume.real Λ
        - (z + virialCoefficient e Λ * z ^ 2)
          ∈ Set.Icc 0 (1 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  set μ := volume.restrict Λ with hμ
  set V := volume.real Λ with hVdef
  set b := virialCoefficient e Λ with hb
  set C := mayerIntegral e with hC
  have hs := h.isStableFactor
  set g : ℝ → ℝ := fun t => log (partitionSum μ e t) - V * (t + b * t ^ 2) with hg
  set g' : ℝ → ℝ := fun t => (∫ s, grandSum μ e t ![s] ∂μ) / partitionSum μ e t
    - V * (1 + b * (2 * t)) with hg'
  have hd : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    refine ((hasDerivAt_partitionSum hs t).log (hs.partitionSum_pos ht).ne').sub ?_
    refine (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).const_mul b)).const_mul V).congr_deriv ?_
    simp
  have hb' : ∀ t, 0 < t → g' t ∈ Set.Icc 0 (V * (3 / 2 * C ^ 2 * t ^ 2)) := by
    intro t ht
    have h1 := meanDensity_expansion h ht.le hV hΛ
    rw [← hμ, ← hVdef, ← hb, ← hC, meanDensity] at h1
    have h2 : g' t = V / t * (meanNumber μ e t / V - (t + 2 * b * t ^ 2)) := by
      have h3 : meanNumber μ e t
          = t * ((∫ s, grandSum μ e t ![s] ∂μ) / partitionSum μ e t) := by
        rw [meanNumber_eq_deriv hs ht.le,
          ((hasDerivAt_partitionSum hs t).log (hs.partitionSum_pos ht.le).ne').deriv]
      simp only [hg', h3]
      have := ht.ne'
      have := hV'.ne'
      field_simp
    have h4 : 0 ≤ V / t := (div_pos hV' ht).le
    rw [h2]
    refine ⟨mul_nonneg h4 h1.1, (mul_le_mul_of_nonneg_left h1.2 h4).trans_eq ?_⟩
    have := ht.ne'
    field_simp
  have h0 : g 0 = 0 := by
    have : partitionSum μ e 0 = 1 := by
      rw [partitionSum, tsum_eq_single 0 fun N hN => by rw [zero_pow hN, zero_div, zero_mul]]
      simp [configIntegral_zero]
    simp [hg, this]
  have hcont : ∀ t ∈ Ici (0 : ℝ), ContinuousAt g t := fun t ht => (hd t ht).continuousAt
  -- `g` increases, and `g - (V/2) C² t³` decreases
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0)
      (fun t ht => (hcont t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact (hd t (mem_Ioi.1 ht).le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact (hb' t ht).1
  have hanti : AntitoneOn (fun t => g t - V * (1 / 2 * C ^ 2 * t ^ 3)) (Ici 0) := by
    have hd' : ∀ t, HasDerivAt (fun t : ℝ => V * (1 / 2 * C ^ 2 * t ^ 3))
        (V * (3 / 2 * C ^ 2 * t ^ 2)) t := fun t => by
      refine (((hasDerivAt_pow 3 t).const_mul (1 / 2 * C ^ 2)).const_mul V).congr_deriv ?_
      push_cast
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t - V * (3 / 2 * C ^ 2 * t ^ 2))
      (convex_Ici 0)
      (fun t ht => ((hcont t ht).sub (hd' t).continuousAt).continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact ((hd t (mem_Ioi.1 ht).le).sub (hd' t)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact sub_nonpos.2 (hb' t ht).2
  have h1 : 0 ≤ g z := h0.symm.trans_le (hmono self_mem_Ici hz hz)
  have h2 : g z ≤ V * (1 / 2 * C ^ 2 * z ^ 3) := by
    have := hanti self_mem_Ici hz hz
    simp only [h0] at this
    nlinarith
  have h3 : log (partitionSum μ e z) / V - (z + b * z ^ 2) = g z / V := by
    simp only [hg]; field_simp
  rw [h3]
  exact ⟨div_nonneg h1 hV'.le, (div_le_iff₀ hV').2 (h2.trans_eq (mul_comm _ _))⟩

/-- **The second virial coefficient with an error bound**: with `ρ = N̄/V` and
`p/T = log Ξ/V`, `|p/T - ρ + b₂(Λ) ρ²| ≤ 12 C² ρ³` for `z C ≤ ½`. The constant does not depend
on the region. -/
theorem abs_virial_le (h : IsRepulsive e) (hz : 0 ≤ z) (hzC : z * mayerIntegral e ≤ 1 / 2)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) :
    |log (partitionSum (volume.restrict Λ) e z) / volume.real Λ
        - meanDensity (volume.restrict Λ) e (volume.real Λ) z
        + virialCoefficient e Λ * meanDensity (volume.restrict Λ) e (volume.real Λ) z ^ 2|
      ≤ 12 * mayerIntegral e ^ 2 * meanDensity (volume.restrict Λ) e (volume.real Λ) z ^ 3 := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  have hr := meanDensity_expansion h hz hV hΛ
  have hsP := pressure_expansion h hz hV hΛ
  have hb := virialCoefficient_mem_Icc h hV hΛ
  have hs := h.isStableFactor
  -- `z (1 - z C) ≤ ρ ≤ z`
  have hρm := hs.integrable_density (μ := volume.restrict Λ) z
  have hmean : meanDensity (volume.restrict Λ) e (volume.real Λ) z ∈
      Set.Icc (z * (1 - z * mayerIntegral e)) z := by
    rw [meanDensity, meanNumber_eq_integral hs, Set.mem_Icc, le_div_iff₀ hV', div_le_iff₀ hV']
    constructor
    · refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) hρm
        fun x => (density_expansion h hz hΛ x).2)
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    · refine (integral_mono hρm (integrable_const z)
        fun x => (density_mem_Icc h hz x).2).trans_eq ?_
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  set ρ := meanDensity (volume.restrict Λ) e (volume.real Λ) z with hρ
  set P := log (partitionSum (volume.restrict Λ) e z) / volume.real Λ with hP
  set b := virialCoefficient e Λ with hbdef
  set C := mayerIntegral e with hC
  have hC0 : 0 ≤ C := mayerIntegral_nonneg e
  have hzρ : z ≤ 2 * ρ := by nlinarith [hmean.1, mul_le_mul_of_nonneg_left hzC hz]
  have hρ0 : 0 ≤ ρ := by linarith
  have h1 : 0 ≤ b * (ρ ^ 2 - z ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos hb.2 (sub_nonpos.2 (pow_le_pow_left₀ hρ0 hmean.2 2))
  have h2 : b * (ρ ^ 2 - z ^ 2) ≤ C ^ 2 * z ^ 3 := by
    have h3 : z ^ 2 - ρ ^ 2 ≤ 2 * C * z ^ 3 := by
      have h4 : z - ρ ≤ z ^ 2 * C := by nlinarith [hmean.1]
      have h5 := mul_le_mul h4 (show z + ρ ≤ 2 * z by linarith [hmean.2]) (by linarith)
        (mul_nonneg (sq_nonneg z) hC0)
      nlinarith
    have h6 := mul_le_mul (show -b ≤ C / 2 by linarith [hb.1]) h3
      (sub_nonneg.2 (pow_le_pow_left₀ hρ0 hmean.2 2)) (by positivity)
    nlinarith
  have h7 : z ^ 3 ≤ 8 * ρ ^ 3 :=
    (pow_le_pow_left₀ hz hzρ 3).trans_eq (by ring)
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg C)
  rw [abs_le]
  constructor <;> nlinarith [hr.1, hr.2, hsP.1, hsP.2]

end PhysicsMath.StatisticalMechanics.Fluids
