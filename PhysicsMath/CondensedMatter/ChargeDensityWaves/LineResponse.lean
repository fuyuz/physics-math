module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Why chains are unstable: the response of electrons on a line

Electrons on a line with the Fermi wave number `k_F` answer to a static potential of the wave
number `q` with `χ(q) = (2/(π q)) log |(q + 2k_F)/(q - 2k_F)|` (`ħ = m = 1`), which diverges at
`q = 2k_F`. A lattice vibration that couples to the electrons is therefore unstable near `2k_F`
for every coupling at zero temperature (Kohn's anomaly in one dimension, Peierls).

## Physical assumptions
- Free electrons on a line at zero temperature, linear response; the static susceptibility is the
  principal value `(4/2π) P∫_{-k_F}^{k_F} dk/(ε(k+q) - ε(k))`, `ε(k) = k²/2`.
- The softened frequency `Ω(q)² = Ω₀(q)² - g² χ(q)` of the lattice vibration is an input: the
  **approximation** in which the electrons follow the lattice adiabatically and fluctuations of
  the lattice are neglected. In a strictly one-dimensional system they destroy long-range order.

## Main definitions
- `lineIntegral kF q δ`, `lineSusceptibility kF q`

## Main results
- `lineIntegral_eq`, `tendsto_lineIntegral`: the principal value
- `tendsto_lineSusceptibility_zero`: the density of states at long waves
- `tendsto_lineSusceptibility`: the divergence at `2k_F`
- `eventually_softened_neg`: the instability for every coupling

## References
- W. Kohn, *Image of the Fermi Surface in the Vibration Spectrum of a Metal*,
  Phys. Rev. Lett. **2**, 393 (1959), doi 10.1103/PhysRevLett.2.393
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

variable {kF q δ : ℝ}

/-- The susceptibility `(2/(π q)) log |(q + 2k_F)/(q - 2k_F)|` of electrons on a line. -/
noncomputable def lineSusceptibility (kF q : ℝ) : ℝ :=
  2 / (π * q) * log |(q + 2 * kF) / (q - 2 * kF)|

/-- The integral of `1/(ε(k+q) - ε(k))` over the Fermi sea without the interval of half width `δ`
around the zero `k = -q/2` of the denominator. -/
noncomputable def lineIntegral (kF q δ : ℝ) : ℝ :=
  (∫ k in (-kF)..(-q / 2 - δ), ((k + q) ^ 2 / 2 - k ^ 2 / 2)⁻¹)
    + ∫ k in (-q / 2 + δ)..kF, ((k + q) ^ 2 / 2 - k ^ 2 / 2)⁻¹

private theorem inv_energy (k : ℝ) :
    ((k + q) ^ 2 / 2 - k ^ 2 / 2)⁻¹ = q⁻¹ * (k + q / 2)⁻¹ := by
  rw [← mul_inv]
  congr 1
  ring

/-- For `0 < q < 2k_F` (so that there is a small `δ`) the integral
has the same value for every small `δ`. -/
theorem lineIntegral_eq (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < kF - q / 2) :
    lineIntegral kF q δ = q⁻¹ * log ((q + 2 * kF) / (2 * kF - q)) := by
  have h1 : (∫ k in (-kF)..(-q / 2 - δ), (k + q / 2)⁻¹) = log (δ / (kF - q / 2)) := by
    rw [integral_comp_add_right (fun x => x⁻¹), integral_inv_of_neg (by linarith) (by linarith)]
    rw [show -q / 2 - δ + q / 2 = -δ by ring, show -kF + q / 2 = -(kF - q / 2) by ring,
      neg_div_neg_eq]
  have h2 : (∫ k in (-q / 2 + δ)..kF, (k + q / 2)⁻¹) = log ((kF + q / 2) / δ) := by
    rw [integral_comp_add_right (fun x => x⁻¹), integral_inv_of_pos (by linarith) (by linarith),
      show -q / 2 + δ + q / 2 = δ by ring]
  have h3 : 0 < kF - q / 2 := by linarith
  have h4 : 0 < kF + q / 2 := by linarith
  simp only [lineIntegral, inv_energy, intervalIntegral.integral_const_mul]
  rw [h1, h2, ← mul_add, ← log_mul (div_ne_zero hδ.ne' h3.ne') (div_ne_zero h4.ne' hδ.ne')]
  have h5 : (2 * kF - q) ≠ 0 := by linarith
  have e : δ / (kF - q / 2) * ((kF + q / 2) / δ) = (q + 2 * kF) / (2 * kF - q) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h3.ne' hδ.ne') h5]
    ring
  rw [e]

/-- **The principal value**: `χ(q) = (4/2π) P∫ dk/(ε(k+q) - ε(k))` for `0 < q < 2k_F`. -/
theorem tendsto_lineIntegral (hq : 0 < q) (hqk : q < 2 * kF) :
    Tendsto (fun δ => 4 / (2 * π) * lineIntegral kF q δ) (𝓝[>] 0)
      (𝓝 (lineSusceptibility kF q)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < kF - q / 2 by linarith)] with δ hδ
  have h : |(q + 2 * kF) / (q - 2 * kF)| = (q + 2 * kF) / (2 * kF - q) := by
    rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith), neg_sub]
  rw [lineIntegral_eq hq hδ.1 hδ.2, lineSusceptibility, h]
  field_simp
  ring

/-- Above `2k_F` the denominator has no zero in the Fermi sea, and `χ` is the ordinary
integral. -/
theorem lineSusceptibility_eq_integral (hkF : 0 < kF) (hq : 2 * kF < q) :
    lineSusceptibility kF q
      = 4 / (2 * π) * ∫ k in (-kF)..kF, ((k + q) ^ 2 / 2 - k ^ 2 / 2)⁻¹ := by
  have h1 : 0 < -kF + q / 2 := by linarith
  have h2 : 0 < kF + q / 2 := by linarith
  have h : |(q + 2 * kF) / (q - 2 * kF)| = (kF + q / 2) / (-kF + q / 2) := by
    rw [abs_of_pos (div_pos (by linarith) (by linarith)),
      div_eq_div_iff (by linarith) h1.ne']
    ring
  simp only [inv_energy, intervalIntegral.integral_const_mul]
  rw [integral_comp_add_right (fun x => x⁻¹), integral_inv_of_pos h1 h2, lineSusceptibility, h]
  have hq0 : q ≠ 0 := by linarith
  field_simp
  ring

/-- For long waves `χ` is the density of states `2/(π k_F)` at the Fermi energy. -/
theorem tendsto_lineSusceptibility_zero (hkF : 0 < kF) :
    Tendsto (lineSusceptibility kF) (𝓝[≠] 0) (𝓝 (2 / (π * kF))) := by
  have hk : (2 * kF) ≠ 0 := by positivity
  have hd : HasDerivAt (fun q => log (2 * kF + q) - log (2 * kF - q)) kF⁻¹ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (2 * kF)).log (by simpa using hk)
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_sub (2 * kF)).log (by simpa using hk)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq, add_zero, sub_zero]
    field_simp
    ring
  have h := (hd.tendsto_slope_zero).const_mul (2 / π)
  have e : 2 / π * kF⁻¹ = 2 / (π * kF) := by
    field_simp
  rw [e] at h
  refine h.congr' ?_
  have hsmall : ∀ᶠ q in 𝓝[≠] (0 : ℝ), q ∈ Ioo (-(2 * kF)) (2 * kF) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hsmall, self_mem_nhdsWithin] with q hq (hq0 : q ≠ 0)
  have h1 : 2 * kF + q ≠ 0 := by linarith [hq.1]
  have h2 : 2 * kF - q ≠ 0 := by linarith [hq.2]
  have h3 : |(q + 2 * kF) / (q - 2 * kF)| = |(2 * kF + q) / (2 * kF - q)| := by
    rw [abs_div, abs_div, add_comm, abs_sub_comm]
  rw [lineSusceptibility, h3, log_abs, log_div h1 h2]
  simp only [zero_add, add_zero, sub_zero, sub_self, smul_eq_mul]
  field_simp

/-- **The susceptibility diverges at `2k_F`**. -/
theorem tendsto_lineSusceptibility (hkF : 0 < kF) :
    Tendsto (lineSusceptibility kF) (𝓝[≠] (2 * kF)) atTop := by
  have hk : 0 < 2 * kF := by positivity
  have hden : Tendsto (fun q => |q - 2 * kF|) (𝓝[≠] (2 * kF)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((continuous_id.sub continuous_const).abs.tendsto (2 * kF)).mono_left
        (nhdsWithin_le_nhds (s := {2 * kF}ᶜ)) (f := fun q : ℝ => |q - 2 * kF|)
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 2 * kF)
      exact abs_pos.mpr (sub_ne_zero.mpr hq)
  have hnum : Tendsto (fun q => |q + 2 * kF|) (𝓝[≠] (2 * kF)) (𝓝 (4 * kF)) := by
    have h := ((continuous_id.add continuous_const).abs.tendsto (2 * kF)).mono_left
      (nhdsWithin_le_nhds (s := {2 * kF}ᶜ)) (f := fun q : ℝ => |q + 2 * kF|)
    have e : |2 * kF + 2 * kF| = 4 * kF := by
      rw [abs_of_pos (by linarith)]
      ring
    exact e ▸ h
  have hratio : Tendsto (fun q => |(q + 2 * kF) / (q - 2 * kF)|) (𝓝[≠] (2 * kF)) atTop := by
    have h := hnum.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hden)
    refine h.congr fun q => ?_
    rw [Function.comp_apply, abs_div, div_eq_mul_inv]
  have hpre : Tendsto (fun q => 2 / (π * q)) (𝓝[≠] (2 * kF)) (𝓝 (2 / (π * (2 * kF)))) := by
    have h : ContinuousAt (fun q => 2 / (π * q)) (2 * kF) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero pi_ne_zero hk.ne')
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  exact hpre.pos_mul_atTop (div_pos two_pos (mul_pos pi_pos hk)) (tendsto_log_atTop.comp hratio)

/-- **Every coupling makes the lattice unstable**: whatever the bare frequency `Ω₀(q)`, continuous
at `2k_F`, and the coupling `g ≠ 0`, the softened square `Ω₀² - g² χ` is negative near `2k_F`. -/
theorem eventually_softened_neg {Ω₀ : ℝ → ℝ} {g : ℝ} (hkF : 0 < kF) (hg : g ≠ 0)
    (hΩ : ContinuousAt Ω₀ (2 * kF)) :
    ∀ᶠ q in 𝓝[≠] (2 * kF), Ω₀ q ^ 2 - g ^ 2 * lineSusceptibility kF q < 0 := by
  have h1 := (tendsto_lineSusceptibility hkF).const_mul_atTop (sq_pos_of_ne_zero hg)
  have h2 : ∀ᶠ q in 𝓝[≠] (2 * kF), Ω₀ q ^ 2 < Ω₀ (2 * kF) ^ 2 + 1 :=
    nhdsWithin_le_nhds ((hΩ.pow 2).eventually_lt_const (lt_add_one _))
  filter_upwards [h2, h1.eventually_ge_atTop (Ω₀ (2 * kF) ^ 2 + 1)] with q hq hχ
  linarith

end PhysicsMath.CondensedMatter.ChargeDensityWaves
