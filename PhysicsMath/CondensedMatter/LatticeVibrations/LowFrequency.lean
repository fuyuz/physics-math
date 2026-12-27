module

public import PhysicsMath.CondensedMatter.LatticeVibrations.SoundWaves

/-!
# Integrals over the Brillouin zone at low frequency

Let `g` be a decreasing nonnegative function of the frequency. As the scale `t` of the frequencies
tends to zero,

`∫_{[0,1)^d} g(ω(θ)/t) dθ / t^d → ∫_{ℝ^d} g(2πc |φ|) dφ`:

only the neighbourhood of `θ = 0` contributes, where the frequency is linear in `θ`. This is used
for the number of low modes and for the heat capacity at low temperature; no approximation of
Debye's kind is made.

## Main results
- `tendsto_integral_dispersion_div`
-/

@[expose] public section

open Real Filter MeasureTheory Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d : ℕ}

/-- The spheres have volume zero. -/
theorem volume_radius_eq [NeZero d] (r : ℝ) : volume {φ : Fin d → ℝ | radius φ = r} = 0 := by
  have h := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (s := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r)
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet
  have e : {φ : Fin d → ℝ | radius φ = r}
      = WithLp.toLp 2 ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
    ext φ
    simp [radius_eq_norm]
  rw [e, h, Measure.addHaar_sphere]

/-- **Scaling at low frequency.** `g` is continuous except possibly at `r₀`, decreasing and
nonnegative on `[0, ∞)`, and `g (4c |φ|)` is integrable. -/
theorem tendsto_integral_dispersion_div [NeZero d] {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) (hga : AntitoneOn g (Ici 0)) (r₀ : ℝ)
    (hgc : ∀ x, x ≠ r₀ → ContinuousAt g x)
    (hint : Integrable fun φ : Fin d → ℝ => g (4 * c * radius φ)) :
    Tendsto (fun t => (∫ θ in unitCube d, g (dispersion c θ / t)) / t ^ d) (𝓝[>] 0)
      (𝓝 (∫ φ : Fin d → ℝ, g (2 * π * c * radius φ))) := by
  set B : Set (Fin d → ℝ) := univ.pi fun _ => Ico (-(1 / 2) : ℝ) (1 / 2) with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  set F : ℝ → (Fin d → ℝ) → ℝ := fun t φ =>
    B.indicator (fun θ => g (dispersion c θ / t)) (t • φ) with hF
  have hmeas : ∀ t, Measurable fun θ : Fin d → ℝ => g (dispersion c θ / t) := fun t =>
    hgm.comp ((continuous_dispersion c).measurable.div_const t)
  -- the integral over the cube is `t^d` times the integral of `F t`
  have hscale : ∀ t : ℝ, 0 < t →
      (∫ θ in unitCube d, g (dispersion c θ / t)) / t ^ d = ∫ φ, F t φ := by
    intro t ht
    have h1 : ∫ θ in unitCube d, g (dispersion c θ / t)
        = ∫ θ in B, g (dispersion c θ / t) := by
      rw [hB, ← integral_unitCube_centeredRep _ (hmeas t).aestronglyMeasurable]
      simp only [dispersion_centeredRep]
    have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℝ))
      (B.indicator fun θ => g (dispersion c θ / t)) t (hR := ht.le)
    rw [Module.finrank_fin_fun, integral_indicator hBm, ← h1] at h2
    rw [hF, h2, smul_eq_mul, inv_mul_eq_div]
  have hmain : Tendsto (fun t => ∫ φ, F t φ) (𝓝[>] 0)
      (𝓝 (∫ φ : Fin d → ℝ, g (2 * π * c * radius φ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun φ => g (4 * c * radius φ)) (Eventually.of_forall fun t => ?_) ?_ hint ?_
    · exact (((hmeas t).indicator hBm).comp (measurable_const_smul t)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine Eventually.of_forall fun φ => ?_
      have h0 : (0 : ℝ) ≤ 4 * c * radius φ := mul_nonneg (by positivity) (radius_nonneg φ)
      simp only [hF, indicator]
      split_ifs with h
      · have hbz : ∀ i, |(t • φ) i| ≤ 1 / 2 := fun i =>
          abs_le.2 ⟨(h i (mem_univ i)).1, (h i (mem_univ i)).2.le⟩
        have h3 := mul_radius_le_dispersion hc.le hbz
        rw [radius_smul, abs_of_pos ht] at h3
        have h4 : 4 * c * radius φ ≤ dispersion c (t • φ) / t := by
          rw [le_div_iff₀ ht]
          linarith
        rw [Real.norm_of_nonneg (hg0 _ (h0.trans h4))]
        exact hga h0 (h0.trans h4) h4
      · rw [norm_zero]
        exact hg0 _ h0
    · have hnull : ∀ᵐ φ : Fin d → ℝ, 2 * π * c * radius φ ≠ r₀ := by
        have h2 : (2 * π * c) ≠ 0 := by have := pi_pos; positivity
        have e : {φ : Fin d → ℝ | ¬2 * π * c * radius φ ≠ r₀}
            = {φ | radius φ = r₀ / (2 * π * c)} := by
          ext φ
          rw [mem_ofPred_eq, mem_ofPred_eq, not_not, eq_div_iff h2, mul_comm]
        rw [ae_iff, e]
        exact volume_radius_eq _
      filter_upwards [hnull] with φ hφ
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t • φ ∈ B := by
        have h1 : Tendsto (fun t : ℝ => t • φ) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id.smul_const φ : Tendsto (fun t : ℝ => id t • φ) (𝓝 0) _)
        have h2 : (univ.pi fun _ : Fin d => Ioo (-(1 / 2) : ℝ) (1 / 2)) ∈ 𝓝 (0 : Fin d → ℝ) :=
          set_pi_mem_nhds finite_univ fun _ _ => Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [(h1.eventually h2).filter_mono nhdsWithin_le_nhds] with t ht i hi
        exact Ioo_subset_Ico_self (ht i hi)
      refine ((hgc _ hφ).tendsto.comp (tendsto_dispersion_smul_div c φ)).congr' ?_
      filter_upwards [hmem] with t ht
      change g (dispersion c (t • φ) / t)
        = B.indicator (fun θ => g (dispersion c θ / t)) (t • φ)
      rw [indicator_of_mem ht]
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hscale t ht).symm

end PhysicsMath.CondensedMatter.LatticeVibrations
