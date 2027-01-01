module

public import Mathlib.MeasureTheory.Constructions.Pi
public import PhysicsMath.Mathematics.GaussianLinearForms
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density
public import PhysicsMath.StatisticalMechanics.HeatBaths.Basic

/-!
# The noise of a bath in equilibrium (fluctuation–dissipation theorem of the second kind)

At time `0` the bath has the canonical distribution `∝ e^{-E/T}` of its energy
`E = ∑ j, (p j² + ω j² (q j - c j x / ω j²)²) / 2` for the given position `x` of the particle.
Then the displacements `y j = q j - c j x / ω j²` and the momenta `p j` are independent and
Gaussian with the variances `T / ω j²` and `T`, and the force `ξ` of the generalized Langevin
equation is a Gaussian process with mean `0` and

`E ξ(t) ξ(s) = T Γ(t - s)`:

the friction and the noise have the same origin. The Boltzmann constant is `1`. The state of the
bath relative to the particle is a vector `z : ι ⊕ ι → ℝ` with `z (inl j) = y j` and
`z (inr j) = p j`.

## Physical assumptions
The canonical distribution of the bath at time `0` (the hypothesis `HasLaw _ (bathCanonical ..)`).
The equations of motion (`Basic.lean`) give the force `ξ`.

## Main definitions
- `bathEnergy`, `bathCanonical`: the canonical distribution of the bath
- `thermalLaw`: independent Gaussian `y j`, `p j`
- `noise`: the force `ξ` as a random variable

## Main results
- `map_bathCanonical`: the canonical distribution gives `thermalLaw`
- `isGaussianProcess_noise`, `integral_noise`
- `integral_noise_mul_noise`: **`E ξ(t) ξ(s) = T Γ(t - s)`**

## References
- R. Kubo, *The fluctuation-dissipation theorem*, Rep. Prog. Phys. **29**, 255 (1966)
- R. Zwanzig, *Nonlinear generalized Langevin equations*, J. Stat. Phys. **9**, 215 (1973)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.HeatBaths

variable {ι : Type*} [Fintype ι] (B : OscillatorBath ι)

/-- The energy of the bath, with the coupling to a particle at the position `x`. -/
noncomputable def bathEnergy (x : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ j, (z.2 j ^ 2 / 2 + B.freq j ^ 2 * displacement B j (z.1 j) x ^ 2 / 2)

/-- **The canonical distribution of the bath** at the temperature `T` for the position `x` of the
particle: the density `e^{-E/T} / Z` in the positions and momenta of the oscillators. -/
noncomputable def bathCanonical (T x : ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) :=
  volume.withDensity fun z =>
    ENNReal.ofReal (gibbsDensity volume (bathEnergy B x) T⁻¹ z)

/-- The variances `T / ω j²` of the displacements and `T` of the momenta. -/
noncomputable def thermalVariance (T : ℝ) : ι ⊕ ι → ℝ≥0 :=
  Sum.elim (fun j => (T / B.freq j ^ 2).toNNReal) fun _ => T.toNNReal

/-- **The equilibrium law of the state of the bath relative to the particle**: all displacements
and momenta are independent and Gaussian with mean `0`. -/
noncomputable def thermalLaw (T : ℝ) : Measure (ι ⊕ ι → ℝ) :=
  Measure.pi fun k => gaussianReal 0 (thermalVariance B T k)

instance (T : ℝ) : IsProbabilityMeasure (thermalLaw B T) := by
  unfold thermalLaw
  infer_instance

omit [Fintype ι] in
private theorem measurable_state (x : ℝ) :
    Measurable fun z : (ι → ℝ) × (ι → ℝ) =>
      Sum.elim (fun j => displacement B j (z.1 j) x) z.2 := by
  refine Measurable.of_eval fun k => ?_
  rcases k with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, displacement] <;> fun_prop

/-- **The canonical distribution gives independent Gaussian displacements and momenta.** -/
theorem map_bathCanonical {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (bathCanonical B T x).map
        (fun z => Sum.elim (fun j => displacement B j (z.1 j) x) z.2) = thermalLaw B T := by
  set m : ι ⊕ ι → ℝ := Sum.elim (fun j => B.coupling j * x / B.freq j ^ 2) fun _ => 0 with hm
  set v := thermalVariance B T with hv
  have hω : ∀ j, 0 < B.freq j ^ 2 := fun j => pow_pos (B.freq_pos j) 2
  have hv0 : ∀ k, v k ≠ 0 := by
    rintro (j | j)
    · simpa [hv, thermalVariance, Real.toNNReal_eq_zero] using div_pos hT (hω j)
    · simpa [hv, thermalVariance, Real.toNNReal_eq_zero] using hT
  set g : (ι ⊕ ι → ℝ) → ℝ := fun w => ∏ k, gaussianPDFReal (m k) (v k) (w k) with hg
  set μ := Measure.pi fun k => gaussianReal (m k) (v k) with hμ
  have hμg : μ = volume.withDensity fun w => ENNReal.ofReal (g w) :=
    pi_gaussianReal_eq_withDensity_prod m hv0
  set e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ) with he
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ ι => ℝ).symm
  -- the product density is proportional to the Boltzmann factor
  set K : ℝ := ∏ k, (√(2 * π * v k))⁻¹ with hK
  have hgK : ∀ z, g (e.symm z) = K * exp (-T⁻¹ * bathEnergy B x z) := by
    intro z
    have hexp : -T⁻¹ * bathEnergy B x z
        = ∑ k, -(e.symm z k - m k) ^ 2 / (2 * v k) := by
      rw [bathEnergy, Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ((v (.inl j) : ℝ≥0) : ℝ) = T / B.freq j ^ 2 :=
        Real.coe_toNNReal _ (div_pos hT (hω j)).le
      have h2 : ((v (.inr j) : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT.le
      have h3 : e.symm z (.inl j) = z.1 j := rfl
      have h4 : e.symm z (.inr j) = z.2 j := rfl
      have := (B.freq_pos j).ne'
      have := hT.ne'
      simp only [h1, h2, h3, h4, hm, Sum.elim_inl, Sum.elim_inr, displacement]
      field_simp
      ring
    rw [hexp, exp_sum, hK, ← Finset.prod_mul_distrib]
    rfl
  have hint : ∫ z, g (e.symm z) = 1 := by
    rw [hmp.integral_comp e.symm.measurableEmbedding g]
    have h1 : μ.real Set.univ = 1 := by
      have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
      exact probReal_univ
    have h0 : ∀ w, 0 ≤ g w := fun w =>
      Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _
    have hi : Integrable g :=
      Integrable.fintype_prod fun k => integrable_gaussianPDFReal (m k) (v k)
    rw [hμg, measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)] at h1
    exact h1
  have hZ : K * statePartitionFunction volume (bathEnergy B x) T⁻¹ = 1 := by
    rw [statePartitionFunction, ← integral_const_mul, ← hint]
    exact integral_congr_ae (ae_of_all _ fun z => (hgK z).symm)
  have hcan : bathCanonical B T x = μ.map e := by
    have hdens : ∀ z, gibbsDensity volume (bathEnergy B x) T⁻¹ z = g (e.symm z) := by
      intro z
      rw [hgK, gibbsDensity, eq_inv_of_mul_eq_one_left hZ, inv_mul_eq_div]
    rw [bathCanonical]
    simp only [hdens]
    refine Measure.ext fun s hs => ?_
    have h1 := (hmp.restrict_preimage_emb e.symm.measurableEmbedding (e ⁻¹' s)).lintegral_comp_emb
      e.symm.measurableEmbedding fun w => ENNReal.ofReal (g w)
    have h2 : e.symm ⁻¹' (e ⁻¹' s) = s := by
      ext z
      simp
    rw [h2] at h1
    rw [withDensity_apply _ hs, h1, e.map_apply, hμg, withDensity_apply _ (e.measurable hs)]
  have hsub : MeasurePreserving (fun w k => w k - m k) μ (thermalLaw B T) := by
    refine measurePreserving_pi (f := fun k y => y - m k) _ _ fun k =>
      ⟨measurable_id.sub_const _, ?_⟩
    rw [gaussianReal_map_sub_const, sub_self]
  rw [hcan, Measure.map_map (measurable_state B x) e.measurable]
  refine Eq.trans (congrArg (fun f => μ.map f) (funext fun w => ?_)) hsub.map_eq
  funext k
  rcases k with j | j
  · rfl
  · exact (sub_zero _).symm

/-- A bath that is in equilibrium at time `0` for the position `x` of the particle has the thermal
law of displacements and momenta. -/
theorem hasLaw_thermalLaw_of_hasLaw_bathCanonical {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T x : ℝ} (hT : 0 < T) {Y : Ω → (ι → ℝ) × (ι → ℝ)}
    (hY : HasLaw Y (bathCanonical B T x) P) :
    HasLaw (fun ω => Sum.elim (fun j => displacement B j ((Y ω).1 j) x) (Y ω).2)
      (thermalLaw B T) P := by
  have h : HasLaw (fun z : (ι → ℝ) × (ι → ℝ) => Sum.elim
      (fun j => displacement B j (z.1 j) x) z.2) (thermalLaw B T) (bathCanonical B T x) := by
    exact ⟨(measurable_state B x).aemeasurable, map_bathCanonical B hT x⟩
  exact h.comp hY

/-- The coefficients of the force of the bath as a linear form of its state at time `0`. -/
noncomputable def noiseCoeff (t : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun j => B.coupling j * cos (B.freq j * t))
    fun j => B.coupling j * sin (B.freq j * t) / B.freq j

/-- **The noise** `ξ(t)` for the state `z` of the bath at time `0`. -/
noncomputable def noise (z : ι ⊕ ι → ℝ) (t : ℝ) : ℝ :=
  bathForce B (fun j => z (.inl j)) (fun j => z (.inr j)) t

theorem noise_eq_sum (z : ι ⊕ ι → ℝ) (t : ℝ) : noise B z t = ∑ k, noiseCoeff B t k * z k := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [noiseCoeff, Sum.elim_inl, Sum.elim_inr]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ι ⊕ ι → ℝ} {T : ℝ}

/-- **The noise is a Gaussian process.** -/
theorem isGaussianProcess_noise (h : HasLaw Z (thermalLaw B T) P) :
    IsGaussianProcess (fun t ω => noise B (Z ω) t) P := by
  simp only [noise_eq_sum]
  exact isGaussianProcess_sum_mul h (noiseCoeff B)

/-- The noise has mean `0`. -/
theorem integral_noise (h : HasLaw Z (thermalLaw B T) P) (t : ℝ) :
    ∫ ω, noise B (Z ω) t ∂P = 0 := by
  simp only [noise_eq_sum]
  exact (memLp_and_integral_sum_mul h (noiseCoeff B t)).2.1

/-- **The fluctuation–dissipation theorem of the second kind**: the correlation of the noise is the
temperature times the memory of the friction, `E ξ(t) ξ(s) = T Γ(t - s)`. -/
theorem integral_noise_mul_noise (hT : 0 ≤ T) (h : HasLaw Z (thermalLaw B T) P) (t s : ℝ) :
    ∫ ω, noise B (Z ω) t * noise B (Z ω) s ∂P = T * memory B (t - s) := by
  simp only [noise_eq_sum]
  rw [integral_sum_mul_mul_sum_mul h, Fintype.sum_sum_type, ← Finset.sum_add_distrib, memory,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hω := (B.freq_pos j).ne'
  have h1 : ((thermalVariance B T (.inl j) : ℝ≥0) : ℝ) = T / B.freq j ^ 2 :=
    Real.coe_toNNReal _ (div_nonneg hT (sq_nonneg _))
  have h2 : ((thermalVariance B T (.inr j) : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT
  rw [h1, h2]
  simp only [noiseCoeff, Sum.elim_inl, Sum.elim_inr, mul_sub, cos_sub]
  field_simp

end PhysicsMath.StatisticalMechanics.HeatBaths
