module

public import Mathlib.Analysis.Convex.Integral
public import PhysicsMath.StatisticalMechanics.LorentzGas.Isotropy

/-!
# Irreversibility of the limit equation

The motion among given spheres is reversible, but the averaged density in the Boltzmann–Grad limit
is not: for every convex `G ≥ 0` the functional

`∫∫ G(f_t(x, v)) dx dv`

of a solution of the linear Boltzmann equation does not increase. With `G(s) = s²` the `L²` norm
does not increase. The speed is conserved, so the velocities are integrated over a sphere of a
given radius `r`; integrating over `r` gives the statement on the whole velocity space.

## Physical assumptions
None. These are theorems about the random flight.

## Main results
- `lintegral_flightLaw_invariant`: `dx` times the uniform measure of the velocities is invariant
- `antitoneOn_lintegral_densitySolution`: **the H-theorem** of the linear Boltzmann equation

That the corresponding quantity of the microscopic motion in a fixed configuration is constant
(Liouville's theorem for the billiard) is not proved here.

## References
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t r M : ℝ} {f : Space3 × Space3 → ℝ}

/-- **The invariant measure**: started with a uniformly distributed position and velocity
direction, the random flight keeps this distribution. -/
theorem lintegral_flightLaw_invariant (hlam : 0 ≤ lam) (hr : 0 ≤ r) (ht : 0 ≤ t)
    {g : Space3 × Space3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ m, ∫⁻ z, g z ∂flightLaw lam t y (r • m) ∂sphereMeasure 3
      = ∫⁻ y, ∫⁻ m, g (y, r • m) ∂sphereMeasure 3 := by
  have hm : ∀ (n : ℕ), Measurable fun q : Space3 × Space3 =>
      flightIntegral lam n g t q.1 (r • q.2) := fun n =>
    measurable_flightIntegral_comp lam n hg measurable_const measurable_fst
      (measurable_snd.const_smul r)
  have hm' : ∀ (n : ℕ), Measurable fun y =>
      ∫⁻ m, flightIntegral lam n g t y (r • m) ∂sphereMeasure 3 := fun n =>
    (hm n).lintegral_prod_right'
  have h1 : ∀ y : Space3, ∫⁻ m, ∫⁻ z, g z ∂flightLaw lam t y (r • m) ∂sphereMeasure 3
      = ∑' n, ∫⁻ m, flightIntegral lam n g t y (r • m) ∂sphereMeasure 3 := by
    intro y
    simp_rw [lintegral_flightLaw lam t y _ hg]
    exact lintegral_tsum fun n => ((hm n).comp measurable_prodMk_left).aemeasurable
  simp_rw [h1]
  rw [lintegral_tsum fun n => (hm' n).aemeasurable]
  simp_rw [lintegral_flightIntegral_invariant hlam hr _ hg ht]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => ?_) (hasSum_poissonWeight _ _).summable, (hasSum_poissonWeight _ _).tsum_eq,
    ENNReal.ofReal_one, one_mul]
  have ha : 0 ≤ lam * π * r := mul_nonneg (mul_nonneg hlam pi_pos.le) hr
  exact mul_nonneg (exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg ha ht) _)
    (Nat.cast_nonneg _))

/-- Jensen's inequality and the invariant measure. -/
theorem lintegral_convex_flightExpectation_le (hlam : 0 ≤ lam) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hf : Continuous f) (hfM : ∀ z, |f z| ≤ M) {G : ℝ → ℝ} (hG : ConvexOn ℝ univ G)
    (hGc : Continuous G) (hG0 : ∀ s, 0 ≤ G s) :
    ∫⁻ y, ∫⁻ m, ENNReal.ofReal (G (flightExpectation lam f t y (r • m))) ∂sphereMeasure 3
      ≤ ∫⁻ y, ∫⁻ m, ENNReal.ofReal (G (f (y, r • m))) ∂sphereMeasure 3 := by
  rw [← lintegral_flightLaw_invariant hlam hr ht (g := fun z => ENNReal.ofReal (G (f z)))
    (hGc.comp hf).measurable.ennreal_ofReal]
  refine lintegral_mono fun y => lintegral_mono fun m => ?_
  have := isProbabilityMeasure_flightLaw hlam ht y (r • m)
  have hM : ∀ z, f z ∈ Icc (-M) M := fun z => abs_le.1 (hfM z)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hGc.continuousOn
  have hint : Integrable f (flightLaw lam t y (r • m)) :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hfM)
  have hGint : Integrable (G ∘ f) (flightLaw lam t y (r • m)) :=
    Integrable.of_bound (hGc.comp hf).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB _ (hM z))
  have h := hG.map_integral_le hGc.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hint hGint
  rw [integral_flightLaw hlam ht hf hfM] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall fun z => hG0 _)

/-- `∫∫ G(u)` does not increase along the backward equation. -/
theorem antitoneOn_lintegral_flightExpectation (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hf : Continuous f) (hfM : ∀ z, |f z| ≤ M) {G : ℝ → ℝ} (hG : ConvexOn ℝ univ G)
    (hGc : Continuous G) (hG0 : ∀ s, 0 ≤ G s) :
    AntitoneOn (fun t => ∫⁻ y, ∫⁻ m, ENNReal.ofReal (G (flightExpectation lam f t y (r • m)))
      ∂sphereMeasure 3) (Ici 0) := by
  intro s (hs : 0 ≤ s) t _ hst
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  set g : Space3 × Space3 → ℝ := fun z => flightExpectation lam f s z.1 z.2 with hg
  have hgc : Continuous g := (continuousOn_flightExpectation hlam hf hfM).comp_continuous
    (by fun_prop : Continuous fun z : Space3 × Space3 => (s, z.1, z.2))
    fun _ => ⟨hs, mem_univ _⟩
  have hgM : ∀ z, |g z| ≤ M := fun z => abs_flightExpectation_le hlam hfM hs _ _
  have h := lintegral_convex_flightExpectation_le hlam hr hts hgc hgM hG hGc hG0
  have heq : ∀ y w, flightExpectation lam g (t - s) y w = flightExpectation lam f t y w := by
    intro y w
    rw [hg, ← flightExpectation_add hlam hf hfM hs hts, sub_add_cancel]
  simp only [heq] at h
  exact h

/-- The velocity may be turned around under the integral over the sphere. -/
theorem lintegral_sphereMeasure_neg (h : Space3 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ m, h (-m) ∂sphereMeasure 3 = ∫⁻ m, h m ∂sphereMeasure 3 := by
  have hneg : isometryMap (LinearIsometryEquiv.neg ℝ) = fun m => -m := by
    funext m
    ext j
    simp [isometryMap]
  have := (measurePreserving_isometryMap_sphereMeasure
    (LinearIsometryEquiv.neg ℝ)).lintegral_comp hh
  rwa [hneg] at this

/-- **The H-theorem of the linear Boltzmann equation**: for every convex `G ≥ 0` the functional
`∫∫ G(f_t) dx dv` does not increase. -/
theorem antitoneOn_lintegral_densitySolution (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hf : Continuous f) (hfM : ∀ z, |f z| ≤ M) {G : ℝ → ℝ} (hG : ConvexOn ℝ univ G)
    (hGc : Continuous G) (hG0 : ∀ s, 0 ≤ G s) :
    AntitoneOn (fun t => ∫⁻ x, ∫⁻ m, ENNReal.ofReal (G (densitySolution lam f t x (r • m)))
      ∂sphereMeasure 3) (Ici 0) := by
  have hg := continuous_flipVelocity hf
  have hgM : ∀ z, |flipVelocity f z| ≤ M := fun z => hfM _
  have heq : ∀ t, 0 ≤ t → ∀ x, ∫⁻ m, ENNReal.ofReal (G (densitySolution lam f t x (r • m)))
      ∂sphereMeasure 3 = ∫⁻ m, ENNReal.ofReal (G (flightExpectation lam (flipVelocity f) t x
        (r • m))) ∂sphereMeasure 3 := by
    intro t ht x
    have hc : Continuous fun m : Space3 => flightExpectation lam (flipVelocity f) t x (r • m) :=
      (continuousOn_flightExpectation hlam hg hgM).comp_continuous
        (by fun_prop : Continuous fun m : Space3 => (t, x, r • m)) fun _ => ⟨ht, mem_univ _⟩
    simp only [densitySolution, ← smul_neg]
    exact lintegral_sphereMeasure_neg _ (hGc.comp hc).measurable.ennreal_ofReal
  intro s hs t ht hst
  have h := antitoneOn_lintegral_flightExpectation hlam hr hg hgM hG hGc hG0 hs ht hst
  dsimp only at h ⊢
  rwa [lintegral_congr fun x => heq s hs x, lintegral_congr fun x => heq t ht x]

end PhysicsMath.StatisticalMechanics.LorentzGas
