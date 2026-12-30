module

public import PhysicsMath.Mathematics.ConstantPairSums
public import PhysicsMath.Mathematics.GibbsInequality
public import PhysicsMath.StatisticalMechanics.Fluids.CanonicalGas

/-!
# Henderson's theorem

The pair potential of a classical system in the canonical state is determined by the density of
pairs `ρ₂`, up to a constant: if two potentials give the same `ρ₂` at the same temperature,
number of particles and region, then they differ by a constant for almost every pair of positions
in the region. The proof compares the two canonical densities `P₁`, `P₂` of the positions: the
nonnegative function `(P₁ - P₂)(log P₁ - log P₂)` has the integral `0`. This is Gibbs' inequality
for the free energies, in both directions at once. Everything is exact.

## Physical assumptions
- Two stable pair potentials whose difference is bounded (inputs that describe the systems).

## Main results
- `henderson`: `u₁(x - y) - u₂(x - y) = c` for almost every `(x, y)` in the region
- `henderson_differences`: the same for almost every difference `t` of positions, that is, for
  which `vol (Λ ∩ (Λ + t)) ≠ 0`

## Not covered
Existence of a potential with a given `ρ₂`; potentials with a hard core; the grand canonical
state.

## References
- R. L. Henderson, *A uniqueness theorem for fluid pair correlation functions*, Phys. Lett. A
  **49**, 197 (1974)
-/

@[expose] public section

open MeasureTheory Real Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableSub₂ X] {μ : Measure X}
  [IsFiniteMeasure μ] {u₁ u₂ : X → ℝ} {β b₁ b₂ M : ℝ}

omit [MeasurableSpace X] [MeasurableSub₂ X] in
private theorem pairEnergy_eq_recursivePairSum (u : X → ℝ) {n : ℕ} (x : Fin n → X) :
    pairEnergy u x = recursivePairSum (fun s t => u (s - t)) n x := by
  induction n with
  | zero => simp [pairEnergy, recursivePairSum]
  | succ n ih =>
    rw [recursivePairSum, ← ih]
    simp [pairEnergy, Fin.sum_univ_succ (n := n), Fin.sum_Ioi_succ, Fin.tail]

omit [MeasurableSub₂ X] in
/-- A potential whose Boltzmann factor at `β ≠ 0` is stable is measurable and even. -/
private theorem measurable_and_even_of_isStableFactor {u : X → ℝ} {b : ℝ} (hβ : β ≠ 0)
    (h : IsStableFactor (boltzmannFactor β u) b) : Measurable u ∧ ∀ t, u (-t) = u t := by
  have hlog : ∀ t, u t = log (boltzmannFactor β u t) / -β := fun t => by
    rw [boltzmannFactor, log_exp, eq_div_iff (neg_ne_zero.2 hβ), mul_comm]
  refine ⟨?_, fun t => by rw [hlog, h.even, ← hlog]⟩
  rw [show u = fun t => log (boltzmannFactor β u t) / -β from funext hlog]
  exact h.measurable.log.div_const _

/-- **Henderson's theorem**: two pair potentials with the same density of pairs, at the same
temperature, number of particles `N ≥ 2` and region, differ by a constant almost everywhere on
the differences of the positions. -/
theorem henderson (hμ : μ ≠ 0) (hβ : β ≠ 0)
    (h₁ : IsStableFactor (boltzmannFactor β u₁) b₁)
    (h₂ : IsStableFactor (boltzmannFactor β u₂) b₂) (hM : ∀ t, |u₁ t - u₂ t| ≤ M) (N : ℕ)
    (hρ : ∀ᵐ p ∂(μ.prod μ),
      canonicalPairDensity μ (boltzmannFactor β u₁) (N + 2) p.1 p.2
        = canonicalPairDensity μ (boltzmannFactor β u₂) (N + 2) p.1 p.2) :
    ∃ c, ∀ᵐ p ∂(μ.prod μ), u₁ (p.1 - p.2) - u₂ (p.1 - p.2) = c := by
  obtain ⟨hu₁, he₁⟩ := measurable_and_even_of_isStableFactor hβ h₁
  obtain ⟨hu₂, he₂⟩ := measurable_and_even_of_isStableFactor hβ h₂
  set g : X → ℝ := fun t => u₁ t - u₂ t with hg
  have hgm : Measurable g := hu₁.sub hu₂
  have hge : ∀ t, g (-t) = g t := fun t => by simp only [hg, he₁, he₂]
  set ν : Measure (Fin (N + 2) → X) := Measure.pi fun _ : Fin (N + 2) => μ with hν
  have : NeZero μ := ⟨hμ⟩
  have : NeZero ν := ⟨by
    rw [← Measure.measure_univ_ne_zero, hν, Measure.pi_univ]
    exact prod_ne_zero_iff.2 fun _ _ => Measure.measure_univ_ne_zero.2 hμ⟩
  -- the difference of the total energies
  have hGx : ∀ x : Fin (N + 2) → X, pairEnergy u₁ x - pairEnergy u₂ x = pairEnergy g x :=
    fun x => by simp only [hg, pairEnergy, sum_sub_distrib]
  have hGm : Measurable fun x : Fin (N + 2) → X => pairEnergy g x :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hgm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hGb : ∀ x : Fin (N + 2) → X, ‖pairEnergy g x‖ ≤ ∑ i : Fin (N + 2), ∑ _j ∈ Ioi i, M :=
    fun x => (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum fun j _ => hM _))
  -- the mean of this difference is the same in both states
  have hmean : canonicalMean μ (boltzmannFactor β u₁) (N + 2) (pairEnergy g)
      = canonicalMean μ (boltzmannFactor β u₂) (N + 2) (pairEnergy g) := by
    have hbound : ∀ (b : ℝ) (e : X → ℝ), IsStableFactor e b → ∀ t, |g t| * e t ≤ M * exp (b * 2) :=
      fun b e h t => mul_le_mul (hM t) (h.le_exp t) (h.nonneg t)
        ((abs_nonneg _).trans (hM t))
    have hsum : (pairEnergy g : (Fin (N + 2) → X) → ℝ)
        = fun x => ∑ i, ∑ j ∈ Ioi i, g (x i - x j) := rfl
    rw [hsum, canonicalMean_potentialEnergy (μ := μ) (N := N) h₁ hgm hge (hbound _ _ h₁),
      canonicalMean_potentialEnergy (μ := μ) (N := N) h₂ hgm hge (hbound _ _ h₂)]
    congr 1
    refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hρ).mono fun t ht => ?_)
    exact integral_congr_ae (ht.mono fun s hs => by simp only [hs])
  -- by Gibbs' inequality the total energies differ by a constant
  have hw : ∀ (u : X → ℝ) (x : Fin (N + 2) → X),
      boltzmannWeight (boltzmannFactor β u) x = exp (-β * pairEnergy u x) := fun u x =>
    boltzmannWeight_boltzmannFactor _ _ _
  have hZ : ∀ u : X → ℝ, configIntegral μ (boltzmannFactor β u) (N + 2)
      = ∫ x, exp (-β * pairEnergy u x) ∂ν := fun u => integral_congr_ae (ae_of_all _ (hw u))
  obtain ⟨c, hc⟩ := exists_ae_sub_eq_const_of_mean_eq (ν := ν) (U₁ := pairEnergy u₁)
    (U₂ := pairEnergy u₂) hβ (h₁.integrable_weight.congr (ae_of_all _ (hw u₁)))
    (h₂.integrable_weight.congr (ae_of_all _ (hw u₂)))
    (by simpa only [hGx] using hGm.aestronglyMeasurable)
    (C := ∑ i : Fin (N + 2), ∑ _j ∈ Ioi i, M) (fun x => by rw [hGx]; exact hGb x)
    (by
      simp only [canonicalMean, hZ, hw] at hmean
      simpa only [hGx] using hmean)
  have hconst : ∀ᵐ x ∂ν, recursivePairSum (fun s t => g (s - t)) (N + 2) x = c := by
    filter_upwards [hc] with x hx
    rw [← pairEnergy_eq_recursivePairSum, ← hGx, hx]
  exact ae_eq_const_of_recursivePairSum (k := fun s t => g (s - t))
    (hgm.comp (measurable_fst.sub measurable_snd)) (M := M) (fun s t => hM _) N hconst

/-- **Henderson's theorem on the differences**: for particles in a region `Λ` of a space with a
translation invariant measure, `u₁ - u₂` is constant almost everywhere on the set of the
differences `t` of positions, those with `vol (Λ ∩ (Λ + t)) ≠ 0`. -/
theorem henderson_differences {Y : Type*} [AddCommGroup Y] [MeasureSpace Y] [MeasurableAdd₂ Y]
    [MeasurableSub₂ Y] [MeasurableNeg Y] [SigmaFinite (volume : Measure Y)]
    [(volume : Measure Y).IsAddLeftInvariant] [(volume : Measure Y).IsNegInvariant] {Λ : Set Y}
    (hm : MeasurableSet Λ) {g : Y → ℝ} (hg : Measurable g) {c : ℝ}
    (h : ∀ᵐ p ∂((volume.restrict Λ).prod (volume.restrict Λ)), g (p.1 - p.2) = c) :
    ∀ᵐ t ∂volume, volume (Λ ∩ (fun x => x - t) ⁻¹' Λ) ≠ 0 → g t = c := by
  set F : Y → ENNReal := {t | g t ≠ c}.indicator 1 with hF
  set I : Y → ENNReal := Λ.indicator 1 with hI
  have hS : MeasurableSet {t : Y | g t ≠ c} := (hg (measurableSet_singleton c)).compl
  have hFm : Measurable F := measurable_one.indicator hS
  have hIm : Measurable I := measurable_one.indicator hm
  -- the integral over the pairs of positions vanishes
  have hm2 : Measurable fun p : Y × Y => F (p.1 - p.2) :=
    hFm.comp (measurable_fst.sub measurable_snd)
  have h0 : ∫⁻ x, I x * ∫⁻ y, I y * F (x - y) = 0 := by
    have h1 : ∫⁻ p, F (p.1 - p.2) ∂((volume.restrict Λ).prod (volume.restrict Λ)) = 0 := by
      rw [lintegral_eq_zero_iff hm2]
      filter_upwards [h] with p hp
      simp [hF, hp]
    have h2 : ∀ f : Y → ENNReal, ∫⁻ x, I x * f x = ∫⁻ x in Λ, f x := fun f => by
      rw [← lintegral_indicator hm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Λ <;> simp [hI, hx]
    rw [lintegral_prod (fun p : Y × Y => F (p.1 - p.2)) hm2.aemeasurable] at h1
    simp only [h2]
    exact h1
  have h1 : ∫⁻ t, F t * volume (Λ ∩ (fun x => x - t) ⁻¹' Λ) = 0 := by
    have h2 : ∀ x, ∫⁻ y, I y * F (x - y) = ∫⁻ t, I (x - t) * F t := fun x => by
      rw [← lintegral_sub_left_eq_self (fun y => I y * F (x - y)) x]
      exact lintegral_congr fun t => by rw [sub_sub_cancel]
    have hJ : Measurable (Function.uncurry fun x t : Y => I x * (I (x - t) * F t)) :=
      (hIm.comp measurable_fst).mul
        ((hIm.comp (measurable_fst.sub measurable_snd)).mul (hFm.comp measurable_snd))
    simp only [h2] at h0
    have h3 : ∀ x, I x * ∫⁻ t, I (x - t) * F t = ∫⁻ t, I x * (I (x - t) * F t) := fun x =>
      (lintegral_const_mul _ ((hIm.comp (measurable_const.sub measurable_id)).mul hFm)).symm
    simp only [h3] at h0
    rw [lintegral_lintegral_swap hJ.aemeasurable] at h0
    refine Eq.trans (lintegral_congr fun t => ?_) h0
    have hmt : MeasurableSet ((fun x => x - t) ⁻¹' Λ) := hm.preimage (measurable_id.sub_const t)
    have h4 : ∀ x, I x * (I (x - t) * F t)
        = (Λ ∩ (fun x => x - t) ⁻¹' Λ).indicator 1 x * F t := fun x => by
      by_cases hx : x ∈ Λ <;> by_cases hy : x - t ∈ Λ <;> simp [hI, hx, hy]
    simp only [h4]
    rw [lintegral_mul_const _ (measurable_one.indicator (hm.inter hmt)),
      lintegral_indicator_one (hm.inter hmt), mul_comm]
  have hmv : Measurable fun t : Y => volume (Λ ∩ (fun x => x - t) ⁻¹' Λ) := by
    have hs : MeasurableSet {p : Y × Y | p.2 ∈ Λ ∧ p.2 - p.1 ∈ Λ} :=
      (measurable_snd hm).inter ((measurable_snd.sub measurable_fst) hm)
    exact measurable_measure_prodMk_left (ν := volume) hs
  have hm3 : Measurable fun t : Y => F t * volume (Λ ∩ (fun x => x - t) ⁻¹' Λ) := hFm.mul hmv
  rw [lintegral_eq_zero_iff hm3] at h1
  filter_upwards [h1] with t ht hv
  by_contra hc
  have h2 : F t = 1 := by simp [hF, hc]
  simp only [h2, one_mul, Pi.zero_apply] at ht
  exact hv ht

end PhysicsMath.StatisticalMechanics.Fluids
