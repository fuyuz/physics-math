module

public import PhysicsMath.Mathematics.ConstantPairSums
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
  -- the potentials are measurable and even, as their Boltzmann factors are
  have hu : ∀ {u : X → ℝ} {b : ℝ}, IsStableFactor (boltzmannFactor β u) b →
      Measurable u ∧ ∀ t, u (-t) = u t := fun {u b} h => by
    have hlog : ∀ t, u t = log (boltzmannFactor β u t) / -β := fun t => by
      rw [boltzmannFactor, log_exp, eq_div_iff (neg_ne_zero.2 hβ), mul_comm]
    refine ⟨?_, fun t => by rw [hlog, h.even, ← hlog]⟩
    rw [show u = fun t => log (boltzmannFactor β u t) / -β from funext hlog]
    exact h.measurable.log.div_const _
  obtain ⟨hu₁, he₁⟩ := hu h₁
  obtain ⟨hu₂, he₂⟩ := hu h₂
  set g : X → ℝ := fun t => u₁ t - u₂ t with hg
  have hgm : Measurable g := hu₁.sub hu₂
  have hge : ∀ t, g (-t) = g t := fun t => by simp only [hg, he₁, he₂]
  set ν : Measure (Fin (N + 2) → X) := Measure.pi fun _ : Fin (N + 2) => μ with hν
  have : NeZero μ := ⟨hμ⟩
  have : NeZero ν := ⟨by
    rw [← Measure.measure_univ_ne_zero, hν, Measure.pi_univ]
    exact prod_ne_zero_iff.2 fun _ _ => Measure.measure_univ_ne_zero.2 hμ⟩
  set Q₁ := configIntegral μ (boltzmannFactor β u₁) (N + 2) with hQ₁
  set Q₂ := configIntegral μ (boltzmannFactor β u₂) (N + 2) with hQ₂
  set w₁ : (Fin (N + 2) → X) → ℝ := boltzmannWeight (boltzmannFactor β u₁) with hw₁
  set w₂ : (Fin (N + 2) → X) → ℝ := boltzmannWeight (boltzmannFactor β u₂) with hw₂
  have hw₁e : ∀ x, w₁ x = exp (-β * pairEnergy u₁ x) := fun x =>
    boltzmannWeight_boltzmannFactor _ _ _
  have hw₂e : ∀ x, w₂ x = exp (-β * pairEnergy u₂ x) := fun x =>
    boltzmannWeight_boltzmannFactor _ _ _
  have hi₁ : Integrable w₁ ν := h₁.integrable_weight
  have hi₂ : Integrable w₂ ν := h₂.integrable_weight
  have hQ1 : 0 < Q₁ := by
    have : Q₁ = ∫ x, exp (-β * pairEnergy u₁ x) ∂ν := integral_congr_ae (ae_of_all _ hw₁e)
    rw [this]
    exact integral_exp_pos (hi₁.congr (ae_of_all _ hw₁e))
  have hQ2 : 0 < Q₂ := by
    have : Q₂ = ∫ x, exp (-β * pairEnergy u₂ x) ∂ν := integral_congr_ae (ae_of_all _ hw₂e)
    rw [this]
    exact integral_exp_pos (hi₂.congr (ae_of_all _ hw₂e))
  -- the mean of `∑ g` is the same in both states
  set G : (Fin (N + 2) → X) → ℝ := pairEnergy g with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    hgm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hGb : ∀ x, ‖G x‖ ≤ ∑ i : Fin (N + 2), ∑ _j ∈ Ioi i, M := fun x => by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum fun j _ => ?_))
    exact hM _
  have hmean : canonicalMean μ (boltzmannFactor β u₁) (N + 2) G
      = canonicalMean μ (boltzmannFactor β u₂) (N + 2) G := by
    have hbound : ∀ (b : ℝ) (e : X → ℝ), IsStableFactor e b → ∀ t, |g t| * e t ≤ M * exp (b * 2) :=
      fun b e h t => mul_le_mul (hM t) (h.le_exp t) (h.nonneg t)
        ((abs_nonneg _).trans (hM t))
    have e₁ := canonicalMean_potentialEnergy (μ := μ) (N := N) h₁ hgm hge
      (hbound _ _ h₁)
    have e₂ := canonicalMean_potentialEnergy (μ := μ) (N := N) h₂ hgm hge
      (hbound _ _ h₂)
    change canonicalMean μ (boltzmannFactor β u₁) (N + 2)
        (fun x => ∑ i, ∑ j ∈ Ioi i, g (x i - x j))
      = canonicalMean μ (boltzmannFactor β u₂) (N + 2)
        (fun x => ∑ i, ∑ j ∈ Ioi i, g (x i - x j))
    rw [e₁, e₂]
    congr 1
    refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hρ).mono fun t ht => ?_)
    exact integral_congr_ae (ht.mono fun s hs => by simp only [hs])
  -- the function `(P₁ - P₂)(log P₁ - log P₂)`
  set P₁ : (Fin (N + 2) → X) → ℝ := fun x => w₁ x / Q₁ with hP₁
  set P₂ : (Fin (N + 2) → X) → ℝ := fun x => w₂ x / Q₂ with hP₂
  have hP1 : ∀ x, 0 < P₁ x := fun x => div_pos (hw₁e x ▸ exp_pos _) hQ1
  have hP2 : ∀ x, 0 < P₂ x := fun x => div_pos (hw₂e x ▸ exp_pos _) hQ2
  have hlog : ∀ x, log (P₁ x) - log (P₂ x) = -β * G x - (log Q₁ - log Q₂) := fun x => by
    have hGx : G x = pairEnergy u₁ x - pairEnergy u₂ x := by
      simp only [hG, hg, pairEnergy, sum_sub_distrib]
    simp only [hP₁, hP₂]
    rw [log_div (hw₁e x ▸ (exp_pos _).ne') hQ1.ne', log_div (hw₂e x ▸ (exp_pos _).ne') hQ2.ne',
      hw₁e, hw₂e, log_exp, log_exp, hGx]
    ring
  set F : (Fin (N + 2) → X) → ℝ := fun x => (P₁ x - P₂ x) * (log (P₁ x) - log (P₂ x)) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rcases le_total (P₁ x) (P₂ x) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (log_le_log (hP1 x) h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (log_le_log (hP2 x) h))
  have hPG : ∀ (w : (Fin (N + 2) → X) → ℝ), Integrable w ν → Integrable (fun x => G x * w x) ν :=
    fun w hw => hw.bdd_mul hGm.aestronglyMeasurable (ae_of_all _ hGb)
  have hPi₁ : Integrable P₁ ν := hi₁.div_const _
  have hPi₂ : Integrable P₂ ν := hi₂.div_const _
  have hGP₁ : Integrable (fun x => G x * P₁ x) ν :=
    ((hPG w₁ hi₁).div_const Q₁).congr (ae_of_all _ fun x => mul_div_assoc _ _ _)
  have hGP₂ : Integrable (fun x => G x * P₂ x) ν :=
    ((hPG w₂ hi₂).div_const Q₂).congr (ae_of_all _ fun x => mul_div_assoc _ _ _)
  have hFeq : F = fun x => -β * (G x * P₁ x - G x * P₂ x)
      - (log Q₁ - log Q₂) * (P₁ x - P₂ x) := by
    funext x
    simp only [hF, hlog]
    ring
  have hdiffG : Integrable (fun x => G x * P₁ x - G x * P₂ x) ν := hGP₁.sub hGP₂
  have hdiffP : Integrable (fun x => P₁ x - P₂ x) ν := hPi₁.sub hPi₂
  have hFi : Integrable F ν := hFeq ▸ (hdiffG.const_mul (-β)).sub (hdiffP.const_mul _)
  have hint : ∫ x, F x ∂ν = 0 := by
    have hn : ∀ (w : (Fin (N + 2) → X) → ℝ) (Q : ℝ), ∫ x, G x * (w x / Q) ∂ν
        = (∫ x, G x * w x ∂ν) / Q := fun w Q => by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => (mul_div_assoc _ _ _).symm)
    have h1 : ∫ x, P₁ x ∂ν = 1 := by
      rw [hP₁, integral_div]; exact div_self hQ1.ne'
    have h2 : ∫ x, P₂ x ∂ν = 1 := by
      rw [hP₂, integral_div]; exact div_self hQ2.ne'
    have h3 : ∫ x, G x * P₁ x ∂ν = ∫ x, G x * P₂ x ∂ν := by
      rw [hP₁, hP₂]
      beta_reduce
      rw [hn, hn]
      exact hmean
    rw [hFeq, integral_sub (hdiffG.const_mul (-β)) (hdiffP.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub hGP₁ hGP₂, integral_sub hPi₁ hPi₂, h1, h2, h3]
    ring
  have hF_ae := (integral_eq_zero_iff_of_nonneg hF0 hFi).1 hint
  -- hence the two densities agree, and `∑ g` is constant
  have hconst : ∀ᵐ x ∂ν, recursivePairSum (fun s t => g (s - t)) (N + 2) x
      = -(log Q₁ - log Q₂) / β := by
    filter_upwards [hF_ae] with x hx
    have hPeq : P₁ x = P₂ x := by
      rcases mul_eq_zero.1 hx with h | h
      · exact sub_eq_zero.1 h
      · exact log_injOn_pos (hP1 x) (hP2 x) (sub_eq_zero.1 h)
    have h0 := hlog x
    rw [hPeq, sub_self] at h0
    rw [← pairEnergy_eq_recursivePairSum, ← hG, eq_div_iff hβ]
    linear_combination h0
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
