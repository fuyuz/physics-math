module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.IntervalHalves
public import PhysicsMath.Mathematics.SymmetricWalk
public import PhysicsMath.StatisticalMechanics.Irreversibility.Multibaker

/-!
# Diffusion and entropy in the chain of baker's maps

A density that does not depend on the stretched coordinate `x` keeps this property, and its
contents of the cells obey **exactly** the discrete diffusion equation
`ν' l = (ν (l-1) + ν (l+1))/2`: from then on the reversible deterministic motion is
indistinguishable from a random walk. The entropy of the density is constant in time, while the
entropy of the contents of the cells does not decrease. A density that does not depend on the
squeezed coordinate `y` behaves in the opposite way, so what distinguishes the direction of time
is the initial state and not the law of motion.

## Physical assumptions
The chain of baker's maps (`Multibaker`). The initial density is chosen; time is discrete.

## Main definitions
- `bakerStep`: the evolution of a density that depends on `y` only
- `cellContent`: the probability of a cell
- `cellEntropy`: `-∑ ν log ν` of the contents of the cells

## Main results
- `cellContent_iterate_bakerInv`: the discrete diffusion equation
- `cellContent_uniformCell`, `tsum_sq_mul_cellContent_uniformCell`: the binomial distribution and
  `⟨l²⟩ = n` for a state that starts uniformly in one cell
- `integral_negMulLog_iterate_bakerInv`: the entropy of the density is conserved
- `monotone_cellEntropy_iterate_bakerInv`: the entropy of the cells does not decrease
- `monotone_cellEntropy_iterate_baker`: for densities independent of `y` it grows towards the past

## Not covered
The approach to the random walk for general initial densities.

## References
- P. Gaspard, *Diffusion, effusion, and chaotic scattering: an exactly solvable Liouvillian
  dynamics*, J. Stat. Phys. **68**, 673 (1992)
-/

@[expose] public section

open MeasureTheory Set Real Function PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Irreversibility

/-- A density on the chain that does not depend on `x`. -/
def stripDensity (ρ : ℤ → ℝ → ℝ) (z : ℤ × ℝ × ℝ) : ℝ := ρ z.1 z.2.2

/-- The new density of a density that depends on `y` only. -/
noncomputable def bakerStep (ρ : ℤ → ℝ → ℝ) (l : ℤ) (y : ℝ) : ℝ :=
  if y < 1 / 2 then ρ (l + 1) (2 * y) else ρ (l - 1) (2 * y - 1)

/-- The probability of the cell `l` for the density `σ`. -/
noncomputable def cellContent (σ : ℤ × ℝ × ℝ → ℝ) (l : ℤ) : ℝ :=
  ∫ p, σ (l, p) ∂unitLength.prod unitLength

/-- The entropy `-∑ ν log ν` of the contents of the cells. -/
noncomputable def cellEntropy (σ : ℤ × ℝ × ℝ → ℝ) : ℝ := ∑' l, negMulLog (cellContent σ l)

private theorem integral_unitLength (f : ℝ → ℝ) :
    ∫ y, f y ∂unitLength = ∫ y in (0 : ℝ)..1, f y := by
  rw [unitLength, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

theorem stripDensity_comp_bakerInv (ρ : ℤ → ℝ → ℝ) :
    stripDensity ρ ∘ bakerInv = stripDensity (bakerStep ρ) := by
  funext z
  simp only [Function.comp_apply, stripDensity, bakerInv, bakerStep]
  split_ifs <;> rfl

/-- **The independence of `x` is kept** for all later times. -/
theorem stripDensity_comp_iterate_bakerInv (ρ : ℤ → ℝ → ℝ) (n : ℕ) :
    stripDensity ρ ∘ bakerInv^[n] = stripDensity (bakerStep^[n] ρ) := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ', ← comp_assoc, stripDensity_comp_bakerInv, ih, ← iterate_succ_apply]

theorem cellContent_stripDensity (ρ : ℤ → ℝ → ℝ) (l : ℤ) :
    cellContent (stripDensity ρ) l = ∫ y in (0 : ℝ)..1, ρ l y := by
  simp only [cellContent, stripDensity]
  rw [integral_fun_snd (ρ l), probReal_univ, one_smul, integral_unitLength]

private theorem intervalIntegrable_iterate_bakerStep {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ l, IntervalIntegrable (ρ l) volume 0 1) (n : ℕ) :
    ∀ l, IntervalIntegrable (bakerStep^[n] ρ l) volume 0 1 := by
  induction n with
  | zero => exact hρ
  | succ n ih =>
    rw [iterate_succ_apply']
    exact fun l => (intervalIntegral_ite_halves (ih (l + 1)) (ih (l - 1))).1

/-- **The discrete diffusion equation**: the contents of the cells of a density that does not
depend on `x` evolve like a symmetric random walk. -/
theorem cellContent_iterate_bakerInv {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ l, IntervalIntegrable (ρ l) volume 0 1) (n : ℕ) :
    cellContent (stripDensity ρ ∘ bakerInv^[n])
      = walkStep^[n] (cellContent (stripDensity ρ)) := by
  rw [stripDensity_comp_iterate_bakerInv]
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l
    have h := intervalIntegrable_iterate_bakerStep hρ n
    rw [iterate_succ_apply', iterate_succ_apply', ← ih, walkStep, cellContent_stripDensity,
      cellContent_stripDensity, cellContent_stripDensity, add_comm (∫ y in (0 : ℝ)..1, _)]
    exact (intervalIntegral_ite_halves (h (l + 1)) (h (l - 1))).2

/-- The uniform distribution on the cell `0`. -/
def uniformCell : ℤ × ℝ × ℝ → ℝ := stripDensity fun l _ => (Pi.single 0 1 : ℤ → ℝ) l

theorem cellContent_uniformCell_zero : cellContent uniformCell = Pi.single 0 1 := by
  funext l
  rw [uniformCell, cellContent_stripDensity, intervalIntegral.integral_const, sub_zero, one_smul]

private theorem cellContent_uniformCell_iterate (n : ℕ) :
    cellContent (uniformCell ∘ bakerInv^[n]) = walkStep^[n] (Pi.single 0 1) := by
  rw [← cellContent_uniformCell_zero]
  exact cellContent_iterate_bakerInv (fun _ => intervalIntegrable_const) n

/-- **The binomial distribution**: the probability of the cell `l` after `n` steps. -/
theorem cellContent_uniformCell (n : ℕ) (l : ℤ) :
    cellContent (uniformCell ∘ bakerInv^[n]) l
      = ∑ k ∈ Finset.range (n + 1),
          if 2 * (k : ℤ) - n = l then (n.choose k : ℝ) / 2 ^ n else 0 := by
  rw [cellContent_uniformCell_iterate, iterate_walkStep_single]

/-- **The mean square displacement** after `n` steps is `n`. -/
theorem tsum_sq_mul_cellContent_uniformCell (n : ℕ) :
    ∑' l : ℤ, (l : ℝ) ^ 2 * cellContent (uniformCell ∘ bakerInv^[n]) l = n := by
  rw [cellContent_uniformCell_iterate, tsum_sq_mul_iterate_walkStep_single]

/-- **The entropy of the density is conserved** by the motion. -/
theorem integral_negMulLog_iterate_bakerInv {σ : ℤ × ℝ × ℝ → ℝ} (hσ : Measurable σ)
    (hint : Integrable (fun z => negMulLog (σ z)) bakerVolume) (n : ℕ) :
    Integrable (fun z => negMulLog (σ (bakerInv^[n] z))) bakerVolume
      ∧ ∫ z, negMulLog (σ (bakerInv^[n] z)) ∂bakerVolume
        = ∫ z, negMulLog (σ z) ∂bakerVolume := by
  induction n with
  | zero => exact ⟨hint, rfl⟩
  | succ n ih =>
    set g : ℤ × ℝ × ℝ → ℝ := fun z => negMulLog (σ (bakerInv^[n + 1] z)) with hg
    have hgm : AEStronglyMeasurable g bakerVolume :=
      (continuous_negMulLog.measurable.comp
        (hσ.comp (measurable_bakerInv.iterate _))).aestronglyMeasurable
    have hae : g ∘ baker =ᵐ[bakerVolume] fun z => negMulLog (σ (bakerInv^[n] z)) := by
      filter_upwards [ae_mem_bakerStates] with z hz
      rw [Function.comp_apply, hg]
      dsimp only
      rw [iterate_succ_apply, bakerInv_baker hz]
    refine ⟨(measurePreserving_baker.integrable_comp hgm).1 (ih.1.congr hae.symm), ?_⟩
    rw [← ih.2, ← integral_congr_ae hae]
    conv_lhs => rw [← measurePreserving_baker.map_eq]
    rw [integral_map measurable_baker.aemeasurable]
    · rfl
    · rwa [measurePreserving_baker.map_eq]

private theorem monotone_cellEntropy_of_walk {σ : ℕ → ℤ × ℝ × ℝ → ℝ}
    (hwalk : ∀ n, cellContent (σ n) = walkStep^[n] (cellContent (σ 0)))
    (h0 : ∀ l, 0 ≤ cellContent (σ 0) l) (hfin : (support (cellContent (σ 0))).Finite) :
    Monotone fun n => cellEntropy (σ n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hpos : ∀ n l, 0 ≤ walkStep^[n] (cellContent (σ 0)) l := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [iterate_succ_apply']
      exact walkStep_nonneg ih
  simp only [cellEntropy, hwalk (n + 1), hwalk n, iterate_succ_apply']
  exact entropy_le_entropy_walkStep (finite_support_iterate_walkStep hfin n) (hpos n)

/-- **The entropy of the cells does not decrease** for a density that does not depend on `x` and
occupies finitely many cells, although the entropy of the density itself is constant. -/
theorem monotone_cellEntropy_iterate_bakerInv {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ l, IntervalIntegrable (ρ l) volume 0 1) (h0 : ∀ l y, 0 ≤ ρ l y)
    (hfin : (support (cellContent (stripDensity ρ))).Finite) :
    Monotone fun n => cellEntropy (stripDensity ρ ∘ bakerInv^[n]) := by
  refine monotone_cellEntropy_of_walk (cellContent_iterate_bakerInv hρ) (fun l => ?_) hfin
  exact integral_nonneg fun p => h0 l p.2

/-- A density on the chain that does not depend on `y`. -/
def fibreDensity (ρ : ℤ → ℝ → ℝ) (z : ℤ × ℝ × ℝ) : ℝ := ρ z.1 z.2.1

/-- The density one step *earlier* of a density that depends on `x` only. -/
noncomputable def bakerStepBack (ρ : ℤ → ℝ → ℝ) (l : ℤ) (x : ℝ) : ℝ :=
  if x < 1 / 2 then ρ (l - 1) (2 * x) else ρ (l + 1) (2 * x - 1)

theorem fibreDensity_comp_iterate_baker (ρ : ℤ → ℝ → ℝ) (n : ℕ) :
    fibreDensity ρ ∘ baker^[n] = fibreDensity (bakerStepBack^[n] ρ) := by
  have h1 : ∀ ρ, fibreDensity ρ ∘ baker = fibreDensity (bakerStepBack ρ) := by
    intro ρ
    funext z
    simp only [Function.comp_apply, fibreDensity, baker, bakerStepBack]
    split_ifs <;> rfl
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih => rw [iterate_succ', ← comp_assoc, h1, ih, ← iterate_succ_apply]

theorem cellContent_fibreDensity (ρ : ℤ → ℝ → ℝ) (l : ℤ) :
    cellContent (fibreDensity ρ) l = ∫ x in (0 : ℝ)..1, ρ l x := by
  simp only [cellContent, fibreDensity]
  rw [integral_fun_fst (ρ l), probReal_univ, one_smul, integral_unitLength]

/-- **The diffusion equation towards the past**: for a density that does not depend on `y`, the
contents `n` steps *earlier* are those of the random walk after `n` steps. -/
theorem cellContent_iterate_baker {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ l, IntervalIntegrable (ρ l) volume 0 1) (n : ℕ) :
    cellContent (fibreDensity ρ ∘ baker^[n]) = walkStep^[n] (cellContent (fibreDensity ρ)) := by
  rw [fibreDensity_comp_iterate_baker]
  have hint : ∀ n l, IntervalIntegrable (bakerStepBack^[n] ρ l) volume 0 1 := by
    intro n
    induction n with
    | zero => exact hρ
    | succ n ih =>
      rw [iterate_succ_apply']
      exact fun l => (intervalIntegral_ite_halves (ih (l - 1)) (ih (l + 1))).1
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l
    rw [iterate_succ_apply', iterate_succ_apply', ← ih, walkStep, cellContent_fibreDensity,
      cellContent_fibreDensity, cellContent_fibreDensity]
    exact (intervalIntegral_ite_halves (hint n (l - 1)) (hint n (l + 1))).2

/-- **The opposite behaviour**: for a density that does not depend on `y`, the entropy of the
cells grows towards the past, so it decreases until the density is reached. -/
theorem monotone_cellEntropy_iterate_baker {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ l, IntervalIntegrable (ρ l) volume 0 1) (h0 : ∀ l x, 0 ≤ ρ l x)
    (hfin : (support (cellContent (fibreDensity ρ))).Finite) :
    Monotone fun n => cellEntropy (fibreDensity ρ ∘ baker^[n]) := by
  refine monotone_cellEntropy_of_walk (cellContent_iterate_baker hρ) (fun l => ?_) hfin
  exact integral_nonneg fun p => h0 l p.1

end PhysicsMath.StatisticalMechanics.Irreversibility
