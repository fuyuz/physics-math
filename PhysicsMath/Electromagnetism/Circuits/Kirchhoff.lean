module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.Electromagnetism.Magnetostatics.AmpereLaw
public import PhysicsMath.Electromagnetism.Maxwell.ChargeConservation
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# Where Kirchhoff's rules come from

**Node rule.** The conservation of charge `∂_t ρ + ∇ · j = 0` gives for a box: the charge in it
changes by the current that flows in through its faces. If no charge accumulates, the currents into
a node add up to zero.

**Loop rule.** Faraday's law gives for a parallelogram: the sum of the voltages along its four
sides is minus the change of the magnetic flux through it.

## Physical assumptions
These rules are exact statements about Maxwell's theory. A circuit of **concentrated elements** is
an approximation and an input: the fields vary slowly, so that radiation and the time a signal
takes across the circuit are neglected; charge accumulates only on the plates of capacitors;
magnetic flux changes only in the coils (`Φ = L I`); the current passes a node only through the
wires. Under these assumptions the two rules become the equations of `Loop.lean` and
`Network.lean`.

## Main results
- `node_rule`, `node_rule_of_isStationary`
- `loop_rule`

## References
- G. Kirchhoff, *Ueber den Durchgang eines elektrischen Stromes durch eine Ebene, insbesondere
  durch eine kreisförmige*, Ann. Phys. **140**, 497 (1845), doi 10.1002/andp.18451400402
- J. D. Jackson, *Classical Electrodynamics*, §5.15
-/

@[expose] public section

open MeasureTheory Matrix Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Magnetostatics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Circuits

variable {J : Current} {A : Potential}

/-- The partial derivatives of `f(t, ·)` are the spatial partial derivatives of `f`. -/
private theorem hasFDerivAt_vecCons (t : ℝ) (y : Space) :
    HasFDerivAt (fun z : Space => (vecCons t z : FourVector))
      (ContinuousLinearMap.pi
        (vecCons (0 : Space →L[ℝ] ℝ) fun i => ContinuousLinearMap.proj i)) y := by
  refine hasFDerivAt_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact hasFDerivAt_const t y
  · exact hasFDerivAt_apply i y

private theorem partialDeriv_comp_vecCons {f : FourVector → ℝ} {t : ℝ} {y : Space}
    (hf : DifferentiableAt ℝ f (vecCons t y)) (i : Fin 3) :
    partialDeriv i (fun z => f (vecCons t z)) y = partialDeriv i.succ f (vecCons t y) := by
  have h := hf.hasFDerivAt.comp y (hasFDerivAt_vecCons t y)
  rw [partialDeriv, show (fun z => f (vecCons t z)) = f ∘ fun z => vecCons t z from rfl,
    h.fderiv, ContinuousLinearMap.comp_apply, partialDeriv]
  congr 1
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Pi.single_apply]

private theorem contDiff_vecCons (t : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n fun z : Space => (vecCons t z : FourVector) := by
  refine contDiff_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiff_const
  · exact contDiff_pi.1 contDiff_id i

private theorem hasDerivAt_vecCons (t : ℝ) (y : Space) :
    HasDerivAt (fun s : ℝ => (vecCons s y : FourVector)) (Pi.single 0 1) t := by
  refine hasDerivAt_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (hasDerivAt_id' t).congr_deriv (by simp)
  · exact (hasDerivAt_const t (y i)).congr_deriv (by simp [Fin.succ_ne_zero])

private theorem continuous_vecCons :
    Continuous fun p : ℝ × Space => (vecCons p.1 p.2 : FourVector) := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

/-- **The node rule**: for a conserved current the charge in the box `[a, b]` changes by the
current that flows in through the six faces. -/
theorem node_rule (hJ : ContDiff ℝ 1 J)
    (hc : ∀ x, ∑ ν, partialDeriv ν (fun y => J y ν) x = 0) {a b : Space} (hab : a ≤ b) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in Icc a b, chargeDensity J (vecCons s y))
      (-∑ i : Fin 3,
        ((∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            currentDensity J (vecCons t (i.insertNth (b i) z)) i)
          - ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            currentDensity J (vecCons t (i.insertNth (a i) z)) i)) t := by
  have hJν : ∀ ν, ContDiff ℝ 1 fun y => J y ν := contDiff_pi.1 hJ
  -- differentiate the charge
  have hρ : ∀ (s : ℝ) (y : Space), HasDerivAt (fun s => J (vecCons s y) 0)
      (partialDeriv 0 (fun x => J x 0) (vecCons s y)) s := fun s y =>
    ((hJν 0).differentiable one_ne_zero (vecCons s y)).hasFDerivAt.comp_hasDerivAt s
      (f := fun s => (vecCons s y : FourVector)) (hasDerivAt_vecCons s y)
  have hd0 : Continuous fun p : ℝ × Space => partialDeriv 0 (fun x => J x 0) (vecCons p.1 p.2) :=
    (continuous_partialDeriv (hJν 0)).comp continuous_vecCons
  have hρc : ∀ s : ℝ, Continuous fun y : Space => J (vecCons s y) 0 := fun s =>
    (hJν 0).continuous.comp (continuous_vecCons.comp (Continuous.prodMk_right s))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc (a := a) (b := b))
    ).exists_bound_of_continuousOn hd0.continuousOn
  have hQ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc a b))
    (F := fun s y => J (vecCons s y) 0)
    (F' := fun s y => partialDeriv 0 (fun x => J x 0) (vecCons s y)) (x₀ := t)
    (bound := fun _ => M) (Metric.closedBall_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hρc s).aestronglyMeasurable)
    ((hρc t).continuousOn.integrableOn_compact isCompact_Icc)
    (hd0.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy s hs
      exact hM (s, y) ⟨hs, hy⟩)
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (Filter.Eventually.of_forall fun y s _ => hρ s y)).2
  refine hQ.congr_deriv ?_
  -- the divergence theorem
  set V : Space → Space := fun y i => J (vecCons t y) i.succ with hV
  have hVd : ∀ i, ContDiff ℝ 1 fun y => V y i := fun i => (hJν i.succ).comp (contDiff_vecCons t)
  have hVc : ContDiff ℝ 1 V := contDiff_pi.2 hVd
  have hdiv : ∀ y : Space, ∑ i, fderiv ℝ V y (Pi.single i 1) i
      = -partialDeriv 0 (fun x => J x 0) (vecCons t y) := by
    intro y
    have h1 : ∀ i : Fin 3, fderiv ℝ V y (Pi.single i 1) i
        = partialDeriv i.succ (fun x => J x i.succ) (vecCons t y) := by
      intro i
      rw [← partialDeriv_comp_vecCons ((hJν i.succ).differentiable one_ne_zero _), partialDeriv,
        fderiv_pi fun k => (hVd k).differentiable one_ne_zero y]
      rfl
    have h2 := hc (vecCons t y)
    rw [Fin.sum_univ_succ] at h2
    simp only [h1]
    linarith
  have hgauss := integral_divergence_of_hasFDerivAt_off_countable a b hab V (fderiv ℝ V) ∅
    countable_empty hVc.continuous.continuousOn
    (fun y _ => (hVc.differentiable one_ne_zero y).hasFDerivAt)
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      ((hVc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hdiv, integral_neg] at hgauss
  simp only [currentDensity]
  rw [← hgauss, neg_neg]

/-- The node rule for the fields of Maxwell's theory: a current for which the action can be
stationary is conserved. -/
theorem node_rule_of_isStationary (h : IsStationary J A) (hJ : ContDiff ℝ 1 J) {a b : Space}
    (hab : a ≤ b) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in Icc a b, chargeDensity J (vecCons s y))
      (-∑ i : Fin 3,
        ((∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            currentDensity J (vecCons t (i.insertNth (b i) z)) i)
          - ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            currentDensity J (vecCons t (i.insertNth (a i) z)) i)) t :=
  node_rule hJ (h.partialDeriv_current hJ) hab t

/-- **The loop rule**: the circulation of the electric field around a parallelogram, the sum of
the voltages along its sides, is minus the rate of change of the magnetic flux through it. -/
theorem loop_rule (hA : ContDiff ℝ 2 A) (p u v : Space) (t : ℝ) :
    HasDerivAt (fun s => parallelogramFlux (fun y => magneticField A (vecCons s y)) p u v)
      (-parallelogramCirculation (fun y => electricField A (vecCons t y)) p u v) t := by
  have hF : ∀ μ ν : Fin 4, ContDiff ℝ 1 fun x => fieldStrength A x μ ν := fun μ ν =>
    contDiff_fieldStrength (n := 1) hA μ ν
  have hB : ∀ i : Fin 3, ContDiff ℝ 1 fun x => magneticField A x i := fun i => by
    fin_cases i
    exacts [hF 3 2, hF 1 3, hF 2 1]
  have hE : ∀ i : Fin 3, ContDiff ℝ 1 fun x => electricField A x i := fun i => hF 0 i.succ
  set n : Space := u ⨯₃ v with hn
  set pt : ℝ → ℝ → Space := fun r s => p + s • u + r • v with hpt
  set g : ℝ → ℝ → ℝ → ℝ := fun τ r s => magneticField A (vecCons τ (pt r s)) ⬝ᵥ n with hg
  set g' : ℝ → ℝ → ℝ → ℝ := fun τ r s =>
    ∑ i, partialDeriv 0 (fun x => magneticField A x i) (vecCons τ (pt r s)) * n i with hg'
  have hmap : Continuous fun q : ℝ × ℝ × ℝ => (vecCons q.1 (pt q.2.1 q.2.2) : FourVector) :=
    continuous_vecCons.comp (continuous_fst.prodMk
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => p + q.2.2 • u + q.2.1 • v))
  have hgc : Continuous fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2 :=
    continuous_finsetSum _ fun i _ => ((hB i).continuous.comp hmap).mul continuous_const
  have hg'c : Continuous fun q : ℝ × ℝ × ℝ => g' q.1 q.2.1 q.2.2 :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_partialDeriv (hB i)).comp hmap).mul continuous_const
  have hder : ∀ τ r s, HasDerivAt (fun τ => g τ r s) (g' τ r s) τ := by
    intro τ r s
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ _
    exact ((hB i).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt τ
      (f := fun τ => (vecCons τ (pt r s) : FourVector)) (hasDerivAt_vecCons τ _)
  -- differentiate under both integrals
  have hgc3 : ∀ τ, Continuous (Function.uncurry fun r s => g τ r s) := fun τ =>
    hgc.comp (continuous_const.prodMk continuous_id)
  have hg'c2 : ∀ r, Continuous (Function.uncurry fun τ s => g' τ r s) := fun r =>
    hg'c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hg'c3 : Continuous (Function.uncurry fun (q : ℝ × ℝ) s => g' q.1 q.2 s) :=
    hg'c.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hinner : ∀ τ r, HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, g τ r s)
      (∫ s in (0 : ℝ)..1, g' τ r s) τ := fun τ r =>
    hasDerivAt_intervalIntegral_of_continuous (F := fun τ s => g τ r s)
      (F' := fun τ s => g' τ r s) (fun τ => (hgc3 τ).uncurry_left r) (hg'c2 r)
      (fun τ s => hder τ r s) τ
  have hc1 : ∀ τ, Continuous fun r => ∫ s in (0 : ℝ)..1, g τ r s := fun τ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hgc3 τ) _ _
  have hc2 : Continuous (Function.uncurry fun τ r => ∫ s in (0 : ℝ)..1, g' τ r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg'c3 0 1
  have houter : HasDerivAt (fun τ => ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g τ r s)
      (∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g' t r s) t :=
    hasDerivAt_intervalIntegral_of_continuous (F := fun τ r => ∫ s in (0 : ℝ)..1, g τ r s)
      (F' := fun τ r => ∫ s in (0 : ℝ)..1, g' τ r s) hc1 hc2 hinner t
  refine houter.congr_deriv ?_
  rw [circulation_eq_flux_curl (F := fun y => electricField A (vecCons t y))
      (fun i => (hE i).comp (contDiff_vecCons t)), parallelogramFlux,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hcurl : ∀ (y : Space) (i : Fin 3), curl (fun z => electricField A (vecCons t z)) y i
      = spatialCurl (electricField A) (vecCons t y) i := by
    intro y i
    have h1 : ∀ m k : Fin 3, partialDeriv m (fun z => electricField A (vecCons t z) k) y
        = partialDeriv m.succ (fun x => electricField A x k) (vecCons t y) := fun m k =>
      partialDeriv_comp_vecCons ((hE k).differentiable one_ne_zero _) m
    fin_cases i <;>
      simp only [curl, spatialCurl, h1, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl]
  simp only [hg', ← hn, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcurl, ← neg_mul]
  congr 1
  have := faraday hA (vecCons t (pt r s)) i
  simp only [hpt] at this ⊢
  linarith

end PhysicsMath.Electromagnetism.Circuits
