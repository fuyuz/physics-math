module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.NearEquilibrium.Onsager

/-!
# Currents near equilibrium: Onsager's reciprocal relations

The rates `r F i j` of a jump process depend on finitely many forces `F a`, with
`log (r F i j / r F j i) = β (E i - E j) + ∑ a, F a d a i j`. The force `F a` is conjugate to the
counter `J a` with the antisymmetric increments `d a`. At `F = 0` the canonical distribution is
stationary and no current flows. Near equilibrium the stationary currents are linear in the forces,
`J a ≈ ∑ b, L a b F b`, and the matrix `L` is symmetric: **Onsager's reciprocal relations**.

The reason is visible in the formula `L a b = ½ ∑ i j, w i j x a i j x b i j`, where
`w i j = π i r i j` is the flux in equilibrium, `x a i j = d a i j + f a j - f a i`, and `f a`
solves the Poisson equation of the counter `J a` in equilibrium (`IsPoissonSolution`). The same
formula gives that `L` is positive semidefinite and that `2 L a a` is the rate at which the
variance of `J a` grows in equilibrium.

**Prigogine's principle of minimal entropy production** holds near equilibrium to leading order
only: among the distributions `π (1 - ε g)` at the forces `ε F`, the entropy production is
`ε² ½ ∑ w (∑ a, F a d a + g j - g i)² + o(ε²)`, and this quadratic function is minimal exactly
for the stationary distribution (to first order in `ε`). Nothing is claimed here about the minimum
of the entropy production beyond this order.

## Physical assumptions
Those of `Postulates`: a Markov jump process, reversibility of the jumps and local detailed balance
(`IsNearEquilibrium`). The increments are antisymmetric, the rates are differentiable in the forces
at `0`, and irreducible at `0`. The forces do not depend on time.

Not covered: forces that change sign under time reversal, such as a magnetic field (the
Onsager–Casimir relations), forces that depend on time, and continuous state spaces.

## Main definitions
- `affinity`: `∑ a, F a d a i j`
- `IsNearEquilibrium`: the assumptions on the rates
- `forceCurrent`: the stationary current `J a F`
- `onsagerCoefficient`: `L a b = ∂ J a / ∂ F b` at `F = 0`

## Main results
- `stationaryDistribution_zero`: at `F = 0` it is the canonical distribution
- `onsagerCoefficient_eq`: the formula for `L`
- `onsager_reciprocity`: **`L a b = L b a`**
- `sum_onsagerCoefficient_nonneg`: `L` is positive semidefinite
- `eventually_entropyProductionRate_eq`: `σ = ∑ a, F a J a F`
- `isLittleO_entropyProductionRate`: `σ = ∑ a b, F a F b L a b + o(|F|²)`
- `currentVariance_eq_two_mul_onsagerCoefficient`: the fluctuation–dissipation relation
- `uncertainty_relation_saturated`: with one force the uncertainty relation is an equality to
  leading order
- `sum_onsagerCoefficient_le_dissipation`, `tendsto_entropyProductionRate_div_sq`: minimal
  entropy production

## Files
`NearEquilibrium/Onsager.lean` has the assumptions and the Onsager matrix; this file has entropy
production, fluctuations and the principle of minimal entropy production.

## References
- L. Onsager, *Reciprocal relations in irreversible processes. I*, Phys. Rev. **37**, 405 (1931);
  *II*, Phys. Rev. **38**, 2265 (1931)
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
variable {β : ℝ} {E : ι → ℝ} {d : α → ι → ι → ℝ} {r : (α → ℝ) → ι → ι → ℝ}
section Equilibrium

variable [Nonempty ι] (h : IsNearEquilibrium β E d r)
include h

/-! ### Entropy production -/

/-- **The entropy production rate is the sum of the currents times the forces**, exactly. -/
theorem IsNearEquilibrium.eventually_entropyProductionRate_eq :
    ∀ᶠ F in 𝓝 0, entropyProductionRate (r F) (stationaryDistribution (r F))
      = ∑ a, F a * forceCurrent r d a F := by
  filter_upwards [h.rate, h.reversible, h.detailedBalance,
    eventually_isIrreducible (s := r) (fun i j hij => (h.differentiable i j hij).continuousAt)
      h.irreducible] with F hr hrev hdb hirr
  set π := stationaryDistribution (r F) with hπ
  have hst : IsStationaryDistribution (r F) π := isStationaryDistribution_stationaryDistribution hr
  have hpos := pos_of_stationary hr hirr (isDistribution_stationaryDistribution hr) hst
  have h1 : ∑ i, ∑ j, current (r F) π i j * (β * E i - β * E j) = 0 := by
    rw [sum_current_mul_sub (r F) π fun i => β * E i,
      Finset.sum_eq_zero fun i _ => by rw [hst i, zero_mul], mul_zero]
  have h2 : ∑ i, ∑ j, current (r F) π i j * affinity d F i j
      = 2 * ∑ a, F a * forceCurrent r d a F := by
    have e : ∀ a, 2 * (F a * forceCurrent r d a F)
        = ∑ i, ∑ j, current (r F) π i j * (F a * d a i j) := fun a => by
      have e' : 2 * (F a * forceCurrent r d a F)
          = F a * ∑ i, ∑ j, current (r F) π i j * d a i j := by
        rw [forceCurrent, meanCurrent, ← hπ]
        ring
      rw [e', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.mul_sum]
    simp only [e, affinity, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  have h3 : ∑ i, masterRHS (r F) π i * Real.log (π i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hst i, zero_mul]
  rw [entropyProductionRate_eq hr hrev hdb hpos, h3, neg_zero, zero_add, one_mul, heatRate]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, zero_add, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-- The currents are linear in the forces to first order. -/
theorem IsNearEquilibrium.isLittleO_forceCurrent [DecidableEq α] (a : α) :
    (fun F => forceCurrent r d a F - ∑ b, F b * onsagerCoefficient r d a b)
      =o[𝓝 0] fun F => F := by
  have hd := (h.differentiableAt_forceCurrent a).hasFDerivAt.isLittleO
  simp only [h.forceCurrent_zero, sub_zero] at hd
  refine hd.congr_left fun F => ?_
  have e : F = ∑ b, F b • (Pi.single b 1 : α → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single F]
    exact Finset.sum_congr rfl fun b _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => arg 2; arg 2; rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, onsagerCoefficient]

/-- **The entropy production near equilibrium**: `σ = ∑ a b, F a F b L a b + o(|F|²)`. -/
theorem IsNearEquilibrium.isLittleO_entropyProductionRate [DecidableEq α] :
    (fun F => entropyProductionRate (r F) (stationaryDistribution (r F))
        - ∑ a, ∑ b, F a * F b * onsagerCoefficient r d a b)
      =o[𝓝 0] fun F => ‖F‖ ^ 2 := by
  have h1 : ∀ a, (fun F => F a * (forceCurrent r d a F - ∑ b, F b * onsagerCoefficient r d a b))
      =o[𝓝 0] fun F => ‖F‖ ^ 2 := fun a => by
    have h2 : (fun F : α → ℝ => F a) =O[𝓝 0] fun F => ‖F‖ :=
      IsBigO.of_norm_le fun F => norm_le_pi_norm F a
    have h3 := h2.mul_isLittleO (h.isLittleO_forceCurrent a).norm_right
    exact h3.congr_right fun F => (sq _).symm
  have h4 := IsLittleO.sum (s := Finset.univ) fun a _ => h1 a
  refine h4.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.eventually_entropyProductionRate_eq] with F hF
  rw [hF, Finset.sum_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-! ### Fluctuations -/

/-- **Fluctuation–dissipation**: in equilibrium the variance of the counter `a` grows at the rate
`2 L a a`. -/
theorem IsNearEquilibrium.currentVariance_eq_two_mul_onsagerCoefficient [DecidableEq α]
    {f : α → ι → ℝ} (hf : ∀ a, IsPoissonSolution (r 0) (d a) (canonical E β) (f a)) (a : α) :
    currentVariance (r 0) (canonical E β) (d a) (f a) = 2 * onsagerCoefficient r d a a := by
  rw [h.onsagerCoefficient_eq hf, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  simp only [currentVariance, sq]

/-- **The uncertainty relation is saturated near equilibrium.** With the single force `a` of
strength `s`, the variance rate `V` of the counter, the entropy production `σ` and the current `c`
satisfy `V σ = 2 c² + o(s²)`. -/
theorem IsNearEquilibrium.uncertainty_relation_saturated [DecidableEq α] (a : α) :
    ∃ V : (α → ℝ) → ℝ,
      (∀ᶠ F in 𝓝 0, Tendsto (fun t => accumulatedVariance
          (currentMoment (r F) (d a) (stationaryDistribution (r F)) 1)
          (currentMoment (r F) (d a) (stationaryDistribution (r F)) 2) t / t)
        atTop (𝓝 (V F))) ∧
      (fun s : ℝ => V (Pi.single a s)
          * entropyProductionRate (r (Pi.single a s))
            (stationaryDistribution (r (Pi.single a s)))
          - 2 * forceCurrent r d a (Pi.single a s) ^ 2) =o[𝓝 0] fun s => s ^ 2 := by
  obtain ⟨f, hfd, hf⟩ := exists_differentiableAt_isPoissonSolution h.differentiable h.rate
    h.irreducible (h.antisymm a)
  set V : (α → ℝ) → ℝ := fun F =>
    currentVariance (r F) (stationaryDistribution (r F)) (d a) (f F) with hV
  refine ⟨V, ?_, ?_⟩
  · filter_upwards [h.rate, hf] with F hr hfF
    have hst := isStationaryDistribution_stationaryDistribution hr
    exact tendsto_variance_div hr (isDistribution_stationaryDistribution hr) hst
      (h.antisymm a) hfF (isCurrentMoments_currentMoment hst _)
  -- the variance rate is continuous and equals `2 L a a` without forces
  have hV0 : V 0 = 2 * onsagerCoefficient r d a a := by
    obtain ⟨g, hg⟩ := h.exists_isPoissonSolution
    have hf0 := hf.self_of_nhds
    rw [h.stationaryDistribution_zero] at hf0
    have hg' : ∀ b, IsPoissonSolution (r 0) (d b) (canonical E β) (Function.update g a (f 0) b) :=
      fun b => by
        by_cases hb : b = a
        · subst hb
          simpa using hf0
        · rw [Function.update_of_ne hb]
          exact hg b
    have := h.currentVariance_eq_two_mul_onsagerCoefficient hg' a
    rwa [Function.update_self, ← h.stationaryDistribution_zero] at this
  have hVc : ContinuousAt V 0 := by
    have hq := differentiableAt_pi.mp h.differentiableAt_stationaryDistribution
    have hfc := differentiableAt_pi.mp hfd
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine ContinuousAt.mul ?_ (((continuousAt_const.add (hfc j).continuousAt).sub
      (hfc i).continuousAt).pow 2)
    unfold flux
    split_ifs with hij
    exacts [continuousAt_const,
      (hq i).continuousAt.mul (h.differentiable i j hij).continuousAt]
  have hline : Tendsto (fun s : ℝ => (Pi.single a s : α → ℝ)) (𝓝 0) (𝓝 0) := by
    have := (continuous_single (A := fun _ : α => ℝ) a).tendsto 0
    rwa [Pi.single_zero] at this
  set L := onsagerCoefficient r d a a with hL
  set c : ℝ → ℝ := fun s => forceCurrent r d a (Pi.single a s) with hc
  have hsum : ∀ (s : ℝ) (x : α → ℝ), ∑ b, (Pi.single a s : α → ℝ) b * x b = s * x a := by
    intro s x
    simp [Pi.single_apply, ite_mul]
  have hco : (fun s => c s - s * L) =o[𝓝 0] fun s => s := by
    have h1 := (h.isLittleO_forceCurrent a).comp_tendsto hline
    refine (h1.congr_left fun s => ?_).trans_isBigO (isBigO_of_le _ fun s => ?_)
    · rw [Function.comp_apply, hsum]
    · rw [Function.comp_apply, Pi.norm_single]
  have hcO : c =O[𝓝 0] fun s => s := by
    have h1 := hco.isBigO.add ((isBigO_refl (fun s : ℝ => s) (𝓝 0)).const_mul_left L)
    exact h1.congr_left fun s => by ring
  have hVo : (fun s => V (Pi.single a s) - 2 * L) =o[𝓝 0] fun _ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    have h1 := (hVc.tendsto.comp hline).sub_const (2 * L)
    rwa [hV0, sub_self] at h1
  have herr : (fun s => V (Pi.single a s) * s - 2 * c s) =o[𝓝 0] fun s => s := by
    have h1 := hVo.mul_isBigO (isBigO_refl (fun s : ℝ => s) (𝓝 0))
    simp only [one_mul] at h1
    exact (h1.sub (hco.const_mul_left 2)).congr_left fun s => by ring
  have h1 := hcO.mul_isLittleO herr
  refine h1.congr' ?_ (Eventually.of_forall fun s => (sq s).symm)
  filter_upwards [hline.eventually h.eventually_entropyProductionRate_eq] with s hs
  rw [hs, hsum]
  simp only [hc]
  ring

/-! ### Minimal entropy production -/

/-- **Prigogine's principle for the leading order**: the quadratic form
`½ ∑ π r (∑ a, F a d a + g j - g i)²` is at least `∑ a b, F a F b L a b`. -/
theorem IsNearEquilibrium.sum_onsagerCoefficient_le_dissipation [DecidableEq α] (F : α → ℝ)
    (g : ι → ℝ) :
    ∑ a, ∑ b, F a * F b * onsagerCoefficient r d a b
      ≤ (∑ i, ∑ j, flux (r 0) (canonical E β) i j * (affinity d F i j + g j - g i) ^ 2) / 2 := by
  obtain ⟨f, hf⟩ := h.exists_isPoissonSolution
  set p : ι → ℝ := fun i => ∑ a, F a * f a i with hp
  have hpP := isPoissonSolution_affinity h.antisymm hf F
  have horth := sum_flux_mul_sub_mul h (affinity_swap h.antisymm F) hpP fun i => g i - p i
  rw [sum_onsagerCoefficient_eq h hf]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have e : ∑ i, ∑ j, flux (r 0) (canonical E β) i j * (affinity d F i j + g j - g i) ^ 2
      = (∑ i, ∑ j, flux (r 0) (canonical E β) i j * (affinity d F i j + p j - p i) ^ 2)
        + 2 * (∑ i, ∑ j, flux (r 0) (canonical E β) i j
          * ((g j - p j - (g i - p i)) * (affinity d F i j + p j - p i)))
        + ∑ i, ∑ j, flux (r 0) (canonical E β) i j * (g j - p j - (g i - p i)) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (flux_zero_nonneg h i j) (sq_nonneg _))

/-- The quadratic form is the leading order of the entropy production of the distribution
`π (1 - ε g)` under the forces `ε F`. -/
theorem IsNearEquilibrium.tendsto_entropyProductionRate_div_sq (F : α → ℝ) (g : ι → ℝ) :
    Tendsto (fun ε : ℝ => entropyProductionRate (r (ε • F))
        (fun i => canonical E β i * (1 - ε * g i)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((∑ i, ∑ j, flux (r 0) (canonical E β) i j
        * (affinity d F i j + g j - g i) ^ 2) / 2)) := by
  set π := canonical E β with hπ
  set p : ℝ → ι → ℝ := fun ε i => π i * (1 - ε * g i) with hp
  set l : ℝ → ι → ι → ℝ := fun ε i j =>
    Real.log (1 - ε * g i) - Real.log (1 - ε * g j) + ε * affinity d F i j with hl
  have hline : Tendsto (fun ε : ℝ => ε • F) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => ε • F := by fun_prop
    simpa using h1.tendsto 0
  have hpos : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 0 < 1 - ε * g i := eventually_all.mpr fun i => by
    have h1 : ContinuousAt (fun ε : ℝ => 1 - ε * g i) 0 := by fun_prop
    exact h1.eventually_const_lt (by simp)
  -- the logarithm of the flux ratio
  have hlog : ∀ᶠ ε in 𝓝 (0 : ℝ), entropyProductionRate (r (ε • F)) (p ε)
      = (∑ i, ∑ j, current (r (ε • F)) (p ε) i j * l ε i j) / 2 := by
    filter_upwards [hpos, hline.eventually h.rate, hline.eventually h.reversible,
      hline.eventually h.detailedBalance] with ε hε hr hrev hdb
    unfold entropyProductionRate
    refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    by_cases hij : i = j
    · simp [current, hij]
    have ei : flux (r (ε • F)) (p ε) i j = p ε i * r (ε • F) i j := ite_eq_right hij
    have ej : flux (r (ε • F)) (p ε) j i = p ε j * r (ε • F) j i := ite_eq_right (Ne.symm hij)
    rcases (hr i j hij).eq_or_lt with h0 | h0
    · have h1 : r (ε • F) j i = 0 := le_antisymm
        (not_lt.mp fun h' => ((hrev j i (Ne.symm hij)).mp h').ne h0) (hr j i (Ne.symm hij))
      have : current (r (ε • F)) (p ε) i j = 0 := by
        rw [current, ei, ej, ← h0, h1, mul_zero, mul_zero, sub_self]
      rw [this, zero_mul, zero_mul]
    have h1 := (hrev i j hij).mp h0
    have hpi : 0 < p ε i := mul_pos (canonical_pos E β i) (hε i)
    have hpj : 0 < p ε j := mul_pos (canonical_pos E β j) (hε j)
    congr 1
    have haff : affinity d (ε • F) i j = ε * affinity d F i j := by
      simp only [affinity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hd := hdb i j hij h0
    rw [one_mul, haff, Real.log_div h0.ne' h1.ne'] at hd
    rw [ei, ej, Real.log_div (mul_pos hpi h0).ne' (mul_pos hpj h1).ne',
      Real.log_mul hpi.ne' h0.ne', Real.log_mul hpj.ne' h1.ne']
    simp only [hp, hl, hπ]
    rw [Real.log_mul (canonical_pos E β i).ne' (hε i).ne',
      Real.log_mul (canonical_pos E β j).ne' (hε j).ne', log_canonical, log_canonical]
    linear_combination hd
  -- the derivatives of the two factors at `ε = 0`
  have hlder : ∀ i j, HasDerivAt (fun ε => l ε i j) (affinity d F i j + g j - g i) 0 := by
    intro i j
    have h1 : ∀ k, HasDerivAt (fun ε : ℝ => Real.log (1 - ε * g k)) (-g k) 0 := fun k => by
      have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (g k)).const_sub 1).log (by simp)
      simpa using h2
    have h3 := ((h1 i).sub (h1 j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (affinity d F i j))
    exact h3.congr_deriv (by ring)
  have hcder : ∀ i j, HasDerivAt (fun ε => current (r (ε • F)) (p ε) i j)
      (flux (r 0) π i j * (affinity d F i j + g j - g i)) 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [current, flux] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hrd : ∀ a b, a ≠ b → HasDerivAt (fun ε : ℝ => r (ε • F) a b)
        (fderiv ℝ (fun F => r F a b) 0 F) 0 := fun a b hab => by
      have h1 : HasDerivAt (fun ε : ℝ => ε • F) F 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const F
      have h2 := (h.differentiable a b hab).hasFDerivAt
      rw [show (0 : α → ℝ) = (0 : ℝ) • F from (zero_smul ℝ F).symm] at h2
      have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
      rwa [zero_smul] at h3
    have hpd : ∀ k, HasDerivAt (fun ε => p ε k) (π k * -g k) 0 := fun k => by
      have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (g k)).const_sub 1).const_mul (π k)
      exact h1.congr_deriv (by ring)
    have h1 := ((hpd i).mul (hrd i j hij)).sub ((hpd j).mul (hrd j i (Ne.symm hij)))
    have e : (fun ε => current (r (ε • F)) (p ε) i j)
        = fun ε => p ε i * r (ε • F) i j - p ε j * r (ε • F) j i := by
      funext ε
      rw [current, flux, flux, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    rw [e]
    refine h1.congr_deriv ?_
    have hd := deriv_rates h F hij
    have hsymm := h.flux_zero_symm i j
    unfold flux at hsymm hd ⊢
    rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), ← hπ] at hsymm
    rw [ite_eq_right hij, ← hπ] at hd
    rw [ite_eq_right hij]
    simp only [hp, zero_smul, zero_mul, sub_zero, mul_one]
    linear_combination hd - g j * hsymm
  have hslope : ∀ u : ℝ → ℝ, ∀ u' : ℝ, u 0 = 0 → HasDerivAt u u' 0 →
      Tendsto (fun ε => u ε / ε) (𝓝[≠] 0) (𝓝 u') := fun u u' h0 hu => by
    refine hu.tendsto_slope_zero.congr fun ε => ?_
    rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hterm : ∀ i j, Tendsto (fun ε => current (r (ε • F)) (p ε) i j / ε * (l ε i j / ε))
      (𝓝[≠] 0) (𝓝 (flux (r 0) π i j * (affinity d F i j + g j - g i)
        * (affinity d F i j + g j - g i))) := fun i j => by
    refine (hslope _ _ ?_ (hcder i j)).mul (hslope _ _ ?_ (hlder i j))
    · have e : p 0 = π := funext fun k => by simp [hp]
      rw [zero_smul, e]
      exact h.current_zero i j
    · simp [hl]
  have hlim := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hterm i j).div_const 2
  have e : (∑ i, ∑ j, flux (r 0) π i j * (affinity d F i j + g j - g i)
        * (affinity d F i j + g j - g i))
      = ∑ i, ∑ j, flux (r 0) π i j * (affinity d F i j + g j - g i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hlog] with ε hε
  rw [hε, div_right_comm]
  refine congrArg (· / 2) ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

end Equilibrium

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
