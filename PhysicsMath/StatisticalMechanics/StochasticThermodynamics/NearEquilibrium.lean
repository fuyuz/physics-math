module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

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
for the stationary distribution (to first order in `ε`). The entropy production itself need not be
minimal in the stationary state.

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

/-- The affinity `∑ a, F a d a i j` of the jump `i → j` under the forces `F`. -/
def affinity (d : α → ι → ι → ℝ) (F : α → ℝ) (i j : ι) : ℝ := ∑ a, F a * d a i j

/-- **Rates near equilibrium**: they depend on the forces `F`, satisfy local detailed balance with
the energy `E` and the work of the forces, and are irreducible without forces. -/
structure IsNearEquilibrium (β : ℝ) (E : ι → ℝ) (d : α → ι → ι → ℝ)
    (r : (α → ℝ) → ι → ι → ℝ) : Prop where
  /-- The counter of a jump is the negative of that of the reverse jump. -/
  antisymm : ∀ a i j, d a j i = -d a i j
  /-- The rates are differentiable in the forces at `F = 0`. -/
  differentiable : ∀ i j, i ≠ j → DifferentiableAt ℝ (fun F => r F i j) 0
  /-- The rates are nonnegative for small forces. -/
  rate : ∀ᶠ F in 𝓝 0, IsRateMatrix (r F)
  /-- Every possible jump can be reversed. -/
  reversible : ∀ᶠ F in 𝓝 0, IsReversible (r F)
  /-- Without forces every microstate can be reached from every other one. -/
  irreducible : IsIrreducible (r 0)
  /-- `log (r i j / r j i) = β (E i - E j) + ∑ a, F a d a i j`. -/
  detailedBalance : ∀ᶠ F in 𝓝 0,
    IsLocalDetailedBalance 1 (fun i => β * E i) (affinity d F) (r F)

/-- The stationary current of the counter `a` under the forces `F`. -/
noncomputable def forceCurrent (r : (α → ℝ) → ι → ι → ℝ) (d : α → ι → ι → ℝ) (a : α)
    (F : α → ℝ) : ℝ :=
  meanCurrent (r F) (stationaryDistribution (r F)) (d a)

/-- **The Onsager coefficient** `L a b = ∂ J a / ∂ F b` at `F = 0`. -/
noncomputable def onsagerCoefficient [DecidableEq α] (r : (α → ℝ) → ι → ι → ℝ)
    (d : α → ι → ι → ℝ) (a b : α) : ℝ :=
  fderiv ℝ (forceCurrent r d a) 0 (Pi.single b 1)

variable {β : ℝ} {E : ι → ℝ} {d : α → ι → ι → ℝ} {r : (α → ℝ) → ι → ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem affinity_swap (h : ∀ a i j, d a j i = -d a i j) (F : α → ℝ) (i j : ι) :
    affinity d F j i = -affinity d F i j := by
  simp only [affinity, h _ i j, mul_neg, Finset.sum_neg_distrib]

/-! ### Equilibrium -/

section Equilibrium

variable [Nonempty ι] (h : IsNearEquilibrium β E d r)
include h

omit [Nonempty ι] in
/-- Without forces the canonical distribution satisfies detailed balance. -/
theorem IsNearEquilibrium.flux_zero_symm (i j : ι) :
    flux (r 0) (canonical E β) i j = flux (r 0) (canonical E β) j i := by
  by_cases hij : i = j
  · rw [hij]
  have hr := h.rate.self_of_nhds
  have hrev := h.reversible.self_of_nhds
  unfold flux
  rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  rcases (hr i j hij).eq_or_lt with h0 | h0
  · have h1 : r 0 j i = 0 := le_antisymm
      (not_lt.mp fun h' => ((hrev j i (Ne.symm hij)).mp h').ne h0) (hr j i (Ne.symm hij))
    rw [← h0, h1, mul_zero, mul_zero]
  have h1 := (hrev i j hij).mp h0
  have hdb := h.detailedBalance.self_of_nhds i j hij h0
  have e : r 0 i j = r 0 j i * Real.exp (β * E i - β * E j) := by
    have h2 : affinity d 0 i j = 0 := by simp [affinity]
    rw [h2, add_zero, one_mul] at hdb
    rw [← hdb, Real.exp_log (div_pos h0 h1), mul_div_cancel₀ _ h1.ne']
  have e' : Real.exp (-β * E i) * Real.exp (β * E i - β * E j) = Real.exp (-β * E j) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [canonical, canonical, e, ← e']
  ring

omit [Nonempty ι] in
/-- Without forces the canonical distribution is stationary. -/
theorem IsNearEquilibrium.isStationaryDistribution_canonical :
    IsStationaryDistribution (r 0) (canonical E β) := fun i =>
  Finset.sum_eq_zero fun j _ => by rw [h.flux_zero_symm, sub_self]

/-- **Without forces the stationary distribution is the canonical one.** -/
theorem IsNearEquilibrium.stationaryDistribution_zero :
    stationaryDistribution (r 0) = canonical E β :=
  (eq_stationaryDistribution h.rate.self_of_nhds h.irreducible (isDistribution_canonical E β)
    h.isStationaryDistribution_canonical).symm

omit [Nonempty ι] in
/-- Without forces no current flows. -/
theorem IsNearEquilibrium.current_zero (i j : ι) :
    current (r 0) (canonical E β) i j = 0 := by
  rw [current, h.flux_zero_symm, sub_self]

omit [Nonempty ι] in
/-- Without forces the mean of every antisymmetric counter vanishes. -/
theorem IsNearEquilibrium.meanCurrent_zero (c : ι → ι → ℝ) :
    meanCurrent (r 0) (canonical E β) c = 0 := by
  simp [meanCurrent, h.current_zero]

theorem IsNearEquilibrium.forceCurrent_zero (a : α) : forceCurrent r d a 0 = 0 := by
  rw [forceCurrent, h.stationaryDistribution_zero, h.meanCurrent_zero]

/-! ### The derivative of the currents -/

theorem IsNearEquilibrium.differentiableAt_stationaryDistribution :
    DifferentiableAt ℝ (fun F => stationaryDistribution (r F)) 0 :=
  StochasticThermodynamics.differentiableAt_stationaryDistribution h.differentiable h.rate
    h.irreducible

omit [Nonempty ι] in
/-- The derivatives of the rates keep detailed balance:
`π i r' i j - π j r' j i = π i r i j (∑ a, v a d a i j)`. -/
private theorem deriv_rates (v : α → ℝ) {i j : ι} (hij : i ≠ j) :
    canonical E β i * fderiv ℝ (fun F => r F i j) 0 v
        - canonical E β j * fderiv ℝ (fun F => r F j i) 0 v
      = flux (r 0) (canonical E β) i j * affinity d v i j := by
  have hr := h.rate.self_of_nhds
  have hrev := h.reversible.self_of_nhds
  have hsymm := h.flux_zero_symm i j
  unfold flux at hsymm ⊢
  rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)] at hsymm
  rw [ite_eq_right hij]
  rcases (hr i j hij).eq_or_lt with h0 | h0
  · have h1 : r 0 j i = 0 := le_antisymm
      (not_lt.mp fun h' => ((hrev j i (Ne.symm hij)).mp h').ne h0) (hr j i (Ne.symm hij))
    have hmin : ∀ a b, a ≠ b → r 0 a b = 0 → fderiv ℝ (fun F => r F a b) 0 = 0 :=
      fun a b hab h2 => IsLocalMin.fderiv_eq_zero <| h.rate.mono fun F hF => by
        dsimp only
        rw [h2]
        exact hF a b hab
    rw [hmin i j hij h0.symm, hmin j i (Ne.symm hij) h1, ← h0]
    simp
  have h1 := (hrev i j hij).mp h0
  have hd1 := ((h.differentiable i j hij).hasFDerivAt).log h0.ne'
  have hd2 := ((h.differentiable j i (Ne.symm hij)).hasFDerivAt).log h1.ne'
  set A : (α → ℝ) →L[ℝ] ℝ := ∑ a, d a i j • ContinuousLinearMap.proj (R := ℝ) a with hA
  have hAv : ∀ F, A F = affinity d F i j := fun F => by
    simp [hA, affinity, mul_comm]
  have hlog : (fun F => Real.log (r F i j) - Real.log (r F j i))
      =ᶠ[𝓝 0] fun F => (β * E i - β * E j) + A F := by
    have p1 := (h.differentiable i j hij).continuousAt.eventually_const_lt h0
    have p2 := (h.differentiable j i (Ne.symm hij)).continuousAt.eventually_const_lt h1
    filter_upwards [h.detailedBalance, p1, p2] with F hF q1 q2
    rw [← Real.log_div q1.ne' q2.ne', hF i j hij q1, one_mul, hAv]
  have hu := ((hd1.sub hd2).congr_of_eventuallyEq hlog.symm).unique
    (A.hasFDerivAt.const_add (β * E i - β * E j))
  have hv := DFunLike.congr_fun hu v
  simp only [sub_apply, smul_apply, smul_eq_mul, hAv] at hv
  have hne1 := h0.ne'
  have hne2 := h1.ne'
  have e : canonical E β j = canonical E β i * r 0 i j / r 0 j i := by
    rw [eq_div_iff hne2, hsymm]
  rw [← hv, e]
  field_simp

/-- The response of the stationary distribution to the forces `v`, as a function `g` with
`π (1 - ε g)` to first order. -/
private noncomputable def response (β : ℝ) (E : ι → ℝ) (r : (α → ℝ) → ι → ι → ℝ)
    (v : α → ℝ) (i : ι) : ℝ :=
  -(fderiv ℝ (fun F => stationaryDistribution (r F) i) 0 v / canonical E β i)

private theorem hasFDerivAt_current (i j : ι) :
    ∃ D : (α → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun F => current (r F) (stationaryDistribution (r F)) i j) D 0 ∧
      ∀ v, D v = flux (r 0) (canonical E β) i j
        * (affinity d v i j + response β E r v j - response β E r v i) := by
  by_cases hij : i = j
  · refine ⟨0, ?_, fun v => ?_⟩
    · subst hij
      simpa only [current, sub_self] using hasFDerivAt_const (0 : ℝ) (0 : α → ℝ)
    · simp [flux, hij]
  have hq := differentiableAt_pi.mp h.differentiableAt_stationaryDistribution
  have h1 := (hq i).hasFDerivAt.mul (h.differentiable i j hij).hasFDerivAt
  have h2 := (hq j).hasFDerivAt.mul (h.differentiable j i (Ne.symm hij)).hasFDerivAt
  have e : (fun F => current (r F) (stationaryDistribution (r F)) i j)
      = fun F => stationaryDistribution (r F) i * r F i j
        - stationaryDistribution (r F) j * r F j i := by
    funext F
    rw [current, flux, flux, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  rw [e]
  refine ⟨_, h1.sub h2, fun v => ?_⟩
  have hd := deriv_rates h v hij
  have hsymm := h.flux_zero_symm i j
  unfold flux at hsymm hd ⊢
  rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)] at hsymm
  rw [ite_eq_right hij] at hd ⊢
  have hi := (canonical_pos E β i).ne'
  have hj := (canonical_pos E β j).ne'
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, h.stationaryDistribution_zero,
    response]
  have e2 : r 0 j i = canonical E β i * r 0 i j / canonical E β j := by
    rw [eq_div_iff hj, mul_comm, ← hsymm]
  rw [e2]
  linear_combination (norm := (field_simp; ring)) hd

/-- The response to the forces `v` solves the Poisson equation of the counter with the increments
`affinity d v`. -/
private theorem isPoissonSolution_response (v : α → ℝ) :
    IsPoissonSolution (r 0) (affinity d v) (canonical E β) (response β E r v) := by
  intro i
  have h0 : ∑ j, flux (r 0) (canonical E β) j i
      * (affinity d v j i + response β E r v i - response β E r v j) = 0 := by
    choose D hD hDv using fun j => hasFDerivAt_current h j i
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hD j
    have hzero : (fun F => ∑ j, current (r F) (stationaryDistribution (r F)) j i)
        =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [h.rate] with F hF
      rw [← masterRHS_eq_sum_current]
      exact isStationaryDistribution_stationaryDistribution hF i
    have hu := (hsum.congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const (0 : ℝ) 0)
    have := DFunLike.congr_fun hu v
    simpa only [_root_.sum_apply, hDv, zero_apply] using this
  have h1 : ∑ j, flux (r 0) (canonical E β) j i
        * (affinity d v j i + response β E r v i - response β E r v j)
      = -(canonical E β i * ∑ j, (if i = j then 0 else r 0 i j)
        * (affinity d v i j + response β E r v j - response β E r v i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h.flux_zero_symm i j, affinity_swap h.antisymm v i j, flux]
    split_ifs <;> ring
  rw [h.meanCurrent_zero]
  rw [h1, neg_eq_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (canonical_pos E β i).ne'

private theorem hasFDerivAt_forceCurrent (a : α) :
    ∃ D : (α → ℝ) →L[ℝ] ℝ, HasFDerivAt (forceCurrent r d a) D 0 ∧
      ∀ v, D v = (∑ i, ∑ j, flux (r 0) (canonical E β) i j
        * (affinity d v i j + response β E r v j - response β E r v i) * d a i j) / 2 := by
  choose D hD hDv using fun i j => hasFDerivAt_current h i j
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hD i j).mul_const (d a i j)
  have e : forceCurrent r d a = fun F =>
      (∑ i, ∑ j, current (r F) (stationaryDistribution (r F)) i j * d a i j) * (2 : ℝ)⁻¹ := by
    funext F
    rw [forceCurrent, meanCurrent, div_eq_mul_inv]
  rw [e]
  refine ⟨_, hsum.mul_const _, fun v => ?_⟩
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul, hDv]
  rw [inv_mul_eq_div]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- The stationary currents are differentiable in the forces at `F = 0`. -/
theorem IsNearEquilibrium.differentiableAt_forceCurrent (a : α) :
    DifferentiableAt ℝ (forceCurrent r d a) 0 :=
  let ⟨_, hD, _⟩ := hasFDerivAt_forceCurrent h a
  hD.differentiableAt

/-! ### The Onsager matrix -/

omit [Nonempty ι] in
/-- In equilibrium the increments `d i j + f j - f i` of a solution `f` of the Poisson equation are
orthogonal to all differences of functions of the microstate. -/
private theorem sum_flux_mul_sub_mul {c : ι → ι → ℝ} (hc : ∀ i j, c j i = -c i j)
    {f : ι → ℝ} (hf : IsPoissonSolution (r 0) c (canonical E β) f) (g : ι → ℝ) :
    ∑ i, ∑ j, flux (r 0) (canonical E β) i j * ((g j - g i) * (c i j + f j - f i)) = 0 := by
  set w := flux (r 0) (canonical E β) with hw
  set x : ι → ι → ℝ := fun i j => c i j + f j - f i with hx
  have hrow : ∀ i, ∑ j, w i j * x i j = 0 := fun i => by
    have h1 := hf i
    rw [h.meanCurrent_zero] at h1
    have e : ∑ j, w i j * x i j
        = canonical E β i * ∑ j, (if i = j then 0 else r 0 i j) * (c i j + f j - f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hw, hx, flux]
      split_ifs <;> ring
    rw [e, h1, mul_zero]
  have h1 : ∑ i, ∑ j, w i j * (g i * x i j) = 0 := Finset.sum_eq_zero fun i _ => by
    simp only [mul_left_comm (w i _), ← Finset.mul_sum, hrow, mul_zero]
  have h2 : ∑ i, ∑ j, w i j * (g j * x i j) = -∑ i, ∑ j, w i j * (g i * x i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : w j i = w i j := h.flux_zero_symm j i
    have e2 : x j i = -x i j := by
      simp only [hx, hc i j]
      ring
    rw [e1, e2]
    ring
  have e : ∀ i j, w i j * ((g j - g i) * x i j)
      = w i j * (g j * x i j) - w i j * (g i * x i j) := fun i j => by ring
  change ∑ i, ∑ j, w i j * ((g j - g i) * x i j) = 0
  simp only [e, Finset.sum_sub_distrib]
  rw [h2, h1, neg_zero, sub_zero]

omit [Nonempty ι] in
/-- Solutions of the Poisson equation in equilibrium differ by a constant. -/
private theorem sub_eq_sub_of_isPoissonSolution {c : ι → ι → ℝ} {f g : ι → ℝ}
    (hf : IsPoissonSolution (r 0) c (canonical E β) f)
    (hg : IsPoissonSolution (r 0) c (canonical E β) g) (i j : ι) : f j - f i = g j - g i := by
  have h0 := eq_of_generator_eq_zero h.rate.self_of_nhds h.irreducible (fun k => f k - g k)
    (fun k => by
      have e : ∑ l, (if k = l then 0 else r 0 k l) * (f l - g l - (f k - g k))
          = (∑ l, (if k = l then 0 else r 0 k l) * (c k l + f l - f k))
            - ∑ l, (if k = l then 0 else r 0 k l) * (c k l + g l - g k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, hf k, hg k, sub_self]) i j
  linarith

/-- **The Onsager coefficients** in terms of the solutions of the Poisson equations in
equilibrium: `L a b = ½ ∑ i j, π i r i j (d a i j + f a j - f a i) (d b i j + f b j - f b i)`. -/
theorem IsNearEquilibrium.onsagerCoefficient_eq [DecidableEq α] {f : α → ι → ℝ}
    (hf : ∀ a, IsPoissonSolution (r 0) (d a) (canonical E β) (f a)) (a b : α) :
    onsagerCoefficient r d a b = (∑ i, ∑ j, flux (r 0) (canonical E β) i j
      * ((d a i j + f a j - f a i) * (d b i j + f b j - f b i))) / 2 := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_forceCurrent h a
  have haff : affinity d (Pi.single b 1) = d b := by
    funext i j
    simp [affinity, Pi.single_apply]
  set g := response β E r (Pi.single b 1) with hg
  have hgP : IsPoissonSolution (r 0) (d b) (canonical E β) g :=
    haff ▸ isPoissonSolution_response h (Pi.single b 1)
  have hsub := sub_eq_sub_of_isPoissonSolution h hgP (hf b)
  have horth := sum_flux_mul_sub_mul h (h.antisymm b) (hf b) (f a)
  rw [onsagerCoefficient, hD.fderiv, hDv, haff, ← hg]
  congr 1
  rw [← add_zero (∑ i, ∑ j, _), ← horth, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_assoc, hsub i j]
  ring

/-- The Poisson equations of all counters have solutions in equilibrium. -/
theorem IsNearEquilibrium.exists_isPoissonSolution :
    ∃ f : α → ι → ℝ, ∀ a, IsPoissonSolution (r 0) (d a) (canonical E β) (f a) := by
  choose f hf using fun a => StochasticThermodynamics.exists_isPoissonSolution (d := d a)
    h.rate.self_of_nhds h.irreducible (isDistribution_canonical E β)
    h.isStationaryDistribution_canonical (h.antisymm a)
  exact ⟨f, hf⟩

/-- **Onsager's reciprocal relations**: `L a b = L b a`. The current driven by the force `b` in the
counter `a` equals the current driven by the force `a` in the counter `b`. -/
theorem IsNearEquilibrium.onsager_reciprocity [DecidableEq α] (a b : α) :
    onsagerCoefficient r d a b = onsagerCoefficient r d b a := by
  obtain ⟨f, hf⟩ := h.exists_isPoissonSolution
  rw [h.onsagerCoefficient_eq hf, h.onsagerCoefficient_eq hf]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

omit [Nonempty ι] h in
/-- A combination of solutions of Poisson equations solves the Poisson equation of the combined
counter. -/
private theorem isPoissonSolution_affinity {s : ι → ι → ℝ} {π : ι → ℝ} {f : α → ι → ℝ}
    (hanti : ∀ a i j, d a j i = -d a i j) (hf : ∀ a, IsPoissonSolution s (d a) π (f a))
    (F : α → ℝ) : IsPoissonSolution s (affinity d F) π fun i => ∑ a, F a * f a i := by
  intro i
  have hc : meanCurrent s π (affinity d F) = ∑ a, F a * meanCurrent s π (d a) := by
    rw [meanCurrent_eq (affinity_swap hanti F)]
    simp only [fun a => meanCurrent_eq (r := s) (π := π) (hanti a), affinity, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hc]
  simp only [fun a => (hf a i).symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : affinity d F i j + (∑ a, F a * f a j) - ∑ a, F a * f a i
      = ∑ a, F a * (d a i j + f a j - f a i) := by
    simp only [affinity, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `∑ a b, F a F b L a b` is a sum of squares. -/
private theorem sum_onsagerCoefficient_eq [DecidableEq α] {f : α → ι → ℝ}
    (hf : ∀ a, IsPoissonSolution (r 0) (d a) (canonical E β) (f a)) (F : α → ℝ) :
    ∑ a, ∑ b, F a * F b * onsagerCoefficient r d a b
      = (∑ i, ∑ j, flux (r 0) (canonical E β) i j
        * (affinity d F i j + (∑ a, F a * f a j) - ∑ a, F a * f a i) ^ 2) / 2 := by
  set x : α → ι → ι → ℝ := fun a i j => d a i j + f a j - f a i with hx
  have e : ∀ i j, affinity d F i j + (∑ a, F a * f a j) - ∑ a, F a * f a i
      = ∑ a, F a * x a i j := fun i j => by
    simp only [hx, affinity, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs : ∀ i j, flux (r 0) (canonical E β) i j * (∑ a, F a * x a i j) ^ 2
      = ∑ a, ∑ b, F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j)) :=
    fun i j => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e, hs, h.onsagerCoefficient_eq hf, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  refine congrArg (· / 2) ?_
  calc ∑ a, ∑ b, ∑ i, ∑ j,
        F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j))
      = ∑ a, ∑ i, ∑ b, ∑ j,
          F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j,
          F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j)) := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b,
          F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
          F a * F b * (flux (r 0) (canonical E β) i j * (x a i j * x b i j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit h in
private theorem flux_zero_nonneg (h : IsNearEquilibrium β E d r) (i j : ι) :
    0 ≤ flux (r 0) (canonical E β) i j :=
  flux_nonneg h.rate.self_of_nhds (fun k => (canonical_pos E β k).le) i j

/-- **The Onsager matrix is positive semidefinite**: the entropy production near equilibrium is
nonnegative. -/
theorem IsNearEquilibrium.sum_onsagerCoefficient_nonneg [DecidableEq α] (F : α → ℝ) :
    0 ≤ ∑ a, ∑ b, F a * F b * onsagerCoefficient r d a b := by
  obtain ⟨f, hf⟩ := h.exists_isPoissonSolution
  rw [sum_onsagerCoefficient_eq h hf]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) zero_le_two
  exact mul_nonneg (flux_zero_nonneg h i j) (sq_nonneg _)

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
  · filter_upwards [h.rate, hf, eventually_isIrreducible (s := r)
      (fun i j hij => (h.differentiable i j hij).continuousAt) h.irreducible] with F hr hfF hirr
    have hst := isStationaryDistribution_stationaryDistribution hr
    exact tendsto_variance_div hr hirr (isDistribution_stationaryDistribution hr) hst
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
