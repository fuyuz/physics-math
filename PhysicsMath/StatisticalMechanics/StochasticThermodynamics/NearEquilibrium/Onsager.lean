module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# The Onsager matrix

The assumptions near equilibrium (`IsNearEquilibrium`), the equilibrium state, the derivative of
the stationary currents in the forces, and the symmetry and positivity of the Onsager matrix. The
setting and the assumptions are described in `NearEquilibrium.lean`.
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
theorem deriv_rates (v : α → ℝ) {i j : ι} (hij : i ≠ j) :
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
theorem sum_flux_mul_sub_mul {c : ι → ι → ℝ} (hc : ∀ i j, c j i = -c i j)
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
  have e : ∀ i j, w i j * ((g j - g i) * (c i j + f j - f i))
      = w i j * (g j * x i j) - w i j * (g i * x i j) := fun i j => by
    simp only [hx]
    ring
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
theorem isPoissonSolution_affinity {s : ι → ι → ℝ} {π : ι → ℝ} {f : α → ι → ℝ}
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
theorem sum_onsagerCoefficient_eq [DecidableEq α] {f : α → ι → ℝ}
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
theorem flux_zero_nonneg (h : IsNearEquilibrium β E d r) (i j : ι) :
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

end Equilibrium

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
