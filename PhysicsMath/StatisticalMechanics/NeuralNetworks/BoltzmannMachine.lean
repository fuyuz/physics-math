module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import PhysicsMath.Mathematics.LogSumExpConvex
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy
public import PhysicsMath.StatisticalMechanics.NeuralNetworks.Hopfield

/-!
# Boltzmann machines

A network of stochastic neurons in equilibrium is in the state `s` with the probability
`p_w(s) ∝ e^{-β E(s)}`, `E(s) = -∑_{i<j} w_ij s_i s_j`. To make it reproduce a given distribution
`q` of the states of some of the neurons (the **visible** ones), the couplings `w` are changed so as
to lower the relative entropy `D(q ‖ p_w)`. Its derivative is a difference of two correlations,
both of which can be measured at the synapse `ij`: with the visible neurons held to the data, and
in the free network (Ackley, Hinton and Sejnowski).

The results hold for every family of features `f_k` of a finite set of states, with the energy
`-∑_k w_k f_k`; the neurons are the case `f_{ij}(s) = s_i s_j`.

## Physical assumptions
The network is in equilibrium at the inverse temperature `β`, with the canonical distribution of
`StatisticalMechanics.Postulates`; the energy is an input that describes the system. The map `vis`
from states to visible states is surjective.

## Main definitions
- `featureEnergy f w`, `machine β f w`: the energy and the distribution
- `marginal vis p`, `clamped vis p q`: the distribution of the visible state, and the
  distribution of the whole state with the visible neurons held to the data `q`
- `learningError β f vis q w`: `D(q ‖ marginal of p_w)`
- `pairFeature`, `couplingsOfPairs`: the neurons with pair couplings

## Main results
- `hasDerivAt_learningError`: `∂D/∂w_k = -β (⟨f_k⟩_clamped - ⟨f_k⟩_free)`
- `convexOn_learningError`: without hidden neurons `D` is convex
- `isMinOn_learningError_iff`: without hidden neurons, and for `β ≠ 0`, `w` is a minimum exactly if
  all correlations of the network equal those of the data
- `machine_eq_of_isMinOn`: two minima give the same distribution
- `featureEnergy_pairFeature`: the neurons have the Ising energy

## Not covered
That a minimum exists; algorithms of learning and their convergence; convexity with hidden neurons
(it fails).

## References
- D. H. Ackley, G. E. Hinton, T. J. Sejnowski, *A Learning Algorithm for Boltzmann Machines*,
  Cogn. Sci. **9**, 147 (1985), doi 10.1207/s15516709cog0901_7
-/

@[expose] public section

open Real Finset InformationTheory

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics Canonical FluctuationTheorems OrderingDynamics

variable {S T κ : Type*} [Fintype S] [Fintype T] [Fintype κ] [DecidableEq T]

/-- The energy `-∑_k w_k f_k(s)` of the state `s`. -/
def featureEnergy (f : κ → S → ℝ) (w : κ → ℝ) (s : S) : ℝ := -∑ k, w k * f k s

/-- The canonical distribution of the network with the couplings `w`. -/
noncomputable def machine (β : ℝ) (f : κ → S → ℝ) (w : κ → ℝ) : S → ℝ :=
  canonical (featureEnergy f w) β

/-- The distribution of the visible state `vis s`. -/
def marginal (vis : S → T) (p : S → ℝ) (t : T) : ℝ := ∑ s with vis s = t, p s

/-- The distribution with the visible state held to the data: the visible state has the
distribution `q`, and given it, the rest has its distribution under `p`. -/
noncomputable def clamped (vis : S → T) (p : S → ℝ) (q : T → ℝ) (s : S) : ℝ :=
  q (vis s) * p s / marginal vis p (vis s)

/-- The relative entropy of the data `q` to the distribution of the visible state. -/
noncomputable def learningError (β : ℝ) (f : κ → S → ℝ) (vis : S → T) (q : T → ℝ) (w : κ → ℝ) :
    ℝ :=
  relEntropy q (marginal vis (machine β f w))

variable {β : ℝ} {f : κ → S → ℝ} {vis : S → T} {q : T → ℝ} {w w' : κ → ℝ}

omit [Fintype κ] in
/-- Without hidden neurons the distribution of the visible state is that of the state, and the
clamped distribution is the data. -/
theorem marginal_id [DecidableEq S] (p : S → ℝ) : marginal id p = p := by
  funext t
  simp [marginal, sum_filter]

theorem clamped_id [DecidableEq S] {p q : S → ℝ} (hp : ∀ s, p s ≠ 0) : clamped id p q = q := by
  funext s
  rw [clamped, marginal_id, id_eq, mul_div_cancel_right₀ _ (hp s)]

theorem sum_mul_clamped (vis : S → T) (p : S → ℝ) (q : T → ℝ) (g : S → ℝ) :
    ∑ s, clamped vis p q s * g s
      = ∑ t, q t * ((∑ s with vis s = t, p s * g s) / marginal vis p t) := by
  rw [← sum_fiberwise univ vis]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [clamped, (mem_filter.1 hs).2]
  ring

/-- The sum of the Boltzmann factors of the states with the visible state `t`. -/
private noncomputable def fiberSum (β : ℝ) (f : κ → S → ℝ) (vis : S → T) (w : κ → ℝ) (t : T) : ℝ :=
  ∑ s with vis s = t, exp (-β * featureEnergy f w s)

omit [Fintype T] in
private theorem fiberSum_pos (hvis : Function.Surjective vis) (w : κ → ℝ) (t : T) :
    0 < fiberSum β f vis w t := by
  obtain ⟨s, hs⟩ := hvis t
  exact sum_pos (fun _ _ => exp_pos _) ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩

omit [Fintype T] in
private theorem marginal_machine (w : κ → ℝ) (t : T) :
    marginal vis (machine β f w) t
      = fiberSum β f vis w t / partitionFunction (featureEnergy f w) β := by
  rw [marginal, fiberSum, sum_div]
  rfl

private theorem nonempty_of_sum_eq_one {p : S → ℝ} (hp : ∑ s, p s = 1) : Nonempty S :=
  let ⟨s, _⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_ne one_ne_zero)
  ⟨s⟩

private theorem learningError_eq [Nonempty S] (hvis : Function.Surjective vis) (hq : ∑ t, q t = 1)
    (w : κ → ℝ) :
    learningError β f vis q w = (∑ t, q t * log (q t))
      - ∑ t, q t * log (fiberSum β f vis w t) + log (partitionFunction (featureEnergy f w) β) := by
  have h : ∀ t, q t * log (q t / marginal vis (machine β f w) t)
      = q t * log (q t) - q t * log (fiberSum β f vis w t)
        + q t * log (partitionFunction (featureEnergy f w) β) := fun t => by
    rcases eq_or_ne (q t) 0 with h0 | h0
    · simp [h0]
    have hN := fiberSum_pos (β := β) (f := f) hvis w t
    have hZ := partitionFunction_pos (featureEnergy f w) β
    rw [marginal_machine, log_div h0 (div_pos hN hZ).ne', log_div hN.ne' hZ.ne']
    ring
  simp only [learningError, relEntropy, h, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq,
    one_mul]

omit [DecidableEq T] [Fintype T] [Fintype S] in
private theorem hasDerivAt_exp_featureEnergy [DecidableEq κ] (w : κ → ℝ) (k : κ) (s : S) :
    HasDerivAt (fun x => exp (-β * featureEnergy f (Function.update w k x) s))
      (β * (exp (-β * featureEnergy f w s) * f k s)) (w k) := by
  have h : HasDerivAt (fun x => -β * featureEnergy f (Function.update w k x) s) (β * f k s)
      (w k) := by
    have h1 : ∀ j, HasDerivAt (fun x => Function.update w k x j * f j s)
        (if j = k then f k s else 0) (w k) := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · simpa using (hasDerivAt_id (w j)).mul_const (f j s)
      · simp only [Function.update_of_ne hj, ite_eq_right hj]
        exact hasDerivAt_const _ _
    have h2 := (HasDerivAt.fun_sum (u := univ) fun j _ => h1 j).neg.const_mul (-β)
    refine h2.congr_deriv ?_
    rw [sum_ite_eq' univ k, ite_eq_left (mem_univ k)]
    ring
  refine h.exp.congr_deriv ?_
  rw [Function.update_eq_self]
  ring

/-- **The learning rule**: the derivative of the error with respect to the coupling `w_k` is `-β`
times the difference between the mean of the feature `k` with the visible neurons held to the data
and in the free network. -/
theorem hasDerivAt_learningError [DecidableEq κ] (hvis : Function.Surjective vis)
    (hq : ∑ t, q t = 1) (w : κ → ℝ) (k : κ) :
    HasDerivAt (fun x => learningError β f vis q (Function.update w k x))
      (-β * (∑ s, clamped vis (machine β f w) q s * f k s - ∑ s, machine β f w s * f k s))
      (w k) := by
  have : Nonempty S := by
    obtain ⟨t, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hq.trans_ne one_ne_zero)
    exact (hvis t).nonempty
  have hZ := partitionFunction_pos (featureEnergy f w) β
  have hN : ∀ t, HasDerivAt (fun x => fiberSum β f vis (Function.update w k x) t)
      (β * ∑ s with vis s = t, exp (-β * featureEnergy f w s) * f k s) (w k) := fun t => by
    rw [mul_sum]
    exact HasDerivAt.fun_sum fun s _ => hasDerivAt_exp_featureEnergy w k s
  have hZd : HasDerivAt (fun x => partitionFunction (featureEnergy f (Function.update w k x)) β)
      (β * ∑ s, exp (-β * featureEnergy f w s) * f k s) (w k) := by
    rw [mul_sum]
    exact HasDerivAt.fun_sum fun s _ => hasDerivAt_exp_featureEnergy w k s
  have hlogN := HasDerivAt.fun_sum (u := univ) fun t (_ : t ∈ univ) =>
    ((hN t).log (by
      rw [Function.update_eq_self]
      exact (fiberSum_pos hvis w t).ne')).const_mul (q t)
  have hlogZ := hZd.log (by rw [Function.update_eq_self]; exact hZ.ne')
  have h := (hlogN.const_sub (∑ t, q t * log (q t))).add hlogZ
  simp only [Function.update_eq_self] at h
  rw [funext fun x => learningError_eq (β := β) (f := f) hvis hq (Function.update w k x)]
  refine h.congr_deriv ?_
  have h1 : ∑ t, q t * ((β * ∑ s with vis s = t, exp (-β * featureEnergy f w s) * f k s)
        / fiberSum β f vis w t)
      = β * ∑ s, clamped vis (machine β f w) q s * f k s := by
    rw [sum_mul_clamped, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have hN0 := (fiberSum_pos (β := β) (f := f) hvis w t).ne'
    have e : ∑ s with vis s = t, machine β f w s * f k s
        = (∑ s with vis s = t, exp (-β * featureEnergy f w s) * f k s)
          / partitionFunction (featureEnergy f w) β := by
      rw [sum_div]
      exact sum_congr rfl fun s _ => div_mul_eq_mul_div _ _ _
    rw [e, marginal_machine]
    field_simp
  have h2 : (β * ∑ s, exp (-β * featureEnergy f w s) * f k s)
        / partitionFunction (featureEnergy f w) β = β * ∑ s, machine β f w s * f k s := by
    rw [mul_div_assoc, sum_div]
    exact congrArg _ (sum_congr rfl fun s _ => (div_mul_eq_mul_div _ _ _).symm)
  rw [h1, h2]
  ring

/-! ### Without hidden neurons -/

variable [DecidableEq S] {p : S → ℝ}

private theorem learningError_id [Nonempty S] (hp : ∑ s, p s = 1) (w : κ → ℝ) :
    learningError β f id p w = (∑ s, p s * log (p s))
      - β * ∑ k, w k * ∑ s, p s * f k s + log (partitionFunction (featureEnergy f w) β) := by
  have h : ∀ s, fiberSum β f id w s = exp (-β * featureEnergy f w s) := fun s => by
    simp [fiberSum, sum_filter]
  rw [learningError_eq Function.surjective_id hp]
  simp only [h, log_exp]
  congr 2
  simp only [featureEnergy, neg_mul_neg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **Without hidden neurons the error is a convex function of the couplings.** -/
theorem convexOn_learningError (hp : ∑ s, p s = 1) :
    ConvexOn ℝ Set.univ (learningError β f id p) := by
  have := nonempty_of_sum_eq_one hp
  set L : (κ → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w s => β * ∑ k, w k * f k s
      map_add' := fun a b => by
        funext s
        simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]
      map_smul' := fun c a => by
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
        ring } with hL
  set M : (κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => -(β * ∑ k, w k * ∑ s, p s * f k s)
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        ring
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
        ring } with hM
  have h1 := (convexOn_log_sum_exp (ι := S)).comp_linearMap L
  have h2 := (h1.add (M.convexOn convex_univ)).add_const (∑ s, p s * log (p s))
  refine h2.congr fun w _ => ?_
  have e : partitionFunction (featureEnergy f w) β = ∑ s, exp (L w s) := by
    refine sum_congr rfl fun s _ => ?_
    simp [hL, featureEnergy]
  rw [learningError_id hp, e]
  simp only [Pi.add_apply, Function.comp_apply, hM, LinearMap.coe_mk, AddHom.coe_mk]
  ring

omit [DecidableEq S] in
private theorem relEntropy_machine [Nonempty S] (w w' : κ → ℝ) :
    relEntropy (machine β f w) (machine β f w')
      = β * ∑ k, (w k - w' k) * (∑ s, machine β f w s * f k s)
        - log (partitionFunction (featureEnergy f w) β)
        + log (partitionFunction (featureEnergy f w') β) := by
  have h : ∀ s, machine β f w s * log (machine β f w s / machine β f w' s)
      = β * ∑ k, (w k - w' k) * (machine β f w s * f k s)
        - machine β f w s * (log (partitionFunction (featureEnergy f w) β)
          - log (partitionFunction (featureEnergy f w') β)) := fun s => by
    have h1 : 0 < machine β f w s := canonical_pos _ _ _
    have h2 : 0 < machine β f w' s := canonical_pos _ _ _
    have e : ∑ k, (w k - w' k) * (machine β f w s * f k s)
        = machine β f w s * (∑ k, w k * f k s - ∑ k, w' k * f k s) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [log_div h1.ne' h2.ne', e]
    simp only [machine, log_canonical, featureEnergy]
    ring
  have hsum : ∑ s, machine β f w s = 1 := sum_canonical _ _
  simp only [relEntropy, h, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum]
  rw [sum_comm]
  simp only [← mul_sum]
  ring

/-- If the correlations of the network are those of the data, the error at other couplings is
larger by the relative entropy of the two networks. -/
private theorem learningError_eq_add [Nonempty S] (hp : ∑ s, p s = 1)
    (h : ∀ k, ∑ s, machine β f w s * f k s = ∑ s, p s * f k s) (w' : κ → ℝ) :
    learningError β f id p w'
      = learningError β f id p w + relEntropy (machine β f w) (machine β f w') := by
  rw [learningError_id hp, learningError_id hp, relEntropy_machine]
  simp only [h, sub_mul, sum_sub_distrib]
  ring

omit [DecidableEq T] [DecidableEq S] in
private theorem isDistribution_machine [Nonempty S] (w : κ → ℝ) :
    IsDistribution (machine β f w) := isDistribution_canonical _ _

/-- **Without hidden neurons, the couplings are optimal exactly if all correlations of the network
are those of the data.** -/
theorem isMinOn_learningError_iff (hp : ∑ s, p s = 1) (hβ : β ≠ 0) :
    IsMinOn (learningError β f id p) Set.univ w
      ↔ ∀ k, ∑ s, machine β f w s * f k s = ∑ s, p s * f k s := by
  have := nonempty_of_sum_eq_one hp
  classical
  constructor
  · intro h k
    have hd := hasDerivAt_learningError (β := β) (f := f) (vis := id) Function.surjective_id hp w k
    rw [clamped_id (p := machine β f w) fun s => (canonical_pos _ _ _).ne'] at hd
    have hmin : IsLocalMin (fun x => learningError β f id p (Function.update w k x)) (w k) := by
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Function.update_eq_self]
      exact h (Set.mem_univ _)
    have h0 := hmin.hasDerivAt_eq_zero hd
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hβ))).symm
  · intro h w' _
    change learningError β f id p w ≤ learningError β f id p w'
    rw [learningError_eq_add hp h w']
    exact le_add_of_nonneg_right (relEntropy_nonneg (isDistribution_machine w)
      (isDistribution_machine w') fun s hs => absurd hs (canonical_pos _ _ _).ne')

omit [DecidableEq S] in
/-- The relative entropy of two positive distributions vanishes only if they are equal. -/
private theorem eq_of_relEntropy_eq_zero {a b : S → ℝ} (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (ha1 : ∑ s, a s = 1) (hb1 : ∑ s, b s = 1) (h : relEntropy a b = 0) : a = b := by
  have e : ∀ s, b s * klFun (a s / b s) = a s * log (a s / b s) + (b s - a s) := fun s => by
    have := (hb s).ne'
    rw [klFun]
    field_simp
    ring
  have h0 : ∑ s, b s * klFun (a s / b s) = 0 := by
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_sub_distrib, ha1, hb1, sub_self,
      add_zero]
    exact h
  funext s
  have hs := (sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hb s).le (klFun_nonneg (div_pos (ha s) (hb s)).le)).1 h0 s (mem_univ s)
  have h1 := (klFun_eq_zero_iff (div_pos (ha s) (hb s)).le).1
    ((mul_eq_zero.1 hs).resolve_left (hb s).ne')
  rwa [div_eq_one_iff_eq (hb s).ne'] at h1

/-- **The optimal distribution is unique**: two optimal choices of the couplings give the same
distribution. -/
theorem machine_eq_of_isMinOn (hp : ∑ s, p s = 1) (hβ : β ≠ 0)
    (h : IsMinOn (learningError β f id p) Set.univ w)
    (h' : IsMinOn (learningError β f id p) Set.univ w') :
    machine β f w = machine β f w' := by
  have := nonempty_of_sum_eq_one hp
  have e := learningError_eq_add hp ((isMinOn_learningError_iff hp hβ).1 h) w'
  have h1 : learningError β f id p w' ≤ learningError β f id p w := h' (Set.mem_univ w)
  have h2 := relEntropy_nonneg (isDistribution_machine (β := β) (f := f) w)
    (isDistribution_machine (β := β) (f := f) w') fun s hs => absurd hs (canonical_pos _ _ _).ne'
  exact eq_of_relEntropy_eq_zero (fun s => canonical_pos _ _ _) (fun s => canonical_pos _ _ _)
    (sum_canonical _ _) (sum_canonical _ _) (le_antisymm (by linarith) h2)

/-! ### Neurons with pair couplings -/

section Pairs

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The product `s_i s_j` of the two neurons of the pair `i < j`. -/
def pairFeature (e : {e : V × V // e.1 < e.2}) (σ : V → ℤˣ) : ℝ := spin σ e.1.1 * spin σ e.1.2

/-- The symmetric couplings with the values `w` on the pairs `i < j`. -/
def couplingsOfPairs (w : {e : V × V // e.1 < e.2} → ℝ) (i j : V) : ℝ :=
  if h : i < j then w ⟨(i, j), h⟩ else if h : j < i then w ⟨(j, i), h⟩ else 0

omit [Fintype V] in
theorem couplingsOfPairs_symm (w : {e : V × V // e.1 < e.2} → ℝ) (i j : V) :
    couplingsOfPairs w i j = couplingsOfPairs w j i := by
  unfold couplingsOfPairs
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_left h, dite_eq_right h.not_gt, dite_eq_left h]
  · rfl
  · rw [dite_eq_right h.not_gt, dite_eq_left h, dite_eq_left h]

/-- **The energy of the pair features is the Ising energy** of the network with these couplings. -/
theorem featureEnergy_pairFeature (w : {e : V × V // e.1 < e.2} → ℝ) (σ : V → ℤˣ) :
    featureEnergy pairFeature w σ = isingEnergy (couplingsOfPairs w) 0 σ := by
  set g : V → V → ℝ := fun i j => couplingsOfPairs w i j * (spin σ i * spin σ j) with hg
  have h1 : ∑ e, w e * pairFeature e σ = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then g i j else 0), ← sum_filter,
      sum_subtype (univ.filter fun e : V × V => e.1 < e.2) (p := fun e => e.1 < e.2) (by simp)]
    refine sum_congr rfl fun e _ => ?_
    simp only [hg, couplingsOfPairs, dite_eq_left e.2, pairFeature]
  have h2 : ∑ i, ∑ j ∈ univ.erase i, couplingsOfPairs w i j * (spin σ i * spin σ j)
      = 2 * ∑ i, ∑ j, if i < j then g i j else 0 := by
    have e : ∀ i j, (if j ≠ i then g i j else 0)
        = (if i < j then g i j else 0) + (if j < i then g j i else 0) := fun i j => by
      have hsym : g j i = g i j := by
        simp only [hg, couplingsOfPairs_symm w j i, mul_comm (spin σ j)]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne', h.not_gt]
      · simp
      · simp [h, h.ne, h.not_gt, hsym]
    have h3 : ∀ i, ∑ j ∈ univ.erase i, couplingsOfPairs w i j * (spin σ i * spin σ j)
        = ∑ j, if j ≠ i then g i j else 0 := fun i => by
      rw [← sum_filter, filter_ne']
    simp only [h3, e, sum_add_distrib]
    rw [sum_comm (f := fun i j => if j < i then g j i else 0), two_mul]
  simp only [featureEnergy, isingEnergy, h1, h2, Pi.zero_apply, zero_mul, sum_const_zero,
    sub_zero]
  ring

end Pairs

end PhysicsMath.StatisticalMechanics.NeuralNetworks
