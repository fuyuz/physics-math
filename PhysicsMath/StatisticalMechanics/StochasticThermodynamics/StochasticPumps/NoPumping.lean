module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.FiniteChainPoincare
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DetailedBalance
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.SquaredDistance

/-!
# The no-pumping theorem of stochastic pumps

A molecular machine jumps between finitely many states with rates of Arrhenius form
`r i j = k i j exp (E i - B i j)` (temperature one): `E i` is the energy of the state `i`, `B i j`
the barrier between `i` and `j` and `k i j` a prefactor, both symmetric in `i` and `j`. The machine
is driven by changing energies and barriers periodically in time, and `p` is a periodic solution of
the master equation. A mean net current over one period needs changes of the energies **and** of
the barriers:

* energies alone: the integral of every current over a period vanishes, for any time course of the
  energies, slow or fast;
* barriers alone: the periodic state is the Gibbs distribution of the fixed energies at all times,
  and every current vanishes at every time.

A machine with a chemical driving force is different: its rates satisfy local detailed balance with
a cycle affinity (`EnzymeKinetics`, `StochasticThermodynamics/Examples/Ring.lean`) and it has a
current with constant rates. The rates here satisfy detailed balance at every instant.
`ThreeStatePump.lean` shows that varying both does pump.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The
Arrhenius form of the rates and the time course of energies and barriers are inputs.

## Main definitions
- `trapBarrierRates`

## Main results
- `integral_current_eq_zero`: fixed barriers (with an arbitrary common factor of all rates in time)
- `integral_current_eq_zero_of_energies`: the same without the factor
- `eq_canonical_of_periodic`, `current_eq_zero_of_periodic`: fixed energies

## Not covered
Rates that are not of this form, and fluctuations of the current (only its mean is treated).

## References
- S. Rahav, J. Horowitz, C. Jarzynski, *Directed flow in nonadiabatic stochastic pumps*,
  Phys. Rev. Lett. **101**, 140602 (2008)
- V. Y. Chernyak, N. A. Sinitsyn, *Pumping restriction theorem for stochastic networks*,
  Phys. Rev. Lett. **101**, 160601 (2008)
- C. Maes, K. Netočný, S. R. Thomas, *General no-go condition for stochastic pumping*,
  J. Chem. Phys. **132**, 234116 (2010)
- D. Mandal, C. Jarzynski, *A proof by graphical construction of the no-pumping theorem of
  stochastic pumps*, J. Stat. Mech. (2011) P10006
-/

@[expose] public section

open Set MeasureTheory Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ι → ℝ} {p : ℝ → ι → ℝ} {τ : ℝ}

/-- The Arrhenius rates `k i j exp (E i - B i j)` of the jumps from `i` to `j`, for the energies
`E`, the barriers `B` and the prefactors `k`, at temperature one. -/
noncomputable def trapBarrierRates (k : ι → ι → ℝ) (E : ι → ℝ) (B : ι → ι → ℝ) (i j : ι) : ℝ :=
  k i j * exp (E i - B i j)

/-! ### Energies varied, barriers fixed -/

/-- **No pumping by the energies**: if the barriers are fixed, every current of a periodic solution
integrates to zero over a period. All rates may carry a common factor `a t` that depends on time. -/
theorem integral_current_eq_zero {B : ι → ι → ℝ} {a : ℝ → ℝ} {E : ℝ → ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i) (hB : ∀ i j, B i j = B j i)
    (hτ : 0 ≤ τ) (ha : ContinuousOn a (Icc 0 τ)) (hE : ∀ i, ContinuousOn (fun t => E t i) (Icc 0 τ))
    (hp : SolvesMasterEquation (fun t i j => a t * trapBarrierRates k (E t) B i j) p (Icc 0 τ))
    (hper : p τ = p 0) (i j : ι) :
    ∫ t in 0..τ, current (fun i j => a t * trapBarrierRates k (E t) B i j) (p t) i j = 0 := by
  set r : ℝ → ι → ι → ℝ := fun t i j => a t * trapBarrierRates k (E t) B i j with hr
  have hpc : ∀ i, ContinuousOn (fun t => p t i) (Icc 0 τ) := fun i t ht =>
    (hp t ht i).continuousWithinAt
  set f : ι → ℝ → ℝ := fun i t => a t * exp (E t i) * p t i with hf
  have hfi : ∀ i, IntervalIntegrable (f i) volume 0 τ := fun i =>
    ((ha.mul (hE i).rexp).mul (hpc i)).intervalIntegrable_of_Icc hτ
  set h : ι → ℝ := fun i => ∫ t in 0..τ, f i t with hh
  set c : ι → ι → ℝ := fun i j => k i j * exp (-B i j) with hc
  have hcur : ∀ i j t, current (r t) (p t) i j = c i j * (f i t - f j t) := fun i j t => by
    rcases eq_or_ne i j with rfl | hij
    · simp [current]
    simp only [current, flux, ite_eq_right hij, ite_eq_right hij.symm, hr, trapBarrierRates, hc,
      hf, hks j i, hB j i, sub_eq_add_neg _ (B i j), exp_add]
    ring
  have hint : ∀ i j, IntervalIntegrable (fun t => current (r t) (p t) i j) volume 0 τ :=
    fun i j => by
      simp only [hcur]
      exact ((hfi i).sub (hfi j)).const_mul _
  have hΦ : ∀ i j, ∫ t in 0..τ, current (r t) (p t) i j = c i j * (h i - h j) := fun i j => by
    simp only [hcur, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hfi i) (hfi j), hh]
  -- The state is periodic: no microstate gains probability over a period.
  have hdiv : ∀ i, ∑ j, c j i * (h j - h i) = 0 := fun i => by
    simp only [← hΦ]
    rw [← intervalIntegral.integral_finsetSum fun j _ => hint j i]
    simp only [← masterRHS_eq_sum_current]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => p t i) hτ (hpc i)
      (fun t ht => (hp t (Ioo_subset_Icc_self ht) i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)),
      hper, sub_self]
    simp only [masterRHS_eq_sum_current]
    have h := IntervalIntegrable.sum Finset.univ fun j (_ : j ∈ Finset.univ) => hint j i
    rwa [Finset.sum_fn] at h
  have hsq : ∑ i, ∑ j, c i j * (h i - h j) ^ 2 = 0 := by
    have hsym : ∀ i j, c i j = c j i := fun i j => by simp only [hc, hks i j, hB i j]
    have h1 : ∑ i, ∑ j, c j i * (h j - h i) * h i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hdiv, zero_mul]
    have h2 : ∑ i, ∑ j, c i j * (h i - h j) * h j = 0 := by rw [Finset.sum_comm]; exact h1
    have e : ∀ i j, c i j * (h i - h j) ^ 2
        = -(c j i * (h j - h i) * h i) - c i j * (h i - h j) * h j := fun i j => by
      rw [hsym j i]; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1, h2, neg_zero, sub_zero]
  have hnn : ∀ i j, 0 ≤ c i j * (h i - h j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hk i j) (exp_pos _).le) (sq_nonneg _)
  rw [hΦ]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn a b).mp hsq i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp h1 j (Finset.mem_univ j)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [h3, zero_mul]
  · rw [pow_eq_zero_iff two_ne_zero |>.mp h3, mul_zero]

/-- **No pumping by the energies**, for the rates `k i j exp (E i (t) - B i j)`. -/
theorem integral_current_eq_zero_of_energies {B : ι → ι → ℝ} {E : ℝ → ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i) (hB : ∀ i j, B i j = B j i)
    (hτ : 0 ≤ τ) (hE : ∀ i, ContinuousOn (fun t => E t i) (Icc 0 τ))
    (hp : SolvesMasterEquation (fun t => trapBarrierRates k (E t) B) p (Icc 0 τ))
    (hper : p τ = p 0) (i j : ι) :
    ∫ t in 0..τ, current (trapBarrierRates k (E t) B) (p t) i j = 0 := by
  have h := integral_current_eq_zero (a := fun _ => 1) hk hks hB hτ continuousOn_const hE
    (p := p) (by simpa only [one_mul] using hp) hper i j
  simpa only [one_mul] using h

/-! ### Barriers varied, energies fixed -/

omit [DecidableEq ι] in
/-- The Gibbs distribution of the energies is in detailed balance with the Arrhenius rates, for
all symmetric barriers and prefactors. -/
theorem canonical_mul_trapBarrierRates {B : ι → ι → ℝ} (hks : ∀ i j, k i j = k j i)
    (hB : ∀ i j, B i j = B j i) (E : ι → ℝ) (i j : ι) :
    canonical E 1 i * trapBarrierRates k E B i j
      = canonical E 1 j * trapBarrierRates k E B j i := by
  have h : ∀ i j, canonical E 1 i * trapBarrierRates k E B i j
      = k i j * exp (-B i j) / partitionFunction E 1 := fun i j => by
    rw [canonical, trapBarrierRates, neg_one_mul, sub_eq_add_neg, exp_add, exp_neg (E i)]
    field_simp
  rw [h, h, hks, hB]

/-- **No pumping by the barriers**: if the energies are fixed and the rates connect all states, a
periodic solution is the Gibbs distribution at all times, whatever the barriers do. -/
theorem eq_canonical_of_periodic {B : ℝ → ι → ι → ℝ} {E : ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i) (hirr : IsIrreducible k)
    (hB : ∀ t i j, B t i j = B t j i) (hτ : 0 < τ)
    (hp : SolvesMasterEquation (fun t => trapBarrierRates k E (B t)) p (Icc 0 τ))
    (hper : p τ = p 0) (h1 : ∑ i, p 0 i = 1) : ∀ t ∈ Icc 0 τ, p t = canonical E 1 := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  set w := canonical E 1 with hw
  have hpos : ∀ i, 0 < w i := canonical_pos E 1
  set r : ℝ → ι → ι → ℝ := fun t => trapBarrierRates k E (B t) with hr
  have hrate : ∀ t, IsRateMatrix (r t) := fun t i j _ => mul_nonneg (hk i j) (exp_pos _).le
  have hrirr : ∀ t, IsIrreducible (r t) := fun t i j =>
    Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, mul_pos h.2 (exp_pos _)⟩) _ _ (hirr i j)
  have hrev : ∀ t i j, w i * r t i j = w j * r t j i := fun t =>
    canonical_mul_trapBarrierRates hks (hB t) E
  have hst : ∀ t, IsStationaryDistribution (r t) w := fun t => by
    simpa using isStationaryDistribution_of_detailedBalance (hrev t) 1
  set g : ℝ → ι → ℝ := fun t j => p t j / w j - 1 with hg
  set V : ℝ → ℝ := fun t => sqDistance w (p t) with hV
  have hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt V
      (-2 * chainDirichletForm (r t) w (g t)) (Icc 0 τ) t := fun t ht =>
    hasDerivWithinAt_sqDistance (fun i => (hpos i).ne') (hst t) (hp t ht)
  have hD : ∀ t, 0 ≤ chainDirichletForm (r t) w (g t) := fun t =>
    chainDirichletForm_nonneg (fun i => (hpos i).le) (hrate t) _
  have hanti : AntitoneOn V (Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      fun t _ => by linarith [hD t]
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ.le
  have hτm : τ ∈ Icc (0 : ℝ) τ := right_mem_Icc.2 hτ.le
  have hVτ : V τ = V 0 := by rw [hV]; simp only [hper]
  have hconst : ∀ t ∈ Icc 0 τ, V t = V 0 := fun t ht =>
    le_antisymm (hanti h0 ht ht.1) (hVτ ▸ hanti ht hτm ht.2)
  -- At an interior time the distance is constant, so nothing is dissipated.
  have hmid : τ / 2 ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hzero : V (τ / 2) = 0 := by
    set t := τ / 2 with ht
    have hder : HasDerivAt V (-2 * chainDirichletForm (r t) w (g t)) t :=
      (hd t (Ioo_subset_Icc_self hmid)).hasDerivAt (Icc_mem_nhds hmid.1 hmid.2)
    have hder0 : HasDerivAt V 0 t :=
      (hasDerivAt_const t (V 0)).congr_of_eventuallyEq <| by
        filter_upwards [Icc_mem_nhds hmid.1 hmid.2] with s hs using hconst s hs
    have hD0 : chainDirichletForm (r t) w (g t) = 0 := by
      have := hder.unique hder0
      linarith
    have hmass : ∑ i, p t i = 1 :=
      (sum_eq_of_solves hp t (Ioo_subset_Icc_self hmid)).trans h1
    have hmean : ∑ i, w i * g t i = 0 := by
      have e : ∀ i, w i * g t i = p t i - w i := fun i => by
        have := (hpos i).ne'
        simp only [hg]
        field_simp
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hmass, hw, sum_canonical,
        sub_self]
    obtain ⟨γ, hγ, hP⟩ := exists_poincare_of_connected hpos (hrate t) (hrirr t)
    have h2 := hP (g t) hmean
    rw [hD0] at h2
    have hnn : ∀ i, 0 ≤ w i * g t i ^ 2 := fun i => mul_nonneg (hpos i).le (sq_nonneg _)
    have h3 : ∑ i, w i * g t i ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 hγ) (Finset.sum_nonneg fun i _ => hnn i)
    have h4 : p t = w := funext fun i => by
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp h3 i (Finset.mem_univ i)
      have h6 : g t i = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h5).resolve_left (hpos i).ne')
      rwa [hg, sub_eq_zero, div_eq_one_iff_eq (hpos i).ne'] at h6
    exact (sqDistance_eq_zero_iff hpos).2 h4
  intro t ht
  refine (sqDistance_eq_zero_iff hpos).1 ?_
  exact (hconst t ht).trans ((hconst _ (Ioo_subset_Icc_self hmid)).symm.trans hzero)

/-- **No pumping by the barriers**: every current of the periodic state vanishes at every time. -/
theorem current_eq_zero_of_periodic {B : ℝ → ι → ι → ℝ} {E : ι → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i) (hirr : IsIrreducible k)
    (hB : ∀ t i j, B t i j = B t j i) (hτ : 0 < τ)
    (hp : SolvesMasterEquation (fun t => trapBarrierRates k E (B t)) p (Icc 0 τ))
    (hper : p τ = p 0) (h1 : ∑ i, p 0 i = 1) {t : ℝ} (ht : t ∈ Icc 0 τ) (i j : ι) :
    current (trapBarrierRates k E (B t)) (p t) i j = 0 := by
  rw [eq_canonical_of_periodic hk hks hirr hB hτ hp hper h1 t ht, current, flux, flux]
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [ite_eq_right h, ite_eq_right h.symm, canonical_mul_trapBarrierRates hks (hB t) E, sub_self]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
