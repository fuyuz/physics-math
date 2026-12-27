module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PhysicsMath.Mathematics.CommutatorEquation
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution
public import PhysicsMath.QuantumMechanics.ManyBody.Interaction

/-!
# The Lieb–Robinson bound

The Schrödinger equation is not relativistic: nothing in it mentions a maximal speed. Still, if the
interaction of a lattice system is local, `IsLocal Φ μ s`, then an operator `A` of the sites `X`
stays, up to exponentially small tails, inside a light cone around `X`:

  `‖[τ_t A, B]‖ ≤ 2 ‖A‖ ‖B‖ |X| (e^{v |t|} - 1) e^{-μ d(X, Y)}`,   `v = 2 s`,

for every `B` supported on a set `Y` disjoint from `X`. **The constants depend on `μ` and `s`
only**: not on the number of sites, not on the dimension of the site spaces, and not on the graph.

`v / μ = 2 s / μ` is an **upper bound** on the speed at which information spreads, not its value:
the true speed of a model can be much smaller (it is zero when the terms have finite range and all
commute with each other).

## Not covered
The infinite lattice, unbounded interactions and bosons, and interactions that decay like a power
of the distance (see `Interaction`).

## Main results
- `norm_commutator_heisenberg_le_sum`: the bound with the sum over the sites of `X`
- `lieb_robinson`: **the Lieb–Robinson bound**
- `lieb_robinson_lightCone`: outside the light cone by a margin `r` the commutator is `≤ e^{-μ r}`
  times a constant
- `no_signalling_faster_than_lightCone`: a unitary operation on `Y` at time `0` changes the
  expectation value of `A` at time `t` by at most the same amount, for every state

## References
- E. H. Lieb, D. W. Robinson, Commun. Math. Phys. 28, 251 (1972)
- B. Nachtergaele, R. Sims, Commun. Math. Phys. 265, 119 (2006)
- M. B. Hastings, T. Koma, Commun. Math. Phys. 265, 781 (2006)
- S. Bravyi, M. B. Hastings, F. Verstraete, Phys. Rev. Lett. 97, 050401 (2006)
-/

@[expose] public section

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

namespace PhysicsMath.QuantumMechanics.ManyBody

open Foundations Interaction

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

omit [PseudoMetricSpace Λ] in
/-- `‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
theorem norm_commutator_le (A B : Op Q) : ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  linarith

/-- The decay factor `∑_{x ∈ X} e^{-μ d(x, Y)}`. -/
noncomputable def decaySum (μ : ℝ) (X Y : Finset Λ) : ℝ :=
  ∑ x ∈ X, Real.exp (-μ * Metric.infDist x (Y : Set Λ))

section

variable (Φ : Interaction Q) {μ s : ℝ}

/-- The terms of the interaction that act on a site of `X`. -/
noncomputable def meeting (X : Finset Λ) : Finset (Finset Λ) := univ.filter fun Z => ¬Disjoint Z X

/-- The sum of the terms of the Hamiltonian that act on a site of `X`. -/
noncomputable def boundaryTerm (X : Finset Λ) : Op Q := ∑ Z ∈ meeting X, Φ.term Z

omit [PseudoMetricSpace Λ] in
/-- Only the terms that act on `X` fail to commute with an operator of `X`. -/
theorem commutator_hamiltonian {X : Finset Λ} {A : Op Q} (hA : IsSupportedOn X A) :
    (Φ.hamiltonian : Op Q) * A - A * Φ.hamiltonian
      = boundaryTerm Φ X * A - A * boundaryTerm Φ X := by
  have h : (Φ.hamiltonian : Op Q) = boundaryTerm Φ X + ∑ Z with Disjoint Z X, Φ.term Z := by
    rw [boundaryTerm, meeting, add_comm]
    exact (sum_filter_add_sum_filter_not univ (fun Z => Disjoint Z X) Φ.term).symm
  have hc : Commute (∑ Z with Disjoint Z X, Φ.term Z) A :=
    Commute.sum_left _ _ _ fun Z hZ => (Φ.supported Z).commute hA (mem_filter.1 hZ).2
  rw [h, add_mul, mul_add, hc.eq]
  abel

omit [PseudoMetricSpace Λ] in
/-- The differential inequality behind the bound: the commutator `[τ_t A, B]` grows only through
the terms that act on the support of `A`. -/
theorem norm_commutator_heisenberg_le_integral {X : Finset Λ} {A B : Op Q}
    (hA : IsSupportedOn X A) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ ‖A * B - B * A‖ + ∫ u in (0)..t, 2 * ‖A‖ * ∑ Z ∈ meeting X,
          ‖heisenberg Φ.hamiltonian u (Φ.term Z) * B
            - B * heisenberg Φ.hamiltonian u (Φ.term Z)‖ := by
  set H := Φ.hamiltonian with hH
  set I := boundaryTerm Φ X with hI
  set f : ℝ → Op Q := fun u => heisenberg H u A * B - B * heisenberg H u A with hf
  set L : ℝ → Op Q := fun u => heisenberg H u I with hL
  set C : ℝ → Op Q := fun u => L u * B - B * L u with hC
  set R : ℝ → Op Q := fun u =>
    -(Complex.I • (heisenberg H u A * C u - C u * heisenberg H u A)) with hR
  have hIsa : IsSelfAdjoint I := isSelfAdjoint_sum _ fun Z _ => Φ.isSelfAdjoint Z
  have hLsa : ∀ u, IsSelfAdjoint (L u) := fun u => hIsa.map (heisenberg H u)
  have hτ : ∀ u, (H : Op Q) * heisenberg H u A - heisenberg H u A * H
      = L u * heisenberg H u A - heisenberg H u A * L u := by
    intro u
    have hfix : heisenberg H u (H : Op Q) = H := by
      have hc : Commute (propagator H u : Op Q) (H : Op Q) := by
        rw [coe_propagator]
        exact (((Commute.refl (H : Op Q)).smul_left Complex.I).smul_left u).exp_left
      rw [heisenberg_apply, hc.eq, mul_assoc, Unitary.mul_star_self_of_mem (propagator H u).2,
        mul_one]
    have h := congrArg (heisenberg H u) (commutator_hamiltonian Φ hA)
    rwa [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, ← hH, hfix] at h
  have hdf : ∀ u, HasDerivAt f (Complex.I • (L u * f u - f u * L u) + R u) u := by
    intro u
    have h := hasDerivAt_heisenberg H A u
    rw [hτ u] at h
    refine ((h.mul_const B).sub (h.const_mul B)).congr_deriv ?_
    simp only [hf, hR, hC, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← sub_eq_add_neg]
    congr 1
    noncomm_ring
  have hLc : Continuous L := continuous_heisenberg H I
  have hAc : Continuous fun u => heisenberg H u A := continuous_heisenberg H A
  have hCc : Continuous C := (hLc.mul continuous_const).sub (continuous_const.mul hLc)
  have hRc : Continuous R := (((hAc.mul hCc).sub (hCc.mul hAc)).const_smul Complex.I).neg
  have h0 : f 0 = A * B - B * A := by simp only [hf, heisenberg_zero]
  have hmain := Mathematics.norm_le_add_integral_of_commutator hLsa hdf hRc ht
  rw [h0] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  have hcont : Continuous fun u => 2 * ‖A‖ * ∑ Z ∈ meeting X,
      ‖heisenberg H u (Φ.term Z) * B - B * heisenberg H u (Φ.term Z)‖ :=
    continuous_const.mul (continuous_finsetSum _ fun Z _ =>
      (((continuous_heisenberg H _).mul continuous_const).sub
        (continuous_const.mul (continuous_heisenberg H _))).norm)
  refine intervalIntegral.integral_mono_on ht (hRc.norm.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) fun u _ => ?_
  have hsum : C u = ∑ Z ∈ meeting X,
      (heisenberg H u (Φ.term Z) * B - B * heisenberg H u (Φ.term Z)) := by
    simp only [hC, hL, hI, boundaryTerm, map_sum, sum_mul, mul_sum, sum_sub_distrib]
  simp only [hR, norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (norm_commutator_le _ _).trans ?_
  rw [norm_heisenberg, hsum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

omit [Fintype Λ] [DecidableEq Λ] in
/-- If `Z` contains a site of `Y`, its decay factor is at least one. -/
theorem one_le_decaySum {Z Y : Finset Λ} (h : ¬Disjoint Z Y) : 1 ≤ decaySum μ Z Y := by
  obtain ⟨x, hxZ, hxY⟩ := not_disjoint_iff.1 h
  refine le_trans (le_of_eq ?_)
    (single_le_sum (fun z _ => (Real.exp_pos (-μ * Metric.infDist z (Y : Set Λ))).le) hxZ)
  rw [Metric.infDist_zero_of_mem (mem_coe.2 hxY), mul_zero, Real.exp_zero]

/-- The locality of the interaction controls how the decay factor changes over one step. -/
theorem sum_meeting_decaySum_le (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) (X Y : Finset Λ) :
    ∑ Z ∈ meeting X, ‖Φ.term Z‖ * decaySum μ Z Y ≤ s * decaySum μ X Y := by
  have h1 : ∑ Z ∈ meeting X, ‖Φ.term Z‖ * decaySum μ Z Y
      ≤ ∑ x ∈ X, ∑ Z with x ∈ Z, ‖Φ.term Z‖ * decaySum μ Z Y := by
    have hnn : ∀ Z, 0 ≤ ‖Φ.term Z‖ * decaySum μ Z Y := fun Z =>
      mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    simp only [meeting, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun Z _ => ?_
    by_cases hZ : Disjoint Z X
    · rw [ite_eq_right (not_not.2 hZ)]
      exact sum_nonneg fun y _ => by split_ifs; exacts [hnn Z, le_rfl]
    · rw [ite_eq_left hZ]
      obtain ⟨x, hxZ, hxX⟩ := not_disjoint_iff.1 hZ
      refine le_trans (by rw [ite_eq_left hxZ])
        (single_le_sum (f := fun y => if y ∈ Z then ‖Φ.term Z‖ * decaySum μ Z Y else 0)
          (fun y _ => ?_) hxX)
      split_ifs
      exacts [hnn Z, le_rfl]
  refine h1.trans ?_
  rw [decaySum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hΦ x) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun Z hZ => ?_
  have hxZ : x ∈ Z := (mem_filter.1 hZ).2
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (sum_le_card_nsmul Z _ (Real.exp (μ * Metric.diam (Z : Set Λ))
    * Real.exp (-μ * Metric.infDist x (Y : Set Λ))) fun z hz => ?_).trans_eq ?_
  · rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : Metric.infDist x (Y : Set Λ) ≤ Metric.infDist z (Y : Set Λ) + dist x z :=
      Metric.infDist_le_infDist_add_dist
    have h3 : dist x z ≤ Metric.diam (Z : Set Λ) :=
      Metric.dist_le_diam_of_mem Z.finite_toSet.isBounded hxZ hz
    nlinarith
  · rw [nsmul_eq_mul, weight, mul_assoc]

/-- The iterated form of the differential inequality, with an explicit remainder that vanishes as
the number of steps `n` grows. -/
theorem norm_commutator_heisenberg_le_iterate (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {Y : Finset Λ}
    {B : Op Q} (hB : IsSupportedOn Y B) (n : ℕ) {X : Finset Λ} {A : Op Q}
    (hA : IsSupportedOn X A) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * ((if Disjoint X Y then 0 else 1)
          + decaySum μ X Y * (Real.exp (2 * s * t) - 1)
          + ((∑ Z, 2 * ‖Φ.term Z‖) * t) ^ n / n.factorial) := by
  set K := ∑ Z, 2 * ‖Φ.term Z‖ with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => by positivity
  have hg : ∀ Z, 0 ≤ decaySum μ Z Y := fun _ => sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hδ : ∀ Z, (if Disjoint Z Y then (0 : ℝ) else 1) ≤ decaySum μ Z Y := by
    intro Z
    split_ifs with h
    exacts [hg Z, one_le_decaySum h]
  have h0 : ∀ (X : Finset Λ) (A : Op Q), IsSupportedOn X A →
      ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ * (if Disjoint X Y then 0 else 1) := by
    intro X A hA
    split_ifs with h
    · rw [(hA.commute hB h).eq, sub_self, norm_zero, mul_zero]
    · rw [mul_one]
      exact norm_commutator_le A B
  induction n generalizing X A t with
  | zero =>
    refine (norm_commutator_le _ _).trans ?_
    rw [norm_heisenberg, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine le_mul_of_one_le_right (by positivity) ?_
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp [decaySum]
    have hs := hΦ.nonneg x
    have h1 : (0 : ℝ) ≤ if Disjoint X Y then 0 else 1 := by split_ifs <;> norm_num
    have h2 : 0 ≤ decaySum μ X Y * (Real.exp (2 * s * t) - 1) :=
      mul_nonneg (hg X) (sub_nonneg.2 (Real.one_le_exp (by positivity)))
    linarith
  | succ n ih =>
    refine (norm_commutator_heisenberg_le_integral Φ hA ht).trans ?_
    -- the bound on the integrand given by the induction hypothesis
    set g := decaySum μ X Y with hgX
    set G := ∑ Z ∈ meeting X, 2 * ‖Φ.term Z‖ * decaySum μ Z Y with hG
    have hGle : G ≤ 2 * s * g := by
      have h := sum_meeting_decaySum_le Φ hΦ hμ X Y
      simp only [hG, mul_assoc, ← mul_sum]
      linarith
    have hKle : ∑ Z ∈ meeting X, 2 * ‖Φ.term Z‖ ≤ K :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    set F : ℝ → ℝ := fun u => 2 * ‖A‖ * ‖B‖ *
      (g * (Real.exp (2 * s * u) - 1) + (K * u) ^ (n + 1) / (n + 1).factorial) with hF
    set F' : ℝ → ℝ := fun u => 2 * ‖A‖ * ‖B‖ *
      (2 * s * g * Real.exp (2 * s * u) + K * ((K * u) ^ n / n.factorial)) with hF'
    have hdF : ∀ u, HasDerivAt F (F' u) u := by
      intro u
      have h1 : HasDerivAt (fun u => g * (Real.exp (2 * s * u) - 1))
          (2 * s * g * Real.exp (2 * s * u)) u := by
        refine (((hasDerivAt_id u).const_mul (2 * s)).exp.sub_const 1 |>.const_mul g).congr_deriv ?_
        simp only [id_eq]
        ring
      have h2 : HasDerivAt (fun u => (K * u) ^ (n + 1) / (n + 1).factorial)
          (K * ((K * u) ^ n / n.factorial)) u := by
        refine ((((hasDerivAt_id u).const_mul K).pow (n + 1)).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, id_eq, Nat.add_sub_cancel, mul_one]
        have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
        have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
        field_simp
      exact (h1.add h2).const_mul _
    have hF'c : Continuous F' := by
      simp only [hF']
      fun_prop
    have hF0 : F 0 = 0 := by simp [hF]
    have hint : ∫ u in (0)..t, F' u = F t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hdF u)
        (hF'c.intervalIntegrable _ _), hF0, sub_zero]
    have hle : ∫ u in (0)..t, 2 * ‖A‖ * ∑ Z ∈ meeting X,
          ‖heisenberg Φ.hamiltonian u (Φ.term Z) * B
            - B * heisenberg Φ.hamiltonian u (Φ.term Z)‖
        ≤ ∫ u in (0)..t, F' u := by
      refine intervalIntegral.integral_mono_on ht ?_ (hF'c.intervalIntegrable _ _) fun u hu => ?_
      · exact (continuous_const.mul (continuous_finsetSum _ fun Z _ =>
          (((continuous_heisenberg _ _).mul continuous_const).sub
            (continuous_const.mul (continuous_heisenberg _ _))).norm)).intervalIntegrable _ _
      have hterm : ∀ Z ∈ meeting X,
          ‖heisenberg Φ.hamiltonian u (Φ.term Z) * B
              - B * heisenberg Φ.hamiltonian u (Φ.term Z)‖
            ≤ ‖B‖ * (2 * ‖Φ.term Z‖ * decaySum μ Z Y * Real.exp (2 * s * u)
              + 2 * ‖Φ.term Z‖ * ((K * u) ^ n / n.factorial)) := by
        intro Z _
        refine (ih (Φ.supported Z) hu.1).trans ?_
        have h : (if Disjoint Z Y then (0 : ℝ) else 1)
              + decaySum μ Z Y * (Real.exp (2 * s * u) - 1)
            ≤ decaySum μ Z Y * Real.exp (2 * s * u) := by
          have := hδ Z
          linarith
        refine (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity)).trans_eq ?_
        ring
      refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)).trans ?_
      have hu0 : 0 ≤ (K * u) ^ n / n.factorial := by
        have := mul_nonneg hK0 hu.1
        positivity
      rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, ← hG]
      have h1 := mul_le_mul_of_nonneg_right hGle (Real.exp_pos (2 * s * u)).le
      have h2 := mul_le_mul_of_nonneg_right hKle hu0
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (norm_nonneg B)) (by positivity)).trans_eq ?_
      simp only [hF']
      ring
    refine (add_le_add (h0 X A hA) (hle.trans_eq hint)).trans_eq ?_
    simp only [hF]
    ring

/-- The bound for positive times. -/
theorem norm_commutator_heisenberg_le_of_nonneg (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ)
    {X Y : Finset Λ} {A B : Op Q} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * ((if Disjoint X Y then 0 else 1)
          + decaySum μ X Y * (Real.exp (2 * s * t) - 1)) := by
  have hlim : Tendsto (fun n : ℕ => 2 * ‖A‖ * ‖B‖ * ((if Disjoint X Y then 0 else 1)
      + decaySum μ X Y * (Real.exp (2 * s * t) - 1)
      + ((∑ Z, 2 * ‖Φ.term Z‖) * t) ^ n / n.factorial)) atTop
      (𝓝 (2 * ‖A‖ * ‖B‖ * ((if Disjoint X Y then 0 else 1)
        + decaySum μ X Y * (Real.exp (2 * s * t) - 1) + 0))) :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop _).const_add _).const_mul _
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => norm_commutator_heisenberg_le_iterate Φ hΦ hμ hB n hA ht

/-- The Lieb–Robinson bound with the sum over the sites of `X`, for any two sets of sites. -/
theorem norm_commutator_heisenberg_le_sum (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ)
    {X Y : Finset Λ} {A B : Op Q} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) (t : ℝ) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * ((if Disjoint X Y then 0 else 1)
          + decaySum μ X Y * (Real.exp (2 * s * |t|) - 1)) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_commutator_heisenberg_le_of_nonneg Φ hΦ hμ hA hB ht
  · have h := norm_commutator_heisenberg_le_of_nonneg Φ.neg hΦ.neg hμ hA hB (neg_nonneg.2 ht)
    rw [hamiltonian_neg, heisenberg_neg_neg] at h
    rwa [abs_of_nonpos ht]

/-- **The Lieb–Robinson bound.** Let the interaction be local with decay rate `μ` and strength `s`,
let `A` be supported on `X`, `B` on `Y`, with `X` and `Y` disjoint, and let `r` be a lower bound
for the distance between `X` and `Y`. Then for all times `t`

`‖[τ_t A, B]‖ ≤ 2 ‖A‖ ‖B‖ |X| (e^{2 s |t|} - 1) e^{-μ r}`.

The velocity `v = 2 s` and the decay rate `μ` come from the locality assumption alone; no constant
depends on the size of the lattice `Λ` or on the dimensions of the site spaces. -/
theorem lieb_robinson (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {X Y : Finset Λ} {A B : Op Q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) (hXY : Disjoint X Y) {r : ℝ}
    (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) (t : ℝ) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have h := norm_commutator_heisenberg_le_sum Φ hΦ hμ hA hB t
    simpa [decaySum] using h
  have hv : 0 ≤ Real.exp (2 * s * |t|) - 1 := by
    have := hΦ.nonneg x
    exact sub_nonneg.2 (Real.one_le_exp (by positivity))
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · -- an operator supported on no site commutes with everything
    have hc : Commute (heisenberg Φ.hamiltonian t A) B :=
      IsSupportedOn.commute (X := univ) (Y := ∅)
        (by
          refine ⟨(heisenberg Φ.hamiltonian t A).submatrix
            (fun i x => i ⟨x, mem_univ x⟩) (fun i x => i ⟨x, mem_univ x⟩), ?_⟩
          ext σ τ
          simp [onSites_apply]) hB (disjoint_empty_right _)
    rw [hc.eq, sub_self, norm_zero]
    positivity
  refine (norm_commutator_heisenberg_le_sum Φ hΦ hμ hA hB t).trans ?_
  rw [ite_eq_left hXY, zero_add]
  have h : decaySum μ X Y ≤ X.card * Real.exp (-μ * r) := by
    refine (sum_le_card_nsmul X _ (Real.exp (-μ * r)) fun z hz => ?_).trans_eq (nsmul_eq_mul _ _)
    have h1 : r ≤ Metric.infDist z (Y : Set Λ) :=
      (Metric.le_infDist hY.to_set).2 fun y hy => hr z hz y hy
    rw [Real.exp_le_exp]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hv)
    (by positivity)).trans_eq ?_
  ring

/-- **The light cone**: if the distance between `X` and `Y` exceeds `(v / μ) |t|` by at least `r`,
with `v = 2 s`, then `‖[τ_t A, B]‖ ≤ 2 ‖A‖ ‖B‖ |X| e^{-μ r}`. -/
theorem lieb_robinson_lightCone (hΦ : Φ.IsLocal μ s) (hμ : 0 < μ) {X Y : Finset Λ} {A B : Op Q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) (hXY : Disjoint X Y) {r t : ℝ}
    (hr : ∀ x ∈ X, ∀ y ∈ Y, 2 * s / μ * |t| + r ≤ dist x y) :
    ‖heisenberg Φ.hamiltonian t A * B - B * heisenberg Φ.hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * X.card * Real.exp (-μ * r) := by
  refine (lieb_robinson Φ hΦ hμ.le hA hB hXY hr t).trans ?_
  have h : -μ * (2 * s / μ * |t| + r) = -(2 * s * |t|) + -μ * r := by
    field_simp
    ring
  rw [h, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact sub_le_self _ (Real.exp_pos _).le

/-- **No signalling faster than the light cone.** `ψ₁` and `ψ₂` are two histories of the system
that differ at time `0` by a unitary operation `W` on the sites of `Y`. At time `t` the expectation
value of an operator `A` of the sites of `X` differs by at most the Lieb–Robinson bound, whatever
the initial state is. -/
theorem no_signalling_faster_than_lightCone (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {X Y : Finset Λ}
    {A W : Op Q} (hA : IsSupportedOn X A) (hW : IsSupportedOn Y W) (hWu : W ∈ unitary (Op Q))
    (hXY : Disjoint X Y) {r : ℝ} (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y)
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Config Q)}
    (h₁ : IsSchrodingerEvolution 1 (toObservable Φ.hamiltonian) ψ₁)
    (h₂ : IsSchrodingerEvolution 1 (toObservable Φ.hamiltonian) ψ₂) (hψ : ‖ψ₁ 0‖ = 1)
    (hop : ψ₂ 0 = toEuclideanCLM (𝕜 := ℂ) W (ψ₁ 0)) (t : ℝ) :
    |expectation (toEuclideanCLM (𝕜 := ℂ) A) (ψ₂ t)
        - expectation (toEuclideanCLM (𝕜 := ℂ) A) (ψ₁ t)|
      ≤ 2 * ‖A‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) := by
  set τA := heisenberg Φ.hamiltonian t A with hτ
  set v := ψ₁ 0 with hv
  have hWn : ‖W‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Op Q) with _ | _
    · rw [Subsingleton.elim W 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hWu).le
  have key : ⟪ψ₂ 0, toEuclideanCLM (𝕜 := ℂ) τA (ψ₂ 0)⟫_ℂ - ⟪v, toEuclideanCLM (𝕜 := ℂ) τA v⟫_ℂ
      = ⟪v, toEuclideanCLM (𝕜 := ℂ) (star W * (τA * W - W * τA)) v⟫_ℂ := by
    have h : star W * (τA * W - W * τA) = star W * τA * W - τA := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc (star W) W, Unitary.star_mul_self_of_mem hWu,
        one_mul]
    rw [h, map_sub, _root_.sub_apply, inner_sub_right, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hop]
  rw [expectation_eq _ h₂, expectation_eq _ h₁, ← hτ, ← hv]
  unfold expectation
  rw [← Complex.sub_re, key]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hψ, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hψ, mul_one, l2_opNorm_toEuclideanCLM, CStarRing.norm_mem_unitary_mul _
    (Unitary.star_mem hWu)]
  refine (lieb_robinson Φ hΦ hμ hA hW hXY hr t).trans ?_
  have hnn : 0 ≤ 2 * ‖A‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp
    have := hΦ.nonneg x
    have h : 0 ≤ Real.exp (2 * s * |t|) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hnn hWn)
  ring

end

end PhysicsMath.QuantumMechanics.ManyBody
