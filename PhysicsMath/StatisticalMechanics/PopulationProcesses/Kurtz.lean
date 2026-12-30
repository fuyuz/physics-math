module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import PhysicsMath.Mathematics.FallingFactorial
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.MassActionExistence
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.MeanSquare

/-!
# The law of mass action is the limit of large volumes (Kurtz)

For a reaction network with a conserved mass, the concentrations `n / V` of the jump process that
counts the molecules differ from the solution `c` of the law of mass action by
`E|n(t)/V - c(t)|² ≤ C/V` on every finite time interval, if they do at the start. So every limit of
the mean concentrations for `V → ∞` obeys mass action.

For these networks the postulate of `ReactionNetworks/Postulates.lean` is therefore a theorem about
the jump process. What is still assumed is that the mixture is well stirred, in the form that every
way to choose the molecules of a reaction is equally likely (`reactionRate`).

## Physical assumptions
- The numbers of molecules form a Markov jump process
  (`StochasticThermodynamics/Postulates.lean`) with the rates `reactionRate`.
- A mass is conserved (`IsConservedMass`); this describes the network.

## Main results
- `kurtz_massAction`: `E|n/V - c|² ≤ C/V`
- `probability_massAction_le`: deviations of at least `δ` have probability at most `C/(V δ²)`
- `exists_countingProcess_near`: processes that start near a given concentration exist
- `tendsto_meanConcentration`: the mean concentrations tend to the solution of mass action
- `obeysMassAction_of_tendsto_meanConcentration`: a limit of the mean concentrations obeys mass
  action

Not covered: networks without a conserved mass (the states are then infinitely many), the largest
deviation during a time interval, long times that grow with `V`.

## References
- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov
  processes*, J. Appl. Probab. **7**, 49 (1970)
- T. G. Kurtz, *The Relationship between Stochastic and Deterministic Models for Chemical
  Reactions*, J. Chem. Phys. **57**, 2976 (1972)
-/

@[expose] public section

open Finset Set Real Filter
open scoped NNReal RealInnerProductSpace Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization Mathematics

variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ] {N : Network σ ρ} {m c₀ : σ → ℝ}
  {c : ℝ → σ → ℝ} {V : ℝ}

/-- The concentrations `n / V` as a point of Euclidean space. -/
private noncomputable def conc (V : ℝ) (n : σ → ℕ) : EuclideanSpace ℝ σ :=
  WithLp.toLp 2 fun s => (n s : ℝ) / V

omit [DecidableEq σ] [Fintype ρ] in
private theorem reactionRate_div (hV : V ≠ 0) (n : σ → ℕ) (r : ρ) :
    reactionRate N V n r / V
      = N.rate r * ∏ s, ((n s).descFactorial (N.reactant r s) : ℝ) / V ^ N.reactant r s := by
  rw [reactionRate, prod_div_distrib, prod_pow_eq_pow_sum]
  field_simp

omit [DecidableEq σ] [Fintype ρ] in
/-- One reaction changes the concentrations by its vector divided by the volume, if it occurs. -/
private theorem reactionRate_smul_sub (N : Network σ ρ) (V : ℝ) (n : σ → ℕ) (r : ρ) :
    reactionRate N V n r • (conc V (jump N r n) - conc V n)
      = (reactionRate N V n r / V) • WithLp.toLp 2 (N.reactionVector r) := by
  by_cases h : reactionRate N V n r = 0
  · simp [h]
  have hle := reactant_le_of_reactionRate_ne_zero h
  ext s
  simp only [conc, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, cast_jump hle]
  ring

omit [DecidableEq σ] [Fintype ρ] in
private theorem reactionRate_mul_normSq (N : Network σ ρ) (hV : 0 < V) (n : σ → ℕ) (r : ρ) :
    reactionRate N V n r * ‖conc V (jump N r n) - conc V n‖ ^ 2
      = reactionRate N V n r / V * ‖WithLp.toLp 2 (N.reactionVector r)‖ ^ 2 / V := by
  by_cases h : reactionRate N V n r = 0
  · simp [h]
  have h1 := congrArg (‖·‖) (reactionRate_smul_sub N V n r)
  simp only [norm_smul, Real.norm_of_nonneg (reactionRate_nonneg hV.le n r),
    Real.norm_of_nonneg (div_nonneg (reactionRate_nonneg (N := N) hV.le n r) hV.le)] at h1
  have h2 : ‖conc V (jump N r n) - conc V n‖ = ‖WithLp.toLp 2 (N.reactionVector r)‖ / V := by
    refine mul_left_cancel₀ h (h1.trans ?_)
    ring
  rw [h2]
  ring

/-- On concentrations below `B` the drift and the dispersion of the process are those of mass
action and `0`, up to `O(1/V)`. -/
private theorem exists_drift_dispersion_bound (N : Network σ ρ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C₁ C₂ : ℝ, ∀ V : ℝ, 0 < V → ∀ S : Finset (σ → ℕ),
      (∀ n ∈ S, ∀ r, reactionRate N V n r ≠ 0 → jump N r n ∈ S) →
      (∀ n ∈ S, ∀ s, (n s : ℝ) / V ≤ B) → ∀ n : S,
        ‖drift (countingRates N V S) (fun n => conc V n.1) n
            - WithLp.toLp 2 (N.massActionField (conc V n.1).ofLp)‖ ≤ C₁ / V ∧
          dispersion (countingRates N V S) (fun n => conc V n.1) n ≤ C₂ / V := by
  set A : ρ → ℕ := fun r => ∑ s, N.reactant r s with hA
  set w : ρ → ℝ := fun r => ‖WithLp.toLp 2 (N.reactionVector r)‖ with hw
  refine ⟨∑ r, N.rate r * (B ^ A r * (A r : ℝ) ^ 2) * w r, ∑ r, N.rate r * B ^ A r * w r ^ 2,
    fun V hV S hS hbox n => ⟨?_, ?_⟩⟩
  · have hdrift : drift (countingRates N V S) (fun n => conc V n.1) n
        = ∑ r, (reactionRate N V n r / V) • WithLp.toLp 2 (N.reactionVector r) := by
      rw [drift, sum_countingRates hS n fun n => conc V n]
      exact sum_congr rfl fun r _ => reactionRate_smul_sub N V n r
    have hfield : WithLp.toLp 2 (N.massActionField (conc V n.1).ofLp)
        = ∑ r, N.massActionRate (conc V n.1).ofLp r • WithLp.toLp 2 (N.reactionVector r) := by
      ext s
      simp [Network.massActionField]
    rw [hdrift, hfield, ← sum_sub_distrib, sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [reactionRate_div hV.ne', Network.massActionRate, ← mul_sub, abs_mul,
      abs_of_pos (N.rate_pos r), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (abs_prod_descFactorial_div_sub_prod_pow_le n.1
      (N.reactant r) hV hB (hbox n.1 n.2)) (N.rate_pos r).le
  · have hdisp : dispersion (countingRates N V S) (fun n => conc V n.1) n
        = ∑ r, reactionRate N V n r * ‖conc V (jump N r n) - conc V n.1‖ ^ 2 := by
      have h := sum_countingRates hS n fun k => ‖conc V k - conc V n.1‖ ^ 2
      simpa [dispersion] using h
    rw [hdisp, sum_div]
    refine sum_le_sum fun r _ => ?_
    rw [reactionRate_mul_normSq N hV]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hV.le
    rw [reactionRate_div hV.ne']
    refine mul_le_mul_of_nonneg_left ?_ (N.rate_pos r).le
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun s _ => by positivity) fun s _ => ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hbox n.1 n.2 s) _)
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _)
      (pow_nonneg hV.le _)

omit [DecidableEq σ] in
/-- The field of mass action is Lipschitz continuous, in the Euclidean norm, on concentrations
between `-B` and `B`. -/
private theorem exists_lipschitz_massActionField (N : Network σ ρ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ≥0, ∀ x y : EuclideanSpace ℝ σ, (∀ s, |x s| ≤ B) → (∀ s, |y s| ≤ B) →
      ‖WithLp.toLp 2 (N.massActionField x.ofLp) - WithLp.toLp 2 (N.massActionField y.ofLp)‖
        ≤ K * ‖x - y‖ := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : σ => ℝ with he
  have hG : ContDiff ℝ 1 fun x => e.symm (N.massActionField (e x)) :=
    e.symm.contDiff.comp (N.contDiff_massActionField.comp e.contDiff)
  obtain ⟨K, hK⟩ := hG.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ σ) (Fintype.card σ * B))
  have hmem : ∀ x : EuclideanSpace ℝ σ, (∀ s, |x s| ≤ B) →
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) (Fintype.card σ * B) := fun x hx => by
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (sum_le_card_nsmul univ _ (B ^ 2) fun s _ => ?_).trans ?_
    · exact sq_le_sq' (abs_le.1 (hx s)).1 (abs_le.1 (hx s)).2
    · rw [nsmul_eq_mul, card_univ, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast Nat.le_self_pow two_ne_zero _
  refine ⟨K, fun x y hx hy => ?_⟩
  have h := hK.dist_le_mul x (hmem x hx) y (hmem y hy)
  rwa [dist_eq_norm, dist_eq_norm] at h

/-- **The theorem of Kurtz for reaction networks with a conserved mass**: if `c` obeys the law of
mass action and the jump processes of the volumes `V ≥ 1`, with mass at most `M₀ V`, start with
`E|n/V - c(0)|² ≤ C₀/V`, then `E|n(t)/V - c(t)|² ≤ C/V` for all `t ∈ [0, T]`, with a constant `C`
that does not depend on `V`. -/
theorem kurtz_massAction (hN : IsConservedMass N m) (hc : N.ObeysMassAction c)
    (hc0 : ∀ s, 0 ≤ c 0 s) (M₀ C₀ T : ℝ) :
    ∃ C : ℝ, ∀ V : ℝ, 1 ≤ V → ∀ p : ℝ → massStates m (M₀ * V) → ℝ,
      SolvesMasterEquation (fun _ => countingRates N V (massStates m (M₀ * V))) p (Icc 0 T) →
      IsDistribution (p 0) →
      ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c 0 s) ^ 2 ≤ C₀ / V →
      ∀ t ∈ Icc 0 T, ∑ n, p t n * ∑ s, ((n.1 s : ℝ) / V - c t s) ^ 2 ≤ C / V := by
  set μ : ℝ := ∑ u, m u * c 0 u with hμ
  have hμ0 : 0 ≤ μ := sum_nonneg fun u _ => mul_nonneg (hN.1 u).le (hc0 u)
  set B : ℝ := 1 + ∑ s, (|M₀| + μ) / m s with hBdef
  have hterm : ∀ s, 0 ≤ (|M₀| + μ) / m s := fun s =>
    div_nonneg (add_nonneg (abs_nonneg _) hμ0) (hN.1 s).le
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun s _ => hterm s)
  have hBs : ∀ s, (|M₀| + μ) / m s ≤ B := fun s =>
    (single_le_sum (fun u _ => hterm u) (mem_univ s)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C₁, C₂, hbound⟩ := exists_drift_dispersion_bound N hB
  obtain ⟨K, hK⟩ := exists_lipschitz_massActionField N (zero_le_one.trans hB)
  refine ⟨(C₀ + T * (C₁ ^ 2 + C₂)) * exp ((2 * K + 1) * T), fun V hV p hp h0 hinit t ht => ?_⟩
  have hV0 : 0 < V := one_pos.trans_le hV
  have hS : ∀ n ∈ massStates m (M₀ * V), ∀ r, reactionRate N V n r ≠ 0 →
      jump N r n ∈ massStates m (M₀ * V) := fun n hn r hr =>
    jump_mem_massStates hN hn hr
  have hbox : ∀ n ∈ massStates m (M₀ * V), ∀ s, (n s : ℝ) / V ≤ B := fun n hn s => by
    rw [mem_massStates hN.1] at hn
    have h1 : m s * n s ≤ |M₀| * V :=
      ((single_le_sum (f := fun s => m s * (n s : ℝ))
        (fun u _ => mul_nonneg (hN.1 u).le (Nat.cast_nonneg _)) (mem_univ s)).trans hn).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hV0.le)
    refine le_trans ?_ (hBs s)
    rw [div_le_iff₀ hV0, div_mul_eq_mul_div, le_div_iff₀' (hN.1 s)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hμ0) hV0.le)
  have hcbox : ∀ t, 0 ≤ t → ∀ s, |c t s| ≤ B := fun t ht s => by
    rw [abs_of_nonneg (hc.nonneg hc0 ht s)]
    refine (le_of_obeysMassAction hN hc hc0 ht s).trans (le_trans ?_ (hBs s))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (hN.1 s).le
  have hnorm : ∀ (t : ℝ) (n : σ → ℕ),
      ‖conc V n - WithLp.toLp 2 (c t)‖ ^ 2 = ∑ s, ((n s : ℝ) / V - c t s) ^ 2 := fun t n => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => WithLp.toLp 2 (c t))
      (WithLp.toLp 2 (N.massActionField (WithLp.toLp 2 (c t)).ofLp)) (Icc 0 T) t := fun t ht =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : σ => ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
      ((hc t ht.1).mono Icc_subset_Ici_self)
  have hL : ∀ t ∈ Icc 0 T, ∀ n : massStates m (M₀ * V),
      ⟪conc V n.1 - WithLp.toLp 2 (c t),
          WithLp.toLp 2 (N.massActionField (conc V n.1).ofLp)
            - WithLp.toLp 2 (N.massActionField (WithLp.toLp 2 (c t)).ofLp)⟫
        ≤ K * ‖conc V n.1 - WithLp.toLp 2 (c t)‖ ^ 2 := fun t ht n => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (hK _ _ (fun s => ?_) (hcbox t ht.1)) (norm_nonneg _)
    change |(n.1 s : ℝ) / V| ≤ B
    rw [abs_of_nonneg (by positivity)]
    exact hbox n.1 n.2 s
  have key := meanSquare_error_le (isRateMatrix_countingRates hV0.le _) hp h0
    (X := fun n : massStates m (M₀ * V) => conc V n.1)
    (F := fun y => WithLp.toLp 2 (N.massActionField y.ofLp)) hx
    (fun n => (hbound V hV0 _ hS hbox n).1) (fun n => (hbound V hV0 _ hS hbox n).2) hL
    (by positivity) ht
  simp only [hnorm] at key
  refine key.trans ?_
  -- all terms are of order `1/V`
  have hC₂ : 0 ≤ C₂ / V := by
    obtain ⟨n, -, -⟩ := exists_ne_zero_of_sum_ne_zero
      (h0.sum_eq_one.symm ▸ one_ne_zero : ∑ n, p 0 n ≠ 0)
    refine le_trans (sum_nonneg fun k _ => ?_) (hbound V hV0 _ hS hbox n).2
    exact mul_nonneg (sum_nonneg fun r _ => by
      split_ifs
      exacts [reactionRate_nonneg hV0.le _ _, le_rfl]) (sq_nonneg _)
  have hsq : (C₁ / V) ^ 2 ≤ C₁ ^ 2 / V := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hV0 (le_self_pow₀ hV two_ne_zero)
  have hsum : (C₁ / V) ^ 2 + C₂ / V ≤ (C₁ ^ 2 + C₂) / V := by
    rw [add_div]
    exact add_le_add hsq le_rfl
  have htot : ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c 0 s) ^ 2
      + t * ((C₁ / V) ^ 2 + C₂ / V) ≤ (C₀ + T * (C₁ ^ 2 + C₂)) / V := by
    rw [add_div, mul_div_assoc]
    exact add_le_add hinit (mul_le_mul ht.2 hsum (add_nonneg (sq_nonneg _) hC₂)
      (ht.1.trans ht.2))
  have h00 : 0 ≤ ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c 0 s) ^ 2 :=
    sum_nonneg fun n _ => mul_nonneg (h0.nonneg n) (sum_nonneg fun s _ => sq_nonneg _)
  have hlhs := add_nonneg h00 (mul_nonneg ht.1 (add_nonneg (sq_nonneg (C₁ / V)) hC₂))
  have hexp : exp ((2 * K + 1) * t) ≤ exp ((2 * K + 1) * T) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  rw [mul_div_right_comm]
  exact mul_le_mul htot hexp (exp_pos _).le (hlhs.trans htot)

/-- **Deviations are rare**: under the assumptions of `kurtz_massAction`, the probability that
`|n(t)/V - c(t)| ≥ δ` is at most `C/(V δ²)`. -/
theorem probability_massAction_le (hN : IsConservedMass N m) (hc : N.ObeysMassAction c)
    (hc0 : ∀ s, 0 ≤ c 0 s) (M₀ C₀ T : ℝ) :
    ∃ C : ℝ, ∀ V : ℝ, 1 ≤ V → ∀ p : ℝ → massStates m (M₀ * V) → ℝ,
      SolvesMasterEquation (fun _ => countingRates N V (massStates m (M₀ * V))) p (Icc 0 T) →
      IsDistribution (p 0) →
      ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c 0 s) ^ 2 ≤ C₀ / V →
      ∀ t ∈ Icc 0 T, ∀ δ > 0,
        ∑ n with δ ^ 2 ≤ ∑ s, ((n.1 s : ℝ) / V - c t s) ^ 2, p t n ≤ C / V / δ ^ 2 := by
  obtain ⟨C, hC⟩ := kurtz_massAction hN hc hc0 M₀ C₀ T
  refine ⟨C, fun V hV p hp h0 hinit t ht δ hδ => ?_⟩
  have hV0 : 0 < V := one_pos.trans_le hV
  have hd := isDistribution_of_solves
    (r := fun _ => countingRates N V (massStates m (M₀ * V)))
    (fun _ _ => continuousOn_const) (fun _ _ => isRateMatrix_countingRates hV0.le _) hp h0 t ht
  refine le_trans ?_ (div_le_div_of_nonneg_right (hC V hV p hp h0 hinit t ht) (sq_nonneg δ))
  rw [le_div_iff₀ (pow_pos hδ 2), sum_mul]
  refine (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (mem_filter.1 hn).2
    (hd.nonneg n)).trans ?_
  exact sum_le_univ_sum_of_nonneg fun n =>
    mul_nonneg (hd.nonneg n) (sum_nonneg fun s _ => sq_nonneg _)

/-- **The processes of the theorem exist**: for every nonnegative concentration `c₀` and every
volume `V ≥ 1` there is a counting process that starts with `n = ⌊V c₀⌋`. -/
theorem exists_countingProcess_near (hN : IsConservedMass N m) (hc₀ : ∀ s, 0 ≤ c₀ s)
    (hV : 1 ≤ V) :
    ∃ p : ℝ → massStates m ((∑ s, m s * c₀ s) * V) → ℝ,
      SolvesMasterEquation
        (fun _ => countingRates N V (massStates m ((∑ s, m s * c₀ s) * V))) p (Ici 0) ∧
      (∀ t, 0 ≤ t → IsDistribution (p t)) ∧
      ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c₀ s) ^ 2 ≤ Fintype.card σ / V := by
  have hV0 : 0 < V := one_pos.trans_le hV
  set n₀ : σ → ℕ := fun s => ⌊V * c₀ s⌋₊ with hn₀
  have hfloor : ∀ s, (n₀ s : ℝ) ≤ V * c₀ s := fun s => Nat.floor_le (mul_nonneg hV0.le (hc₀ s))
  have hmem : n₀ ∈ massStates m ((∑ s, m s * c₀ s) * V) := by
    rw [mem_massStates hN.1, sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [mul_assoc, mul_comm (c₀ s)]
    exact mul_le_mul_of_nonneg_left (hfloor s) (hN.1 s).le
  set p₀ : massStates m ((∑ s, m s * c₀ s) * V) → ℝ := Pi.single ⟨n₀, hmem⟩ 1 with hp₀
  have h₀ : IsDistribution p₀ := ⟨fun n => by
    rw [hp₀, Pi.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl], by simp [hp₀]⟩
  obtain ⟨p, h0, hp, hd⟩ := exists_countingProcess (N := N) hV0.le _ h₀
  refine ⟨p, hp, hd, ?_⟩
  have hsq : ∀ s, ((n₀ s : ℝ) / V - c₀ s) ^ 2 ≤ 1 / V := fun s => by
    have h1 : V * c₀ s < n₀ s + 1 := Nat.lt_floor_add_one _
    have h2 : |(n₀ s : ℝ) / V - c₀ s| ≤ 1 / V := by
      have h3 : (n₀ s : ℝ) / V - c₀ s = (n₀ s - V * c₀ s) / V := by
        field_simp
      rw [h3, abs_div, abs_of_pos hV0]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hV0.le
      · linarith
      · linarith [hfloor s]
    have h4 : 1 / V ≤ 1 := (div_le_one hV0).2 hV
    rw [← sq_abs, sq]
    exact (mul_le_mul h2 (h2.trans h4) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have heval : ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c₀ s) ^ 2
      = ∑ s, ((n₀ s : ℝ) / V - c₀ s) ^ 2 := by
    rw [h0, hp₀, sum_eq_single ⟨n₀, hmem⟩]
    · rw [Pi.single_eq_same, one_mul]
    · exact fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [heval]
  refine (sum_le_sum fun s _ => hsq s).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]

/-- **The mean concentrations tend to the solution of mass action** for `V → ∞`. -/
theorem tendsto_meanConcentration (hN : IsConservedMass N m) (hc : N.ObeysMassAction c)
    (hc0 : ∀ s, 0 ≤ c 0 s) {M₀ C₀ : ℝ} {V : ℕ → ℝ} (hV : ∀ k, 1 ≤ V k)
    (hVt : Tendsto V atTop atTop) (p : ∀ k, ℝ → massStates m (M₀ * V k) → ℝ)
    (hp : ∀ k, SolvesMasterEquation
      (fun _ => countingRates N (V k) (massStates m (M₀ * V k))) (p k) (Ici 0))
    (h0 : ∀ k, IsDistribution (p k 0))
    (hinit : ∀ k, ∑ n, p k 0 n * ∑ s, ((n.1 s : ℝ) / V k - c 0 s) ^ 2 ≤ C₀ / V k)
    {t : ℝ} (ht : 0 ≤ t) (s : σ) :
    Tendsto (fun k => ∑ n, p k t n * ((n.1 s : ℝ) / V k)) atTop (𝓝 (c t s)) := by
  obtain ⟨C, hC⟩ := kurtz_massAction hN hc hc0 M₀ C₀ t
  have hsq : ∀ k, (∑ n, p k t n * ((n.1 s : ℝ) / V k) - c t s) ^ 2 ≤ C / V k := fun k => by
    have hV0 : 0 < V k := one_pos.trans_le (hV k)
    have hpt : SolvesMasterEquation
        (fun _ => countingRates N (V k) (massStates m (M₀ * V k))) (p k) (Icc 0 t) :=
      fun u hu n => (hp k u hu.1 n).mono Icc_subset_Ici_self
    have hd := isDistribution_of_solves_Ici (isRateMatrix_countingRates hV0.le _) (hp k) (h0 k) ht
    have hmean : ∑ n, p k t n * ((n.1 s : ℝ) / V k) - c t s
        = ∑ n, p k t n * ((n.1 s : ℝ) / V k - c t s) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd.sum_eq_one, one_mul]
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun n => p k t n * ((n.1 s : ℝ) / V k - c t s)) (f := fun n => p k t n)
      (g := fun n => p k t n * ((n.1 s : ℝ) / V k - c t s) ^ 2) (fun n _ => hd.nonneg n)
      (fun n _ => mul_nonneg (hd.nonneg n) (sq_nonneg _)) (fun n _ => le_of_eq (by ring))
    rw [hd.sum_eq_one, one_mul] at hcs
    rw [hmean]
    refine hcs.trans (le_trans (sum_le_sum fun n _ => ?_)
      (hC (V k) (hV k) (p k) hpt (h0 k) (hinit k) t ⟨ht, le_rfl⟩))
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun s => ((n.1 s : ℝ) / V k - c t s) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s))
      (hd.nonneg n)
  have hlim : Tendsto (fun k => (∑ n, p k t n * ((n.1 s : ℝ) / V k) - c t s) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hsq (tendsto_const_nhds.div_atTop hVt)
  have habs := hlim.sqrt
  simp only [sqrt_sq_eq_abs, sqrt_zero] at habs
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs)

/-- **Every limit of the mean concentrations obeys the law of mass action**: if the processes of
volumes `V_k → ∞` start near `c₀` and `d t` is the limit of their mean concentrations at every time
`t ≥ 0`, then `d` obeys mass action and starts at `c₀`. -/
theorem obeysMassAction_of_tendsto_meanConcentration (hN : IsConservedMass N m)
    (hc₀ : ∀ s, 0 ≤ c₀ s) {M₀ C₀ : ℝ} {V : ℕ → ℝ} (hV : ∀ k, 1 ≤ V k)
    (hVt : Tendsto V atTop atTop) (p : ∀ k, ℝ → massStates m (M₀ * V k) → ℝ)
    (hp : ∀ k, SolvesMasterEquation
      (fun _ => countingRates N (V k) (massStates m (M₀ * V k))) (p k) (Ici 0))
    (h0 : ∀ k, IsDistribution (p k 0))
    (hinit : ∀ k, ∑ n, p k 0 n * ∑ s, ((n.1 s : ℝ) / V k - c₀ s) ^ 2 ≤ C₀ / V k)
    {d : ℝ → σ → ℝ} (hd : ∀ t, 0 ≤ t → ∀ s,
      Tendsto (fun k => ∑ n, p k t n * ((n.1 s : ℝ) / V k)) atTop (𝓝 (d t s))) :
    N.ObeysMassAction d ∧ d 0 = c₀ := by
  obtain ⟨c, hc0, hc⟩ := exists_obeysMassAction_of_conservedMass hN hc₀
  subst hc0
  have heq : EqOn d c (Ici 0) := fun t ht => funext fun s =>
    tendsto_nhds_unique (hd t ht s)
      (tendsto_meanConcentration hN hc hc₀ hV hVt p hp h0 hinit ht s)
  refine ⟨fun t ht => ?_, heq self_mem_Ici⟩
  rw [heq ht]
  exact (hc t ht).congr heq (heq ht)

end PhysicsMath.StatisticalMechanics.PopulationProcesses
