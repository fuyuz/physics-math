module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.CountingProcess
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Postulates

/-!
# Networks with linear rates: mean and fluctuations

If every reaction consumes at most one molecule, the rates are affine functions of the numbers of
molecules. Then the mean concentrations obey the law of mass action exactly, in every volume, and
the covariance matrix `Σ` of the concentrations obeys the linear equation
`Σ' = J Σ + Σ Jᵀ + (1/V) D`, where `J` is the Jacobian of mass action and
`D = ∑ᵣ vᵣ νᵣ νᵣᵀ` collects the jumps. So the fluctuations are of order `1/√V`.

## Physical assumptions
The numbers of molecules form a Markov jump process (`StochasticThermodynamics/Postulates.lean`)
with the rates `reactionRate`. A mass is conserved, which makes the set of states finite.

## Main definitions
- `linearJacobian`, `jumpCovariance`, `meanConcentration`, `covarianceMatrix`

## Main results
- `obeysMassAction_meanConcentration`: the means obey mass action
- `hasDerivWithinAt_covarianceMatrix`: the equation of the covariance

Not covered: the covariance for reactions between two molecules, where it is only approximately
given by such an equation (van Kampen's expansion).

## References
- N. G. van Kampen, *A power series expansion of the master equation*, Can. J. Phys. **39**, 551
  (1961)
-/

@[expose] public section

open Finset Set Matrix
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization

variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ] {N : Network σ ρ} {m : σ → ℝ}
  {V M t : ℝ}

omit [DecidableEq σ] [Fintype ρ] in
/-- With at most one reactant molecule the rate of the jump process is `V` times the rate of mass
action at the concentrations `n / V`. -/
theorem reactionRate_eq_mul_massActionRate (V : ℝ) {r : ρ} (hr : ∑ s, N.reactant r s ≤ 1)
    (n : σ → ℕ) :
    reactionRate N V n r = V * N.massActionRate (fun s => (n s : ℝ) / V) r := by
  have h1 : ∀ s, (n s).descFactorial (N.reactant r s) = n s ^ N.reactant r s := fun s => by
    have : N.reactant r s ≤ 1 :=
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)).trans hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
  simp only [reactionRate, Network.massActionRate, h1, Nat.cast_pow, div_pow, prod_div_distrib,
    prod_pow_eq_pow_sum]
  ring

omit [DecidableEq σ] [Fintype ρ] in
/-- With at most one reactant molecule the rate of mass action is an affine function. -/
theorem massActionRate_affine {r : ρ} (hr : ∑ s, N.reactant r s ≤ 1) (x y : σ → ℝ) :
    N.massActionRate x r
      = N.massActionRate y r + ∑ v, N.rate r * N.reactant r v * (x v - y v) := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with h | h
  · have h0 : ∀ s, N.reactant r s = 0 := fun s => (sum_eq_zero_iff.1 h) s (mem_univ s)
    simp [Network.massActionRate, h0]
  · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero)
    have hsplit := add_sum_erase univ (N.reactant r) (mem_univ v)
    have hv1 : N.reactant r v = 1 := by omega
    have h0 : ∀ s, s ≠ v → N.reactant r s = 0 := fun s hs =>
      (sum_eq_zero_iff.1 (by omega : ∑ s ∈ univ.erase v, N.reactant r s = 0)) s
        (mem_erase.2 ⟨hs, mem_univ s⟩)
    have hrate : ∀ z : σ → ℝ, N.massActionRate z r = N.rate r * z v := fun z => by
      rw [Network.massActionRate, prod_eq_single v (fun s _ hs => by simp [h0 s hs])
        (fun h => absurd (Finset.mem_univ v) h), hv1, pow_one]
    rw [hrate, hrate, sum_eq_single v (fun s _ hs => by rw [h0 s hs]; simp)
      (fun h => absurd (Finset.mem_univ v) h), hv1, Nat.cast_one]
    ring

/-- The mean concentrations `E n / V`. -/
noncomputable def meanConcentration (V : ℝ) {S : Finset (σ → ℕ)} (p : ℝ → S → ℝ) (t : ℝ)
    (s : σ) : ℝ :=
  ∑ n, p t n * ((n.1 s : ℝ) / V)

/-- The **covariance matrix** of the concentrations `n / V`. -/
noncomputable def covarianceMatrix (V : ℝ) {S : Finset (σ → ℕ)} (p : ℝ → S → ℝ) (t : ℝ) :
    Matrix σ σ ℝ :=
  Matrix.of fun s u => ∑ n, p t n * (((n.1 s : ℝ) / V - meanConcentration V p t s)
    * ((n.1 u : ℝ) / V - meanConcentration V p t u))

/-- The Jacobian `∂F_s/∂c_v` of mass action for reactions with at most one reactant molecule. -/
noncomputable def linearJacobian (N : Network σ ρ) : Matrix σ σ ℝ :=
  Matrix.of fun s v => ∑ r, N.reactionVector r s * (N.rate r * N.reactant r v)

/-- The matrix `∑ᵣ vᵣ(c) νᵣ νᵣᵀ` of the jumps at the concentrations `c`. -/
noncomputable def jumpCovariance (N : Network σ ρ) (c : σ → ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun s u => ∑ r, N.massActionRate c r * (N.reactionVector r s * N.reactionVector r u)

/-- The rate of change of the mean of a function of the concentrations. -/
private theorem hasDerivWithinAt_mean (hN : IsConservedMass N m)
    (hlin : ∀ r, ∑ s, N.reactant r s ≤ 1) {p : ℝ → massStates m M → ℝ} {S : Set ℝ}
    (hp : SolvesMasterEquation (fun _ => countingRates N V (massStates m M)) p S) (ht : t ∈ S)
    (g : (σ → ℝ) → ℝ) :
    HasDerivWithinAt (fun u => ∑ n, p u n * g fun s => (n.1 s : ℝ) / V)
      (∑ n, p t n * ∑ r, V * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        * (g (fun s => (n.1 s : ℝ) / V + N.reactionVector r s / V)
          - g fun s => (n.1 s : ℝ) / V)) S t := by
  refine (hasDerivWithinAt_expectation hp ht
    fun n => g fun s => (n.1 s : ℝ) / V).congr_deriv (sum_congr rfl fun n _ => ?_)
  congr 1
  have h := sum_countingRates (N := N) (V := V) (S := massStates m M)
    (fun k hk r hr => jump_mem_massStates hN hk hr) n fun k => g fun s => (k s : ℝ) / V
  simp only [smul_eq_mul] at h
  rw [h]
  refine sum_congr rfl fun r _ => ?_
  by_cases h0 : reactionRate N V n r = 0
  · rw [reactionRate_eq_mul_massActionRate V (hlin r)] at h0 ⊢
    rw [h0, zero_mul, zero_mul]
  have hle := reactant_le_of_reactionRate_ne_zero h0
  rw [reactionRate_eq_mul_massActionRate V (hlin r)]
  simp only [cast_jump hle, add_div]

omit [DecidableEq σ] [Fintype ρ] in
/-- The mean of the rate is the rate at the mean, and the mean of rate times concentration has in
addition the covariance. -/
private theorem sum_massActionRate_mul {S : Finset (σ → ℕ)} {p : ℝ → S → ℝ}
    (h1 : ∑ n, p t n = 1) {r : ρ} (hr : ∑ s, N.reactant r s ≤ 1) :
    ∑ n, p t n * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        = N.massActionRate (meanConcentration V p t) r ∧
      ∀ u, ∑ n, p t n * (N.massActionRate (fun s => (n.1 s : ℝ) / V) r * ((n.1 u : ℝ) / V))
        = N.massActionRate (meanConcentration V p t) r * meanConcentration V p t u
          + ∑ v, N.rate r * N.reactant r v * covarianceMatrix V p t v u := by
  set μ := meanConcentration V p t with hμ
  have hcentre : ∀ v, ∑ n, p t n * ((n.1 v : ℝ) / V - μ v) = 0 := fun v => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    exact sub_self _
  have haff := fun n : S => massActionRate_affine (N := N) hr (fun s => (n.1 s : ℝ) / V) μ
  have hmean : ∑ n, p t n * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
      = N.massActionRate μ r := by
    simp only [haff, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
    rw [add_eq_left, sum_comm]
    refine sum_eq_zero fun v _ => ?_
    simp only [mul_left_comm (p t _), ← mul_sum, hcentre v, mul_zero]
  refine ⟨hmean, fun u => ?_⟩
  have hprod : ∀ v, ∑ n, p t n * (((n.1 v : ℝ) / V - μ v) * ((n.1 u : ℝ) / V))
      = covarianceMatrix V p t v u := fun v => by
    have h : ∑ n, p t n * (((n.1 v : ℝ) / V - μ v) * ((n.1 u : ℝ) / V))
        = covarianceMatrix V p t v u
          + (∑ n, p t n * ((n.1 v : ℝ) / V - μ v)) * μ u := by
      rw [covarianceMatrix, of_apply, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [h, hcentre v, zero_mul, add_zero]
  have hterm : ∀ n : S, p t n * (N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        * ((n.1 u : ℝ) / V))
      = N.massActionRate μ r * (p t n * ((n.1 u : ℝ) / V))
        + ∑ v, N.rate r * N.reactant r v
          * (p t n * (((n.1 v : ℝ) / V - μ v) * ((n.1 u : ℝ) / V))) := fun n => by
    rw [haff n, add_mul, mul_add, sum_mul, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun v _ => by ring
  simp only [hterm, sum_add_distrib, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, hprod]
  simp only [hμ, meanConcentration]

/-- **For linear networks the mean concentrations obey the law of mass action exactly**, in every
volume `V > 0`. -/
theorem obeysMassAction_meanConcentration (hN : IsConservedMass N m) (hV : 0 < V)
    (hlin : ∀ r, ∑ s, N.reactant r s ≤ 1) {p : ℝ → massStates m M → ℝ}
    (hp : SolvesMasterEquation (fun _ => countingRates N V (massStates m M)) p (Ici 0))
    (h0 : IsDistribution (p 0)) : N.ObeysMassAction (meanConcentration V p) := by
  intro t ht
  have hd := isDistribution_of_solves_Ici (isRateMatrix_countingRates hV.le _) hp h0 ht
  refine hasDerivWithinAt_pi.mpr fun s => ?_
  refine (hasDerivWithinAt_mean hN hlin hp ht fun x => x s).congr_deriv ?_
  have h : ∀ n : massStates m M, p t n * ∑ r, V
        * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        * ((n.1 s : ℝ) / V + N.reactionVector r s / V - (n.1 s : ℝ) / V)
      = ∑ r, (p t n * N.massActionRate (fun s => (n.1 s : ℝ) / V) r)
        * N.reactionVector r s := fun n => by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    field_simp [hV.ne']
    ring
  simp only [h]
  rw [sum_comm, Network.massActionField]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_mul, (sum_massActionRate_mul hd.sum_eq_one (hlin r)).1]

/-- **The equation of the covariance** `Σ' = J Σ + Σ Jᵀ + (1/V) D` of a linear network. -/
theorem hasDerivWithinAt_covarianceMatrix (hN : IsConservedMass N m) (hV : 0 < V)
    (hlin : ∀ r, ∑ s, N.reactant r s ≤ 1) {p : ℝ → massStates m M → ℝ}
    (hp : SolvesMasterEquation (fun _ => countingRates N V (massStates m M)) p (Ici 0))
    (h0 : IsDistribution (p 0)) (ht : 0 ≤ t) (s u : σ) :
    HasDerivWithinAt (fun τ => covarianceMatrix V p τ s u)
      ((linearJacobian N * covarianceMatrix V p t
        + covarianceMatrix V p t * (linearJacobian N)ᵀ
        + V⁻¹ • jumpCovariance N (meanConcentration V p t)) s u) (Ici 0) t := by
  have hdist := fun τ (hτ : (0 : ℝ) ≤ τ) =>
    isDistribution_of_solves_Ici (isRateMatrix_countingRates hV.le _) hp h0 hτ
  -- covariance as mean of the product minus the product of the means
  have hsplit : ∀ τ ∈ Ici (0 : ℝ), covarianceMatrix V p τ s u
      = ∑ n, p τ n * ((n.1 s : ℝ) / V * ((n.1 u : ℝ) / V))
        - meanConcentration V p τ s * meanConcentration V p τ u := fun τ hτ => by
    set a := meanConcentration V p τ s with ha
    set b := meanConcentration V p τ u with hb
    have h : ∀ n : massStates m M, p τ n * (((n.1 s : ℝ) / V - a) * ((n.1 u : ℝ) / V - b))
        = p τ n * ((n.1 s : ℝ) / V * ((n.1 u : ℝ) / V)) - (p τ n * ((n.1 s : ℝ) / V)) * b
          - a * (p τ n * ((n.1 u : ℝ) / V)) + p τ n * (a * b) := fun n => by ring
    rw [covarianceMatrix, of_apply]
    simp only [← ha, ← hb, h, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      (hdist τ hτ).sum_eq_one]
    have ha' : ∑ n, p τ n * ((n.1 s : ℝ) / V) = a := by rw [ha, meanConcentration]
    have hb' : ∑ n, p τ n * ((n.1 u : ℝ) / V) = b := by rw [hb, meanConcentration]
    rw [ha', hb']
    ring
  have hmean := fun v => hasDerivWithinAt_pi.mp
    (obeysMassAction_meanConcentration hN hV hlin hp h0 t ht) v
  have hsecond := hasDerivWithinAt_mean hN hlin hp (mem_Ici.2 ht) fun x => x s * x u
  refine ((hsecond.sub ((hmean s).mul (hmean u))).congr (fun τ hτ => hsplit τ hτ)
    (hsplit t ht)).congr_deriv ?_
  set μ := meanConcentration V p t with hμ
  set C := covarianceMatrix V p t with hC
  have h : ∀ n : massStates m M, p t n * ∑ r, V
        * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        * (((n.1 s : ℝ) / V + N.reactionVector r s / V)
            * ((n.1 u : ℝ) / V + N.reactionVector r u / V)
          - (n.1 s : ℝ) / V * ((n.1 u : ℝ) / V))
      = ∑ r, ((p t n * (N.massActionRate (fun s => (n.1 s : ℝ) / V) r * ((n.1 s : ℝ) / V)))
            * N.reactionVector r u
          + (p t n * (N.massActionRate (fun s => (n.1 s : ℝ) / V) r * ((n.1 u : ℝ) / V)))
            * N.reactionVector r s
          + (p t n * N.massActionRate (fun s => (n.1 s : ℝ) / V) r)
            * (V⁻¹ * (N.reactionVector r s * N.reactionVector r u))) := fun n => by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    field_simp [hV.ne']
    ring
  have hsum : ∑ n, p t n * ∑ r, V * N.massActionRate (fun s => (n.1 s : ℝ) / V) r
        * (((n.1 s : ℝ) / V + N.reactionVector r s / V)
            * ((n.1 u : ℝ) / V + N.reactionVector r u / V)
          - (n.1 s : ℝ) / V * ((n.1 u : ℝ) / V))
      = ∑ r, ((N.massActionRate μ r * μ s + ∑ v, N.rate r * N.reactant r v * C v s)
            * N.reactionVector r u
          + (N.massActionRate μ r * μ u + ∑ v, N.rate r * N.reactant r v * C v u)
            * N.reactionVector r s
          + N.massActionRate μ r * (V⁻¹ * (N.reactionVector r s * N.reactionVector r u))) := by
    simp only [h]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have hr := sum_massActionRate_mul (V := V) (hdist t ht).sum_eq_one (hlin r)
    simp only [sum_add_distrib, ← sum_mul, hr.1, hr.2, ← hμ, ← hC]
  have hsymm : ∀ a b, C a b = C b a := fun a b => by
    simp only [hC, covarianceMatrix, of_apply, mul_comm (_ - meanConcentration V p t a)]
  have hJe : ∀ a v, linearJacobian N a v
      = ∑ r, N.reactionVector r a * (N.rate r * N.reactant r v) := fun a v => by
    simp [linearJacobian]
  have hJ : ∀ a b, (linearJacobian N * C) a b
      = ∑ r, (∑ v, N.rate r * N.reactant r v * C v b) * N.reactionVector r a := fun a b => by
    simp only [Matrix.mul_apply, hJe, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun v _ => by ring
  have hJt : (C * (linearJacobian N)ᵀ) s u = (linearJacobian N * C) u s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hsymm s]
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [hsum, Matrix.add_apply, Matrix.add_apply, hJt, hJ, hJ, Matrix.smul_apply, jumpCovariance,
    of_apply, smul_eq_mul, mul_sum]
  simp only [Network.massActionField, sum_mul, mul_sum (s := univ) (a := μ s),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hs : ∀ w : σ, ∀ z : ℝ, (∑ v, N.rate r * N.reactant r v * C v w) * z
      = ∑ v, N.rate r * N.reactant r v * C v w * z := fun _ _ => sum_mul _ _ _
  ring_nf
  rw [sum_add_distrib, hs, hs, add_assoc]
  exact congrArg _ (congrArg₂ (· + ·) (sum_congr rfl fun v _ => by ring)
    (sum_congr rfl fun v _ => by ring))

end PhysicsMath.StatisticalMechanics.PopulationProcesses
