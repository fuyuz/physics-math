module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.NearEquilibrium

/-!
# Fluctuation–dissipation for two counters

Count the jumps of a jump process with several counters at once, `J a` with the increments `d a`.
In equilibrium the covariance of two of them grows at the rate `2 L a b`, where `L` is the Onsager
matrix: the linear response to the forces is fixed by the fluctuations without forces.

## Physical assumptions
Those of `NearEquilibrium.lean`. The process runs without forces and starts in the canonical
distribution.

## Main definitions
- `counterMean r d p g t`: `E[g(J_t)]`
- `counterCovariance r d p a b t`: `E[J a J b] - E[J a] E[J b]` at the time `t`

## Main results
- `counterCovariance_eq`: the covariance by polarization of variances
- `tendsto_counterCovariance_div`: **`Cov (J a, J b) / t → 2 L a b`**

## References
- L. Onsager, *Reciprocal relations in irreversible processes. II*, Phys. Rev. **38**, 2265 (1931)
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical FluctuationTheorems Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]

/-- The expectation value `E[g(J_t)]` of a function of the counter, for the jump process that starts
with the distribution `p`. -/
noncomputable def counterMean {M : Type*} [AddCommMonoid M] (r : ι → ι → ℝ) (d : ι → ι → M)
    (p : ι → ℝ) (g : M → ℝ) (t : ℝ) : ℝ :=
  ∑ i, counterExpectation r (clockRate r) d p g t i

/-- The covariance at the time `t` of the counters with the increments `d a` and `d b`, which count
along the same trajectory. -/
noncomputable def counterCovariance (r : ι → ι → ℝ) (d : α → ι → ι → ℝ) (p : ι → ℝ) (a b : α)
    (t : ℝ) : ℝ :=
  counterMean r (fun i j c => d c i j) p (fun J => J a * J b) t
    - counterMean r (fun i j c => d c i j) p (fun J => J a) t
      * counterMean r (fun i j c => d c i j) p (fun J => J b) t

variable {r : ι → ι → ℝ} {p : ι → ℝ}

/-- A counter that is an additive function of another one counts its values along every
trajectory. -/
theorem counterMean_comp {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (ℓ : M →+ N)
    (d : ι → ι → M) (g : N → ℝ) (t : ℝ) :
    counterMean r (fun i j => ℓ (d i j)) p g t = counterMean r d p (fun y => g (ℓ y)) t := by
  have h : ∀ (n : ℕ) (x : Fin (n + 1) → ι),
      jumpCount (fun i j => ℓ (d i j)) x = ℓ (jumpCount d x) := fun n x => by
    rw [jumpCount, jumpCount, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    exacts [(map_zero ℓ).symm, rfl]
  simp only [counterMean, counterExpectation, stepExpectation, h]

/-- The expectation value is linear in the function of the counter. -/
private theorem counterMean_polarization {M : Type*} [NormedAddCommGroup M] (d : ι → ι → M)
    {g g₁ g₂ g₃ : M → ℝ} (h1 : HasExpGrowth g₁) (h2 : HasExpGrowth g₂) (h3 : HasExpGrowth g₃)
    (h : ∀ y, g y = (2 : ℝ)⁻¹ * g₁ y + (-2 : ℝ)⁻¹ * g₂ y + (-2 : ℝ)⁻¹ * g₃ y) (t : ℝ) :
    counterMean r d p g t = (counterMean r d p g₁ t - counterMean r d p g₂ t
      - counterMean r d p g₃ t) / 2 := by
  have e : ∀ i, counterExpectation r (clockRate r) d p g t i
      = (2 : ℝ)⁻¹ * counterExpectation r (clockRate r) d p g₁ t i
        + (-2 : ℝ)⁻¹ * counterExpectation r (clockRate r) d p g₂ t i
        + (-2 : ℝ)⁻¹ * counterExpectation r (clockRate r) d p g₃ t i := fun i => by
    have b1 := isGeometricBound_stepExpectation r (clockRate r) d p h1 i
    have b2 := isGeometricBound_stepExpectation r (clockRate r) d p h2 i
    have b3 := isGeometricBound_stepExpectation r (clockRate r) d p h3 i
    have es : ∀ n, stepExpectation r (clockRate r) d p g n i
        = (2 : ℝ)⁻¹ * stepExpectation r (clockRate r) d p g₁ n i
          + (-2 : ℝ)⁻¹ * stepExpectation r (clockRate r) d p g₂ n i
          + (-2 : ℝ)⁻¹ * stepExpectation r (clockRate r) d p g₃ n i := fun n => by
      simp only [stepExpectation, Finset.mul_sum, ← Finset.sum_add_distrib, h]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [counterExpectation, es]
    rw [poissonAverage_add ((b1.const_mul _).add (b2.const_mul _)) (b3.const_mul _),
      poissonAverage_add (b1.const_mul _) (b2.const_mul _), poissonAverage_const_mul,
      poissonAverage_const_mul, poissonAverage_const_mul]
  simp only [counterMean, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The covariance by polarization**: `Cov (J a, J b)` is half of
`Var (J a + J b) - Var (J a) - Var (J b)`. -/
theorem counterCovariance_eq (d : α → ι → ι → ℝ) (a b : α) (t : ℝ) :
    counterCovariance r d p a b t
      = (accumulatedVariance (currentMoment r (fun i j => d a i j + d b i j) p 1)
            (currentMoment r (fun i j => d a i j + d b i j) p 2) t
          - accumulatedVariance (currentMoment r (d a) p 1) (currentMoment r (d a) p 2) t
          - accumulatedVariance (currentMoment r (d b) p 1) (currentMoment r (d b) p 2) t) / 2 := by
  set D : ι → ι → α → ℝ := fun i j c => d c i j with hD
  set ea : (α → ℝ) →+ ℝ := Pi.evalAddMonoidHom (fun _ => ℝ) a with hea
  set eb : (α → ℝ) →+ ℝ := Pi.evalAddMonoidHom (fun _ => ℝ) b with heb
  have hsq : ∀ (ℓ : (α → ℝ) →+ ℝ) (K : ℝ), 0 ≤ K → (∀ y, |ℓ y| ≤ K * ‖y‖) →
      HasExpGrowth fun y => ℓ y ^ 2 := fun ℓ K hK hℓ => by
    refine ⟨2, K, fun y => ?_⟩
    have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hK (norm_nonneg y))
    have h' : ℓ y ^ 2 ≤ (K * ‖y‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hℓ y) 2
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith [mul_nonneg hK (norm_nonneg y)]
  have hn : ∀ (c : α) (y : α → ℝ), |y c| ≤ ‖y‖ := fun c y => norm_le_pi_norm y c
  have hga := hsq ea 1 zero_le_one fun y => by simpa [hea] using hn a y
  have hgb := hsq eb 1 zero_le_one fun y => by simpa [heb] using hn b y
  have hgab := hsq (ea + eb) 2 zero_le_two fun y => by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hn a y) (hn b y))
  have hprod := counterMean_polarization (r := r) (p := p) D (g := fun J => J a * J b)
    hgab hga hgb (fun y => by
      simp only [AddMonoidHom.add_apply, hea, heb, Pi.evalAddMonoidHom_apply]
      ring) t
  have m : ∀ (ℓ : (α → ℝ) →+ ℝ) (c : ι → ι → ℝ), (∀ i j, c i j = ℓ (D i j)) → ∀ k : ℕ,
      ∑ i, currentMoment r c p k t i = counterMean r D p (fun y => ℓ y ^ k) t := by
    intro ℓ c hc k
    have e : c = fun i j => ℓ (D i j) := funext fun i => funext fun j => hc i j
    rw [← counterMean_comp ℓ D (fun y => y ^ k), ← e]
    simp only [currentMoment, counterMean]
  have ma := m ea (d a) fun _ _ => rfl
  have mb := m eb (d b) fun _ _ => rfl
  have mab := m (ea + eb) (fun i j => d a i j + d b i j) fun _ _ => rfl
  have h1 : counterMean r D p (fun J => J a) t = ∑ i, currentMoment r (d a) p 1 t i := by
    rw [ma]
    simp only [pow_one, hea, Pi.evalAddMonoidHom_apply]
  have h2 : counterMean r D p (fun J => J b) t = ∑ i, currentMoment r (d b) p 1 t i := by
    rw [mb]
    simp only [pow_one, heb, Pi.evalAddMonoidHom_apply]
  have h3 : ∑ i, currentMoment r (fun i j => d a i j + d b i j) p 1 t i
      = (∑ i, currentMoment r (d a) p 1 t i) + ∑ i, currentMoment r (d b) p 1 t i := by
    have hg : ∀ (ℓ : (α → ℝ) →+ ℝ) (K : ℝ), 0 ≤ K → (∀ y, |ℓ y| ≤ K * ‖y‖) →
        HasExpGrowth fun y => ℓ y := fun ℓ K hK hℓ => by
      refine ⟨1, K, fun y => (hℓ y).trans ?_⟩
      rw [one_mul]
      linarith [Real.add_one_le_exp (K * ‖y‖)]
    have ga := hg ea 1 zero_le_one fun y => by simpa [hea] using hn a y
    have gb := hg eb 1 zero_le_one fun y => by simpa [heb] using hn b y
    rw [mab, ma, mb]
    simp only [pow_one, AddMonoidHom.add_apply, counterMean, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have b1 := isGeometricBound_stepExpectation r (clockRate r) D p ga i
    have b2 := isGeometricBound_stepExpectation r (clockRate r) D p gb i
    have es : ∀ n, stepExpectation r (clockRate r) D p (fun y => ea y + eb y) n i
        = stepExpectation r (clockRate r) D p (fun y => ea y) n i
          + stepExpectation r (clockRate r) D p (fun y => eb y) n i := fun n => by
      simp only [stepExpectation, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [counterExpectation, es]
    rw [poissonAverage_add b1 b2]
  rw [counterCovariance, ← hD, hprod, h1, h2]
  simp only [accumulatedVariance, h3, ma, mb, mab]
  ring

variable {β : ℝ} {E : ι → ℝ} {d : α → ι → ι → ℝ} {s : (α → ℝ) → ι → ι → ℝ}

/-- **Fluctuation–dissipation**: in equilibrium the covariance of the counters `a` and `b` grows at
the rate `2 L a b`. -/
theorem IsNearEquilibrium.tendsto_counterCovariance_div [Nonempty ι] [DecidableEq α]
    (h : IsNearEquilibrium β E d s) (a b : α) :
    Tendsto (fun t => counterCovariance (s 0) d (canonical E β) a b t / t) atTop
      (𝓝 (2 * onsagerCoefficient s d a b)) := by
  obtain ⟨f, hf⟩ := h.exists_isPoissonSolution
  have hr := h.rate.self_of_nhds
  have hπ := isDistribution_canonical E β
  have hst := h.isStationaryDistribution_canonical
  have hvar : ∀ (c : ι → ι → ℝ) (g : ι → ℝ), (∀ i j, c j i = -c i j) →
      IsPoissonSolution (s 0) c (canonical E β) g →
      Tendsto (fun t => accumulatedVariance (currentMoment (s 0) c (canonical E β) 1)
        (currentMoment (s 0) c (canonical E β) 2) t / t) atTop
        (𝓝 (currentVariance (s 0) (canonical E β) c g)) := fun c g hc hg =>
    tendsto_variance_div hr h.irreducible hπ hst hc hg (isCurrentMoments_currentMoment hst _)
  have hab : IsPoissonSolution (s 0) (fun i j => d a i j + d b i j) (canonical E β)
      (fun i => f a i + f b i) := fun i => by
    have hm : meanCurrent (s 0) (canonical E β) (fun i j => d a i j + d b i j)
        = meanCurrent (s 0) (canonical E β) (d a) + meanCurrent (s 0) (canonical E β) (d b) := by
      simp only [h.meanCurrent_zero, add_zero]
    rw [hm, ← hf a i, ← hf b i, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hanti : ∀ i j, d a j i + d b j i = -(d a i j + d b i j) := fun i j => by
    rw [h.antisymm a, h.antisymm b, neg_add]
  have hlim := (((hvar _ _ hanti hab).sub (hvar _ _ (h.antisymm a) (hf a))).sub
    (hvar _ _ (h.antisymm b) (hf b))).div_const 2
  have hV : (currentVariance (s 0) (canonical E β) (fun i j => d a i j + d b i j)
          (fun i => f a i + f b i)
        - currentVariance (s 0) (canonical E β) (d a) (f a)
        - currentVariance (s 0) (canonical E β) (d b) (f b)) / 2
      = 2 * onsagerCoefficient s d a b := by
    rw [h.onsagerCoefficient_eq hf, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    simp only [currentVariance, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hV] at hlim
  refine hlim.congr fun t => ?_
  rw [counterCovariance_eq]
  ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
