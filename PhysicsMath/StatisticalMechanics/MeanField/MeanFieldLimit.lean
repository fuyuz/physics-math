module

public import PhysicsMath.StatisticalMechanics.MeanField.Particles

/-!
# The mean-field limit: from Newton's equations to the Vlasov equation

Consider systems of more and more particles with `x_k'' = (1/N) ∑_l K(x_k - x_l)` and a Lipschitz
continuous force `K`. If the empirical measures of the initial positions and velocities converge to
a probability distribution `f₀` in the transport distance, then at every time the empirical
measures of the solutions of Newton's equations converge to the solution of the Vlasov equation
that starts in `f₀`, uniformly on bounded time intervals, and with the rate
`W₁(μ^N_t, μ_t) ≤ e^{C |t|} W₁(μ^N_0, f₀)`. Such initial data exist for every `f₀` with finite
first moment: almost every sequence of independent samples of `f₀` will do.

## Main results
- `meanFieldLimit`: **the mean-field limit**
- `meanFieldLimit_of_isParticleMotion`: the same from Newton's second and third law
- `propagationOfChaos`: for independent initial data, with probability one
- `ae_tendsto_transportDist_empirical` (in `Mathematics/EmpiricalMeasure.lean`): the hypothesis on
  the initial data holds for independent samples
- `exists_newton_tendsto_vlasov`: there are solutions of Newton's equations that satisfy it

## Not covered
- Singular forces, in particular the Coulomb and Newton potentials without a cut-off, which are the
  physical case of plasmas and galaxies; the Vlasov–Poisson and Vlasov–Maxwell equations.
- Collisions. The estimate holds for a fixed time interval as `N → ∞`; it says nothing about times
  that grow with `N`, on which collisions act and the description fails.
- Landau damping and the long-time behaviour.

## References
- R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. **13** (1979) 115
- W. Braun, K. Hepp, *The Vlasov dynamics and its fluctuations in the 1/N limit of interacting
  classical particles*, Commun. Math. Phys. **56** (1977) 101
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {K : E → E} {L : ℝ≥0}

/-- **The mean-field limit.** Let `x^j, v^j` solve Newton's equations for `n j > 0` particles, and
let the empirical measures of the initial data converge to the probability distribution `f₀` with
finite first moment. Then there is a solution `μ` of the Vlasov equation that starts in `f₀`, and
the empirical measures converge to `μ_t`, uniformly on bounded time intervals, with
`W₁(μ^j_t, μ_t) ≤ e^{C |t|} W₁(μ^j_0, f₀)`. -/
theorem meanFieldLimit (hK : LipschitzWith L K) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : ∀ j, 0 < n j) {x v : (j : ι) → Fin (n j) → ℝ → E}
    (hNewton : ∀ j, IsNewtonSolution K (x j) (v j))
    (f₀ : Measure (E × E)) [IsProbabilityMeasure f₀] (hf : Integrable (fun z => ‖z‖) f₀)
    (h0 : Tendsto (fun j => transportDist (empirical (phasePoints (x j) (v j) 0)) f₀) l (𝓝 0)) :
    ∃ μ : ℝ → Measure (E × E), μ 0 = f₀ ∧ IsVlasovSolution K μ ∧ IsWeakVlasovSolution K μ ∧
      (∀ j t, transportDist (empirical (phasePoints (x j) (v j) t)) (μ t)
        ≤ ENNReal.ofReal (Real.exp (dobrushinRate L * |t|))
          * transportDist (empirical (phasePoints (x j) (v j) 0)) f₀) ∧
      ∀ T : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in l, ∀ t, |t| ≤ T →
        transportDist (empirical (phasePoints (x j) (v j) t)) (μ t) < ε := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨μ, ⟨hμ0, hμ⟩, _⟩ := existsUnique_isVlasovSolution hK hf
  have : IsProbabilityMeasure (μ 0) := by rw [hμ0]; infer_instance
  have hrate : 0 ≤ dobrushinRate L :=
    add_nonneg L.coe_nonneg (le_trans zero_le_one (le_max_left _ _))
  have hest : ∀ j t, transportDist (empirical (phasePoints (x j) (v j) t)) (μ t)
      ≤ ENNReal.ofReal (Real.exp (dobrushinRate L * |t|))
        * transportDist (empirical (phasePoints (x j) (v j) 0)) f₀ := by
    intro j t
    have : Nonempty (Fin (n j)) := ⟨⟨0, hn j⟩⟩
    have h := transportDist_vlasov_le hK ((hNewton j).isVlasovSolution hK (hn j)) hμ t
    rwa [hμ0] at h
  refine ⟨μ, hμ0, hμ, hμ.isWeakVlasovSolution hK, hest, fun T => ?_⟩
  intro ε hε
  set c := ENNReal.ofReal (Real.exp (dobrushinRate L * |T|)) with hc
  have h1 : Tendsto (fun j => c * transportDist (empirical (phasePoints (x j) (v j) 0)) f₀) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [h1.eventually_lt_const hε] with j hj t ht
  refine lt_of_le_of_lt ((hest j t).trans ?_) hj
  gcongr
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (ht.trans (le_abs_self T)) hrate))

/-- **The Vlasov equation is the limit of Newton's equations**, for every initial distribution with
finite first moment: there are systems of `N` particles whose empirical measures converge to its
solution at all times. -/
theorem exists_newton_tendsto_vlasov (hK : LipschitzWith L K)
    (f₀ : Measure (E × E)) [IsProbabilityMeasure f₀] (hf : Integrable (fun z => ‖z‖) f₀) :
    ∃ (μ : ℝ → Measure (E × E)) (x v : (N : ℕ) → Fin (N + 1) → ℝ → E),
      μ 0 = f₀ ∧ IsVlasovSolution K μ ∧ (∀ N, IsNewtonSolution K (x N) (v N)) ∧
      ∀ t, Tendsto (fun N => transportDist (empirical (phasePoints (x N) (v N) t)) (μ t))
        atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := exists_tendsto_transportDist_empirical f₀ hf
  choose x v hN h0 using fun N : ℕ => exists_isNewtonSolution hK fun k : Fin (N + 1) => z k
  have hlim : Tendsto (fun N => transportDist (empirical (phasePoints (x N) (v N) 0)) f₀) atTop
      (𝓝 0) := by
    simp only [h0]
    exact hz.comp (tendsto_add_atTop_nat 1)
  obtain ⟨μ, hμ0, hμ, _, _, hu⟩ := meanFieldLimit hK (n := fun N => N + 1)
    (fun N => N.succ_pos) hN f₀ hf hlim
  refine ⟨μ, x, v, hμ0, hμ, hN, fun t => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  filter_upwards [hu |t| ε hε] with N hN'
  exact (hN' t le_rfl).le

/-- **Propagation of chaos**: draw the initial states of the particles independently from `f₀`.
Then, with probability one, at all times the empirical measures of the solutions of Newton's
equations converge to the solution of the Vlasov equation: the particles remain statistically as if
independent with the common distribution `μ_t`. -/
theorem propagationOfChaos (hK : LipschitzWith L K) {μ : ℝ → Measure (E × E)}
    [IsProbabilityMeasure (μ 0)] (hμ : IsVlasovSolution K μ)
    (hf : Integrable (fun z => ‖z‖) (μ 0)) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => μ 0),
      ∀ x v : (N : ℕ) → Fin N → ℝ → E, (∀ N, IsNewtonSolution K (x N) (v N)) →
        (∀ N, phasePoints (x N) (v N) 0 = fun k : Fin N => z k) →
        ∀ t, Tendsto (fun N => transportDist (empirical (phasePoints (x N) (v N) t)) (μ t))
          atTop (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  filter_upwards [ae_tendsto_transportDist_empirical (μ 0) hf] with z hz x v hN h0 t
  -- the systems with at least one particle
  have hlim : Tendsto (fun N => transportDist
      (empirical (phasePoints (x (N + 1)) (v (N + 1)) 0)) (μ 0)) atTop (𝓝 0) := by
    simp only [h0]
    exact hz.comp (tendsto_add_atTop_nat 1)
  obtain ⟨ν, hν0, hν, _, _, hu⟩ := meanFieldLimit hK (n := fun N => N + 1)
    (fun N => N.succ_pos) (fun N => hN (N + 1)) (μ 0) hf hlim
  have : IsProbabilityMeasure (ν 0) := by rw [hν0]; infer_instance
  have hνμ : ν = μ := hν.unique hK hμ hν0
  rw [← tendsto_add_atTop_iff_nat 1, ← hνμ]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [hu |t| ε hε] with N hN'
  exact (hN' t le_rfl).le

open PhysicsMath.ContinuumMechanics.FromParticles in
/-- **The mean-field limit from Newton's laws**: particles of mass `M / N` in `ℝ³` with the pair
potential `(M/N)² U` and no external force, with `K = -M ∇U` Lipschitz continuous. If the empirical
measures of the initial data converge to `f₀`, those at any time converge to the solution of the
Vlasov equation with the force `K`. -/
theorem meanFieldLimit_of_isParticleMotion {M : ℝ} {U : (Fin 3 → ℝ) → ℝ}
    (hK : LipschitzWith L fun r i => -(M * PhysicsMath.Mathematics.partialDeriv i U r))
    {X : (N : ℕ) → Fin (N + 1) → ℝ → Fin 3 → ℝ}
    {F : (N : ℕ) → Fin (N + 1) → Fin (N + 1) → ℝ → Fin 3 → ℝ}
    (hmotion : ∀ N : ℕ, IsParticleMotion (fun _ => M / (N + 1 : ℕ)) (X N) (F N) (fun _ => 0))
    (hpot : ∀ N : ℕ, IsPairPotential (X N) (F N)
      fun _ _ r => M / (N + 1 : ℕ) * (M / (N + 1 : ℕ)) * U r)
    (f₀ : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) [IsProbabilityMeasure f₀]
    (hf : Integrable (fun z => ‖z‖) f₀)
    (h0 : Tendsto (fun N => transportDist
      (empirical (phasePoints (X N) (fun k => deriv (X N k)) 0)) f₀) atTop (𝓝 0)) :
    ∃ μ, μ 0 = f₀ ∧
      IsVlasovSolution (fun r i => -(M * PhysicsMath.Mathematics.partialDeriv i U r)) μ ∧
      ∀ t, Tendsto (fun N => transportDist
        (empirical (phasePoints (X N) (fun k => deriv (X N k)) t)) (μ t)) atTop (𝓝 0) := by
  obtain ⟨μ, hμ0, hμ, _, _, hu⟩ := meanFieldLimit hK (n := fun N => N + 1)
    (fun N => N.succ_pos) (fun N => isNewtonSolution_of_isParticleMotion (hmotion N) (hpot N))
    f₀ hf h0
  refine ⟨μ, hμ0, hμ, fun t => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  filter_upwards [hu |t| ε hε] with N hN
  exact (hN t le_rfl).le

end PhysicsMath.StatisticalMechanics.MeanField
