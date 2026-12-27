module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import PhysicsMath.ContinuumMechanics.FromParticles.Postulates
public import PhysicsMath.Mathematics.EmpiricalMeasure
public import PhysicsMath.StatisticalMechanics.MeanField.ExistenceUniqueness

/-!
# Finitely many particles with a weak coupling

## The system
`N` particles of equal mass `M/N`, so that the total mass `M` is fixed, interact through a pair
potential proportional to the product of the masses, `V_kl(r) = m_k m_l U(r)`, without external
force. This scaling is a description of the system, not a law of nature. Newton's equations
(`IsParticleMotion` and `IsPairPotential` of `ContinuumMechanics/FromParticles/`) then read
`x_k'' = (1/N) ∑_l K(x_k - x_l)` with `K = -M ∇U`: the more particles there are, the weaker each
pair interacts. `U` is even, so `K` is odd, `K 0 = 0`, and the term `l = k` does not matter.

No further physical assumption is made.

## Main results
- `newton_meanField`: the reduction from `IsParticleMotion` and `IsPairPotential`
- `IsNewtonSolution.isVlasovSolution`: **exactness for finite `N`**: the empirical measure
  `μ^N_t = (1/N) ∑ δ_(x_k(t), v_k(t))` of a solution of Newton's equations solves the Vlasov
  equation
- `IsNewtonSolution.isWeakVlasovSolution`: the same in the weak form
- `exists_isNewtonSolution`: Newton's equations have a solution for all initial data

## References
- W. Braun, K. Hepp, *The Vlasov dynamics and its fluctuations in the 1/N limit of interacting
  classical particles*, Commun. Math. Phys. **56** (1977) 101
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open PhysicsMath.ContinuumMechanics.FromParticles
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

/-- **The reduction of Newton's laws** for `N` particles of mass `M/N` with the pair potential
`(M/N)² U`, without external force: `x_k'' = (1/N) ∑_l K(x_k - x_l)` with `K = -M ∇U`. -/
theorem newton_meanField {N : ℕ} {M : ℝ} {U : (Fin 3 → ℝ) → ℝ}
    {X : Fin N → ℝ → Fin 3 → ℝ} {F : Fin N → Fin N → ℝ → Fin 3 → ℝ}
    (h : IsParticleMotion (fun _ => M / N) X F (fun _ => 0))
    (hV : IsPairPotential X F fun _ _ r => M / N * (M / N) * U r) (k : Fin N) (t : ℝ) :
    deriv (deriv (X k)) t = (N : ℝ)⁻¹ • ∑ l, fun i => -(M * partialDeriv i U (X k t - X l t)) := by
  have hm : 0 < M / N := h.mass_pos k
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Fin.pos k
    positivity
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hm
  have hc : M / N * (M / N) ≠ 0 := mul_ne_zero hm.ne' hm.ne'
  have hU : Differentiable ℝ U := by
    have h2 := (hV.contDiff k k).const_smul (M / N * (M / N))⁻¹
    have he : U = (M / N * (M / N))⁻¹ • fun r => M / N * (M / N) * U r := by
      funext r
      simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]
    rw [he]
    exact h2.differentiable two_ne_zero
  have hD : ∀ i r, partialDeriv i (fun r => M / N * (M / N) * U r) r
      = M / N * (M / N) * partialDeriv i U r := by
    intro i r
    rw [partialDeriv, fderiv_const_mul (hU r)]
    rfl
  have h2 := h.second_law k t
  have hF : (∑ l, F k l t) = (M / N) • ((N : ℝ)⁻¹ • ∑ l,
      fun i => -(M * partialDeriv i U (X k t - X l t))) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    funext i
    rw [hV.force_eq k l t i, hD]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : (M / N) • (0 : Fin 3 → ℝ) = 0 := smul_zero _
  rw [h0, add_zero, hF] at h2
  exact smul_right_injective _ hm.ne' h2

/-- The force `K = -M ∇U` of an even potential is odd; in particular `K 0 = 0`. -/
theorem odd_force_of_even {M : ℝ} {U : (Fin 3 → ℝ) → ℝ} (hUd : Differentiable ℝ U)
    (hU : ∀ r, U (-r) = U r) (r : Fin 3 → ℝ) :
    (fun i => -(M * partialDeriv i U (-r))) = -fun i => -(M * partialDeriv i U r) := by
  funext i
  have hfun : (fun x => U (-x)) = U := funext hU
  have h : fderiv ℝ U r = -fderiv ℝ U (-r) := by
    have h1 := ((hUd (-r)).hasFDerivAt.comp r (hasFDerivAt_id r).neg).fderiv
    rw [show U ∘ Neg.neg = U from hfun] at h1
    rw [h1, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id]
  simp only [Pi.neg_apply, partialDeriv, h, neg_apply, mul_neg, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Newton's equations** `x_k' = v_k`, `v_k' = (1/N) ∑_l K(x_k - x_l)` for `N` particles. -/
def IsNewtonSolution {N : ℕ} (K : E → E) (x v : Fin N → ℝ → E) : Prop :=
  ∀ k t, HasDerivAt (x k) (v k t) t
    ∧ HasDerivAt (v k) ((N : ℝ)⁻¹ • ∑ l, K (x k t - x l t)) t

/-- The motion of `N` particles of mass `M/N` with the pair potential `(M/N)² U` solves Newton's
equations in the mean-field form. -/
theorem isNewtonSolution_of_isParticleMotion {N : ℕ} {M : ℝ} {U : (Fin 3 → ℝ) → ℝ}
    {X : Fin N → ℝ → Fin 3 → ℝ} {F : Fin N → Fin N → ℝ → Fin 3 → ℝ}
    (h : IsParticleMotion (fun _ => M / N) X F (fun _ => 0))
    (hV : IsPairPotential X F fun _ _ r => M / N * (M / N) * U r) :
    IsNewtonSolution (fun r i => -(M * partialDeriv i U r)) X fun k => deriv (X k) := by
  intro k t
  have h2 : ContDiff ℝ (1 + 1) (X k) := by
    rw [one_add_one_eq_two]
    exact h.contDiff_position k
  rw [contDiff_succ_iff_deriv] at h2
  refine ⟨(h2.1 t).hasDerivAt, ?_⟩
  rw [← newton_meanField h hV k t]
  exact ((h2.2.2.differentiable one_ne_zero) t).hasDerivAt

/-- The **phase points** of the particles at the time `t`. -/
def phasePoints {N : ℕ} (x v : Fin N → ℝ → E) (t : ℝ) : Fin N → E × E :=
  fun k => (x k t, v k t)

section Exactness

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {K : E → E} {L : ℝ≥0} {N : ℕ} {x v : Fin N → ℝ → E}

/-- **Exactness for finite `N`**: the empirical measure of a solution of Newton's equations is a
solution of the Vlasov equation. -/
theorem IsNewtonSolution.isVlasovSolution (hK : LipschitzWith L K) (h : IsNewtonSolution K x v)
    (hN : 0 < N) : IsVlasovSolution K fun t => empirical (phasePoints x v t) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the flow of a test particle in the mean force of the `N` particles
  set G : ℝ → E → E := fun t y => (N : ℝ)⁻¹ • ∑ l, K (y - x l t) with hG
  set b : ℝ → E × E → E × E := fun t z => (z.2, G t z.1) with hb
  have hx : ∀ l, Continuous (x l) := fun l =>
    continuous_iff_continuousAt.2 fun t => (h l t).1.continuousAt
  have hbc : Continuous fun p : ℝ × E × E => b p.1 p.2 := by
    refine continuous_snd.snd.prodMk ?_
    refine (continuous_finsetSum _ fun l _ => hK.continuous.comp ?_).const_smul _
    exact continuous_snd.fst.sub ((hx l).comp continuous_fst)
  have hGl : ∀ t, LipschitzWith L (G t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm, hG]
    simp only
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, RCLike.norm_natCast]
    have hle : ‖∑ l, (K (y - x l t) - K (y' - x l t))‖ ≤ ∑ _l : Fin N, L * ‖y - y'‖ := by
      refine norm_sum_le_of_le _ fun l _ => (hK.norm_sub_le _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_right]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hN' : (N : ℝ) ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [inv_mul_cancel_left₀ hN']
  have hbl : ∀ t, LipschitzWith (max 1 L) (b t) := fun t =>
    (LipschitzWith.prod_snd.prodMk ((hGl t).comp LipschitzWith.prod_fst)).weaken (by simp)
  obtain ⟨Z, hZ, h0, hd⟩ := exists_isTame_flow hbc hbl
  -- the particles are trajectories of this flow
  have hpart : ∀ k t, Z t (phasePoints x v 0 k) = phasePoints x v t k := by
    intro k t
    have hode := ODE_solution_unique_univ (v := b) (s := fun _ => Set.univ) (K := max 1 L)
      (f := fun s => Z s (phasePoints x v 0 k)) (g := fun s => phasePoints x v s k) (t₀ := 0)
      (fun s => (hbl s).lipschitzOnWith) (fun s => ⟨hd _ s, mem_univ _⟩)
      (fun s => ⟨(h k s).1.prodMk (h k s).2, mem_univ _⟩) (h0 _)
    exact congrFun hode t
  have hm : ∀ t, Measurable (Z t) := fun t => (hZ.continuous_apply t).measurable
  have hmap : ∀ t, (empirical (phasePoints x v 0)).map (Z t) = empirical (phasePoints x v t) := by
    intro t
    rw [map_empirical _ (hm t)]
    exact congrArg empirical (funext fun k => hpart k t)
  refine ⟨Z, ⟨h0, hm, fun T => ?_, fun z t => ?_⟩, fun t => (hmap t).symm⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      (f := fun t => (N : ℝ)⁻¹ * ∑ k, ‖phasePoints x v t k‖) (by
        refine (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)).continuousOn
        exact ((hx k).prodMk
          (continuous_iff_continuousAt.2 fun t => (h k t).2.continuousAt)).norm)
    refine ⟨M, fun t ht => ⟨integrable_empirical _ _, ?_⟩⟩
    rw [integral_empirical, Fintype.card_fin, smul_eq_mul]
    simp only [hpart]
    exact (le_abs_self _).trans (hM t (abs_le.1 ht))
  · have he : vlasovField K ((empirical (phasePoints x v 0)).map (Z t)) (Z t z) = b t (Z t z) := by
      rw [hmap, vlasovField, meanForce, integral_empirical, Fintype.card_fin]
      rfl
    rw [he]
    exact hd z t

/-- **The empirical measure solves the Vlasov equation in the weak sense**:
`d/dt ∫ φ dμ_t = ∫ (v · ∇_x φ + (K * ρ_t)(x) · ∇_v φ) dμ_t`. -/
theorem IsNewtonSolution.isWeakVlasovSolution (hK : LipschitzWith L K)
    (h : IsNewtonSolution K x v) (hN : 0 < N) :
    IsWeakVlasovSolution K fun t => empirical (phasePoints x v t) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (h.isVlasovSolution hK hN).isWeakVlasovSolution hK

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Newton's equations have a solution** for all initial positions and velocities, for all
times. -/
theorem exists_isNewtonSolution (hK : LipschitzWith L K) (z : Fin N → E × E) :
    ∃ x v : Fin N → ℝ → E, IsNewtonSolution K x v ∧ phasePoints x v 0 = z := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set b : ℝ → (Fin N → E × E) → Fin N → E × E := fun _ y k =>
    ((y k).2, (N : ℝ)⁻¹ • ∑ l, K ((y k).1 - (y l).1)) with hb
  have hbl : LipschitzWith (max 1 (2 * L)) (b 0) := by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
    have hle : ∀ l, dist (y l) (y' l) ≤ dist y y' := dist_le_pi_dist y y'
    rw [hb, Prod.dist_eq]
    refine max_le ?_ ?_
    · refine (LipschitzWith.prod_snd.dist_le_mul (y k) (y' k)).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact (hle k).trans (le_mul_of_one_le_left dist_nonneg (by simp))
    · have hN : (0 : ℝ) < N := by
        have : 0 < N := Fin.pos k
        positivity
      have hsum : ‖∑ l, (K ((y k).1 - (y l).1) - K ((y' k).1 - (y' l).1))‖
          ≤ ∑ _l : Fin N, L * (2 * dist y y') := by
        refine norm_sum_le_of_le _ fun l _ => (hK.norm_sub_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
        rw [sub_sub_sub_comm, two_mul]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_fst_le (y k - y' k)).trans (by rw [← dist_eq_norm]; exact hle k)
        · exact (norm_fst_le (y l - y' l)).trans (by rw [← dist_eq_norm]; exact hle l)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
        RCLike.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)).trans ?_
      rw [inv_mul_cancel_left₀ hN.ne', ← mul_assoc, mul_comm (L : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      exact_mod_cast le_max_right (1 : ℝ≥0) (2 * L)
  obtain ⟨Z, _, h0, hd⟩ := exists_isTame_flow (b := b) (K := max 1 (2 * L))
    (hbl.continuous.comp continuous_snd) fun _ => hbl
  refine ⟨fun k t => (Z t z k).1, fun k t => (Z t z k).2, fun k t => ?_, ?_⟩
  · have h := hasDerivAt_pi.1 (hd z t) k
    exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h⟩
  · funext k
    simp [phasePoints, h0]

end Exactness

end PhysicsMath.StatisticalMechanics.MeanField
