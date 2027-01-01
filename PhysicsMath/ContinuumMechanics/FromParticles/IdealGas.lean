module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import PhysicsMath.ContinuumMechanics.FromParticles.BalanceLaws

/-!
# The kinetic pressure and the law of the ideal gas

The pressure `-(1/3) tr σ` of the kinetic stress is `(1/3) ∑ m_k |v_k - v|² w_k`. If the velocities
of the particles are independent with the Maxwell distribution at the temperature `T` (in units with
Boltzmann's constant `k_B = 1`), its mean is `n T`, the law of the ideal gas.

## Physical assumptions
- None. The Maxwell distribution is a hypothesis about the velocities at one instant, not derived
  here (see `StatisticalMechanics/` for the canonical distribution).

## Main results
- `neg_trace_kineticStress`: the kinetic pressure in terms of the velocities
- `integral_thermalPressure`: relative to the mean velocity `u` of the distribution, the mean
  pressure is `n T`, with `n = ∑ w_k`
- `integral_fluctuationPressure`: relative to the mean velocity `v` of the particles themselves, as
  in the kinetic stress, the mean is `T (n - ∑ m_k w_k² / ρ)`. The correction is the energy of the
  fluctuation of `v`; it is small if many particles contribute to the average.

## What this does **not** show
The positions are fixed. The interaction part of the stress is not considered, so this is the
pressure only for particles that do not interact. That the velocities stay Maxwellian in time is not
shown.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §29, §42
- J. H. Irving, J. G. Kirkwood, *The statistical mechanical theory of transport processes. IV. The
  equations of hydrodynamics*, J. Chem. Phys. **18** (1950) 817
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PhysicsMath.ContinuumMechanics

namespace PhysicsMath.ContinuumMechanics.FromParticles

variable {ι : Type*} [Fintype ι]

/-- The kinetic pressure `(1/3) ∑ m_k |V_k - c|² w_k` of particles with the velocities `V` and the
weights `W` (at a point, `W k = w(x - x_k)`), relative to the velocity `c`. -/
noncomputable def thermalPressure (m W : ι → ℝ) (c : Fin 3 → ℝ) (V : ι → Fin 3 → ℝ) : ℝ :=
  1 / 3 * ∑ k, m k * (∑ i, (V k i - c i) ^ 2) * W k

/-- The mean velocity `∑ m_k V_k W_k / ∑ m_k W_k` of the particles. -/
noncomputable def meanVelocity (m W : ι → ℝ) (V : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (∑ k, m k * V k i * W k) / ∑ k, m k * W k

/-- The pressure of the kinetic stress is `thermalPressure` relative to the mean velocity. -/
theorem neg_trace_kineticStress (w : (Fin 3 → ℝ) → ℝ) (m : ι → ℝ) (X : ι → ℝ → Fin 3 → ℝ)
    (p : Event) :
    -(kineticStress w m X p).trace / 3
      = thermalPressure m (fun k => kernel w X k p)
          (meanVelocity m (fun k => kernel w X k p) fun k => deriv (X k) (p 0))
          (fun k => deriv (X k) (p 0)) := by
  have h : meanVelocity m (fun k => kernel w X k p) (fun k => deriv (X k) (p 0))
      = velocityField w m X p := rfl
  rw [h]
  simp only [Matrix.trace_fin_three, kineticStress, Matrix.of_apply, thermalPressure,
    Fin.sum_univ_three, neg_add_rev, neg_neg, ← Finset.sum_add_distrib]
  rw [div_eq_inv_mul, one_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The **Maxwell distribution** of independent velocities: each component of `V k` is normal with
mean `u i` and variance `T / m k`. -/
noncomputable def maxwell (m : ι → ℝ) (u : Fin 3 → ℝ) (T : ℝ) : Measure (ι → Fin 3 → ℝ) :=
  Measure.pi fun k => Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal

instance (m : ι → ℝ) (u : Fin 3 → ℝ) (T : ℝ) : IsProbabilityMeasure (maxwell m u T) := by
  unfold maxwell
  infer_instance

variable {m W : ι → ℝ} {u : Fin 3 → ℝ} {T : ℝ}

/-- The velocity component `V k i` is normal with mean `u i` and variance `T / m k`. -/
theorem measurePreserving_component (k : ι) (i : Fin 3) :
    MeasurePreserving (fun V : ι → Fin 3 → ℝ => V k i) (maxwell m u T)
      (gaussianReal (u i) (T / m k).toNNReal) :=
  (measurePreserving_eval (fun i => gaussianReal (u i) (T / m k).toNNReal) i).comp
    (measurePreserving_eval
      (fun k => Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal) k)

theorem memLp_fluctuation (k : ι) (i : Fin 3) :
    MemLp (fun V : ι → Fin 3 → ℝ => V k i - u i) 2 (maxwell m u T) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_component k i)).sub (memLp_const _)

/-- The mean square of a velocity fluctuation is `T / m`. -/
theorem integral_sq_fluctuation (hT : 0 ≤ T) (hm : ∀ k, 0 < m k) (k : ι) (i : Fin 3) :
    ∫ V, (V k i - u i) ^ 2 ∂maxwell m u T = T / m k := by
  have h := measurePreserving_component (m := m) (u := u) (T := T) k i
  have hmap := integral_map (μ := maxwell m u T) (φ := fun V => V k i)
    (f := fun x => (x - u i) ^ 2) h.measurable.aemeasurable (by fun_prop)
  rw [h.map_eq] at hmap
  rw [← hmap]
  have hv := variance_eq_integral (μ := gaussianReal (u i) (T / m k).toNNReal) (X := id)
    aemeasurable_id
  rw [variance_id_gaussianReal] at hv
  simp only [id_eq, integral_id_gaussianReal] at hv
  rw [← hv, Real.coe_toNNReal _ (div_nonneg hT (hm k).le)]

/-- **Law of the ideal gas** `p = n T`: the mean kinetic pressure relative to the mean velocity of
the distribution. -/
theorem integral_thermalPressure (hT : 0 ≤ T) (hm : ∀ k, 0 < m k) :
    ∫ V, thermalPressure m W u V ∂maxwell m u T = (∑ k, W k) * T := by
  have hint : ∀ k i, Integrable (fun V : ι → Fin 3 → ℝ => (V k i - u i) ^ 2) (maxwell m u T) :=
    fun k i => (memLp_fluctuation k i).integrable_sq
  unfold thermalPressure
  rw [integral_const_mul, integral_finsetSum _ fun k _ =>
    ((integrable_finsetSum _ fun i _ => hint k i).const_mul (m k)).mul_const (W k)]
  have h : ∀ k, ∫ V, m k * (∑ i, (V k i - u i) ^ 2) * W k ∂maxwell m u T = 3 * T * W k := by
    intro k
    rw [integral_mul_const, integral_const_mul, integral_finsetSum _ fun i _ => hint k i]
    simp only [integral_sq_fluctuation hT hm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := (hm k).ne'
    field_simp
    norm_num
    ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- The mean square of the total momentum fluctuation `∑ m_k W_k (V_k - u)`. -/
theorem integral_sq_sum_fluctuation (hT : 0 ≤ T) (hm : ∀ k, 0 < m k) (i : Fin 3) :
    ∫ V, (∑ k, m k * W k * (V k i - u i)) ^ 2 ∂maxwell m u T = T * ∑ k, m k * W k ^ 2 := by
  have hL : MemLp (fun V : ι → Fin 3 → ℝ => ∑ k, m k * W k * (V k i - u i)) 2 (maxwell m u T) :=
    memLp_finsetSum _ fun k _ => (memLp_fluctuation k i).const_mul _
  have h0 : ∫ V, ∑ k, m k * W k * (V k i - u i) ∂maxwell m u T = 0 := by
    rw [integral_finsetSum _ fun k _ =>
      ((memLp_fluctuation k i).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := measurePreserving_component (m := m) (u := u) (T := T) k i
    have hmap := integral_map (μ := maxwell m u T) (φ := fun V => V k i)
      (f := fun x => x - u i) h.measurable.aemeasurable (by fun_prop)
    rw [h.map_eq] at hmap
    have hid : Integrable (fun x : ℝ => x) (gaussianReal (u i) (T / m k).toNNReal) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_const_mul, ← hmap, integral_sub hid (integrable_const _),
      integral_id_gaussianReal]
    simp
  rw [← variance_of_integral_eq_zero hL.aemeasurable h0]
  have hX : ∀ k : ι, MemLp (fun c : Fin 3 → ℝ => m k * W k * (c i - u i)) 2
      (Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal) := fun k =>
    (((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun i => gaussianReal (u i) (T / m k).toNNReal) i)).sub
      (memLp_const _)).const_mul _
  have hsum : (fun V : ι → Fin 3 → ℝ => ∑ k, m k * W k * (V k i - u i))
      = ∑ k, fun V : ι → Fin 3 → ℝ => m k * W k * (V k i - u i) := by
    funext V
    rw [Finset.sum_apply]
  have hvar : Var[∑ k, fun V : ι → Fin 3 → ℝ => m k * W k * (V k i - u i); maxwell m u T]
      = ∑ k, Var[fun c : Fin 3 → ℝ => m k * W k * (c i - u i);
          Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal] := by
    unfold maxwell
    exact variance_sum_pi
      (μ := fun k => Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal)
      (X := fun k (c : Fin 3 → ℝ) => m k * W k * (c i - u i)) hX
  rw [hsum, hvar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := measurePreserving_eval (fun i => gaussianReal (u i) (T / m k).toNNReal) i
  have hv : Var[fun c : Fin 3 → ℝ => c i - u i;
      Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal] = T / m k := by
    rw [variance_sub_const h.measurable.aestronglyMeasurable]
    have := variance_map (μ := Measure.pi fun i => gaussianReal (u i) (T / m k).toNNReal)
      (Y := fun c => c i) (X := id) aemeasurable_id h.measurable.aemeasurable
    rw [h.map_eq, variance_id_gaussianReal, Function.id_comp] at this
    rw [← this, Real.coe_toNNReal _ (div_nonneg hT (hm k).le)]
  rw [variance_const_mul, hv]
  have := (hm k).ne'
  field_simp

/-- The mean kinetic pressure relative to the mean velocity of the particles themselves. -/
theorem integral_fluctuationPressure (hT : 0 ≤ T) (hm : ∀ k, 0 < m k) (hW : ∀ k, 0 ≤ W k) :
    ∫ V, thermalPressure m W (meanVelocity m W V) V ∂maxwell m u T
      = T * ((∑ k, W k) - (∑ k, m k * W k ^ 2) / ∑ k, m k * W k) := by
  set ρ : ℝ := ∑ k, m k * W k with hρ
  by_cases hρ0 : ρ = 0
  -- without weight, both sides vanish
  · have h0 : ∀ k, W k = 0 := fun k => (mul_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hm k).le (hW k)).1
        (hρ ▸ hρ0) k (Finset.mem_univ k))).resolve_left (hm k).ne'
    simp [thermalPressure, h0]
  -- the parallel axis theorem
  have hsplit : ∀ V : ι → Fin 3 → ℝ, thermalPressure m W (meanVelocity m W V) V
      = thermalPressure m W u V
        - 1 / 3 * ∑ i, (∑ k, m k * W k * (V k i - u i)) ^ 2 / ρ := by
    intro V
    have key : ∀ i, ∑ k, m k * (V k i - meanVelocity m W V i) ^ 2 * W k
        = (∑ k, m k * (V k i - u i) ^ 2 * W k)
          - (∑ k, m k * W k * (V k i - u i)) ^ 2 / ρ := by
      intro i
      set P : ℝ := ∑ k, m k * W k * (V k i - u i) with hP
      have hmean : meanVelocity m W V i = u i + P / ρ := by
        have e : ∑ k, m k * V k i * W k = u i * ρ + P := by
          rw [hρ, hP, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [meanVelocity, e, ← hρ]
        field_simp
      have expand : ∑ k, m k * (V k i - meanVelocity m W V i) ^ 2 * W k
          = (∑ k, m k * (V k i - u i) ^ 2 * W k) - 2 * (P / ρ) * P + (P / ρ) ^ 2 * ρ := by
        rw [hmean, hP, hρ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [expand]
      field_simp
      ring
    have swap : ∀ c : Fin 3 → ℝ, ∑ k, m k * (∑ i, (V k i - c i) ^ 2) * W k
        = ∑ i, ∑ k, m k * (V k i - c i) ^ 2 * W k := by
      intro c
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_mul]
    simp only [thermalPressure, swap, key, Finset.sum_sub_distrib]
    ring
  have hint1 : Integrable (thermalPressure m W u) (maxwell m u T) :=
    (integrable_finsetSum _ fun k _ => ((integrable_finsetSum _ fun i _ =>
      (memLp_fluctuation k i).integrable_sq).const_mul (m k)).mul_const (W k)).const_mul _
  have hint2 : ∀ i, Integrable (fun V : ι → Fin 3 → ℝ =>
      (∑ k, m k * W k * (V k i - u i)) ^ 2 / ρ) (maxwell m u T) := fun i =>
    (memLp_finsetSum _ fun k _ => (memLp_fluctuation k i).const_mul _).integrable_sq.div_const _
  simp only [hsplit]
  rw [integral_sub hint1 ((integrable_finsetSum _ fun i _ => hint2 i).const_mul _),
    integral_thermalPressure hT hm, integral_const_mul, integral_finsetSum _ fun i _ => hint2 i]
  simp only [integral_div, integral_sq_sum_fluctuation hT hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end PhysicsMath.ContinuumMechanics.FromParticles
