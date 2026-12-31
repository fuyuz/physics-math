module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inelastic collisions, a bouncing ball and Haff's law

In a collision of two equal grains the relative velocity along the line of the centres is reversed
and multiplied by the coefficient of restitution `e`; the energy `(1 - e²)/4 · m (v · n)²` is
lost. A ball that bounces on a floor with `e < 1` makes infinitely many bounces in the finite time
`2 v₀ / (g (1 - e))`. A granular gas that is not driven cools by Haff's law
`T(t) = T₀ / (1 + t/τ)²`.

## Physical assumptions
Inputs that describe the system: the law of collision with a constant `e` (no friction, no
rotation); for the ball, free fall in uniform gravity between impacts without air; for the gas,
the rate of cooling `T' = -c T^{3/2}` of the granular temperature, which follows from kinetic
theory for a homogeneous gas and is not derived here.

## Main definitions
- `afterCollision e n v₁ v₂`
- `BouncingBall g e v₀`: the impacts of a ball on a floor

## Main results
- `afterCollision_spec`, `energy_loss_collision`
- `BouncingBall.speed_eq`, `BouncingBall.time_eq`, `BouncingBall.tendsto_time`
- `haff_law`

## Not covered
The kinetic theory of granular gases, clustering, flow of granular matter.

## References
- P. K. Haff, *Grain flow as a fluid-mechanical phenomenon*, J. Fluid Mech. **134**, 401 (1983)
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace

namespace PhysicsMath.SoftMatter.Granular

section Collision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The velocities of two equal grains after a collision with the unit normal `n` along the line
of the centres and the coefficient of restitution `e`. -/
noncomputable def afterCollision (e : ℝ) (n v₁ v₂ : E) : E × E :=
  (v₁ - ((1 + e) / 2 * ⟪v₁ - v₂, n⟫_ℝ) • n, v₂ + ((1 + e) / 2 * ⟪v₁ - v₂, n⟫_ℝ) • n)

/-- The momentum is conserved, the normal relative velocity is multiplied by `-e` and the
tangential relative velocity is unchanged. -/
theorem afterCollision_spec (e : ℝ) {n : E} (hn : ‖n‖ = 1) (v₁ v₂ : E) :
    let w := afterCollision e n v₁ v₂
    w.1 + w.2 = v₁ + v₂ ∧ ⟪w.1 - w.2, n⟫_ℝ = -e * ⟪v₁ - v₂, n⟫_ℝ ∧
      (w.1 - w.2) - ⟪w.1 - w.2, n⟫_ℝ • n = (v₁ - v₂) - ⟪v₁ - v₂, n⟫_ℝ • n := by
  intro w
  have h1 : w.1 - w.2 = (v₁ - v₂) - ((1 + e) * ⟪v₁ - v₂, n⟫_ℝ) • n := by
    simp only [w, afterCollision]
    module
  have h2 : ⟪w.1 - w.2, n⟫_ℝ = -e * ⟪v₁ - v₂, n⟫_ℝ := by
    rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  refine ⟨?_, h2, ?_⟩
  · simp only [w, afterCollision]
    abel
  · rw [h2, h1]
    module

/-- **The loss of kinetic energy** in a collision is `(1 - e²)/4 · m (v · n)²`, with the relative
velocity `v = v₁ - v₂`. -/
theorem energy_loss_collision (m e : ℝ) {n : E} (hn : ‖n‖ = 1) (v₁ v₂ : E) :
    m / 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
        - m / 2 * (‖(afterCollision e n v₁ v₂).1‖ ^ 2 + ‖(afterCollision e n v₁ v₂).2‖ ^ 2)
      = (1 - e ^ 2) / 4 * m * ⟪v₁ - v₂, n⟫_ℝ ^ 2 := by
  simp only [afterCollision, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn, inner_sub_left]
  ring

end Collision

/-- A ball that starts from a floor with the upward speed `v₀` in the gravity `g`: `time n` is the
time of its `n`-th impact and `speed n` the upward speed after it. -/
structure BouncingBall (g e v₀ : ℝ) where
  /-- The time of an impact. -/
  time : ℕ → ℝ
  /-- The upward speed just after an impact. -/
  speed : ℕ → ℝ
  /-- The ball starts at the time zero. -/
  time_zero : time 0 = 0
  /-- It starts with the speed `v₀`. -/
  speed_zero : speed 0 = v₀
  /-- Time goes on. -/
  time_le : ∀ n, time n ≤ time (n + 1)
  /-- After the free fall `v s - g s²/2` the ball is at the floor again. -/
  land : ∀ n, speed n * (time (n + 1) - time n) - g * (time (n + 1) - time n) ^ 2 / 2 = 0
  /-- A ball that moves stays in flight for some time. -/
  flight : ∀ n, time (n + 1) = time n → speed n = 0
  /-- At the impact the velocity `v - g s` is reversed and multiplied by `e`. -/
  rebound : ∀ n, speed (n + 1) = -e * (speed n - g * (time (n + 1) - time n))

namespace BouncingBall

variable {g e v₀ : ℝ} (m : BouncingBall g e v₀)

/-- The duration of a flight is `2 v / g`. -/
theorem duration (hg : g ≠ 0) (n : ℕ) : m.time (n + 1) - m.time n = 2 * m.speed n / g := by
  rcases eq_or_ne (m.time (n + 1) - m.time n) 0 with h | h
  · rw [h, m.flight n (sub_eq_zero.1 h), mul_zero, zero_div]
  · have h1 : (m.time (n + 1) - m.time n)
        * (m.speed n - g * (m.time (n + 1) - m.time n) / 2) = 0 := by
      linear_combination m.land n
    have h2 := (mul_eq_zero.1 h1).resolve_left h
    rw [eq_div_iff hg]
    linear_combination (-2 : ℝ) * h2

/-- The speed after `n` impacts is `eⁿ v₀`. -/
theorem speed_eq (hg : g ≠ 0) (n : ℕ) : m.speed n = e ^ n * v₀ := by
  induction n with
  | zero => rw [m.speed_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [m.rebound, m.duration hg, pow_succ', mul_assoc, ← ih]
    field_simp
    ring

theorem time_eq (hg : g ≠ 0) (n : ℕ) :
    m.time n = 2 * v₀ / g * ∑ i ∈ Finset.range n, e ^ i := by
  induction n with
  | zero => simp [m.time_zero]
  | succ n ih =>
    have h := m.duration hg n
    rw [m.speed_eq hg] at h
    rw [Finset.sum_range_succ, mul_add, ← ih, ← sub_eq_iff_eq_add', h]
    ring

/-- **The ball comes to rest in the finite time `2 v₀ / (g (1 - e))`**: the impacts accumulate
there and the speeds tend to zero. -/
theorem tendsto_time (hg : g ≠ 0) (he : 0 ≤ e) (he1 : e < 1) :
    Tendsto m.time atTop (𝓝 (2 * v₀ / (g * (1 - e)))) ∧ Tendsto m.speed atTop (𝓝 0) := by
  constructor
  · have h := (hasSum_geometric_of_lt_one he he1).tendsto_sum_nat.const_mul (2 * v₀ / g)
    rw [← div_eq_mul_inv, div_div] at h
    exact h.congr fun n => (m.time_eq hg n).symm
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one he he1).mul_const v₀
    rw [zero_mul] at h
    exact h.congr fun n => (m.speed_eq hg n).symm

/-- For `0 < e < 1` every impact happens before that time. -/
theorem time_lt (hg : 0 < g) (hv : 0 < v₀) (he : 0 < e) (he1 : e < 1) (n : ℕ) :
    m.time n < 2 * v₀ / (g * (1 - e)) := by
  have mono : StrictMono m.time := strictMono_nat_of_lt_succ fun k => by
    have h := m.duration hg.ne' k
    rw [m.speed_eq hg.ne'] at h
    have : 0 < 2 * (e ^ k * v₀) / g := by positivity
    linarith
  exact (mono n.lt_succ_self).trans_le
    (mono.monotone.ge_of_tendsto (m.tendsto_time hg.ne' he.le he1).1 _)

end BouncingBall

/-- There is such a motion, for every `v₀ ≥ 0`. -/
noncomputable def bouncingBall {g e v₀ : ℝ} (hg : 0 < g) (he : 0 ≤ e) (hv : 0 ≤ v₀) :
    BouncingBall g e v₀ where
  time n := 2 * v₀ / g * ∑ i ∈ Finset.range n, e ^ i
  speed n := e ^ n * v₀
  time_zero := by simp
  speed_zero := by simp
  time_le n := by
    rw [Finset.sum_range_succ, mul_add]
    exact le_add_of_nonneg_right (by positivity)
  land n := by
    rw [Finset.sum_range_succ]
    field_simp
    ring
  flight n h := by
    rw [Finset.sum_range_succ, mul_add, add_eq_left, mul_eq_zero] at h
    rcases h with h | h
    · have : v₀ = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        exacts [by linarith, absurd h hg.ne']
      rw [this, mul_zero]
    · rw [h, zero_mul]
  rebound n := by
    rw [Finset.sum_range_succ, pow_succ]
    field_simp
    ring

/-- **Haff's law**: the granular temperature of a freely cooling gas with `T' = -c T^{3/2}` and
`T(0) = T₀ > 0` is `T₀ / (1 + t/τ)²` with `τ = 2 / (c √T₀)`, and nothing else. -/
theorem haff_law {c T₀ : ℝ} (hc : 0 < c) (hT₀ : 0 < T₀) {T : ℝ → ℝ} (h0 : T 0 = T₀)
    (hT : ∀ t, 0 ≤ t → HasDerivWithinAt T (-c * T t ^ (3 / 2 : ℝ)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    T t = T₀ / (1 + t / (2 / (c * √T₀))) ^ 2 := by
  set τ := 2 / (c * √T₀) with hτ
  have hτ0 : 0 < τ := div_pos two_pos (mul_pos hc (Real.sqrt_pos.2 hT₀))
  set S : ℝ → ℝ := fun s => T₀ / (1 + s / τ) ^ 2 with hS
  have pos : ∀ s : ℝ, 0 ≤ s → 0 < 1 + s / τ := fun s hs => by positivity
  have hSd : ∀ s, 0 ≤ s → HasDerivAt S (-c * S s ^ (3 / 2 : ℝ)) s := fun s hs => by
    have h1 : HasDerivAt (fun s => 1 + s / τ) (1 / τ) s := by
      simpa using ((hasDerivAt_id s).div_const τ).const_add 1
    have hp := pos s hs
    have h2 := (h1.fun_pow 2).fun_inv (pow_ne_zero 2 hp.ne')
    refine (h2.const_mul T₀).congr_deriv ?_
    have h32 : S s ^ (3 / 2 : ℝ) = T₀ * √T₀ / (1 + s / τ) ^ 3 := by
      have hS0 : 0 < S s := div_pos hT₀ (pow_pos hp 2)
      have hsq : √(S s) = √T₀ / (1 + s / τ) := by
        rw [hS, Real.sqrt_div hT₀.le, Real.sqrt_sq hp.le]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS0, Real.rpow_one,
        ← Real.sqrt_eq_rpow, hsq, hS]
      field_simp
    have hcτ : c * √T₀ = 2 / τ := by
      rw [hτ]
      field_simp
    rw [h32]
    push_cast
    have e : -c * (T₀ * √T₀ / (1 + s / τ) ^ 3) = -(c * √T₀) * T₀ / (1 + s / τ) ^ 3 := by ring
    rw [e, hcτ]
    field_simp
  have hTc : ContinuousOn T (Icc 0 t) := fun s hs =>
    (hT s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hSc : ContinuousOn S (Icc 0 t) := fun s hs =>
    (hSd s hs.1).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hTc.prodMk hSc)
  have vC : ContDiff ℝ 1 fun x : ℝ => -c * x ^ (3 / 2 : ℝ) :=
    contDiff_const.mul (Real.contDiff_rpow_const_of_le (by norm_num))
  obtain ⟨K, hK⟩ := vC.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-M) M)
    isCompact_Icc
  have bound : ∀ s ∈ Ico (0 : ℝ) t, T s ∈ Icc (-M) M ∧ S s ∈ Icc (-M) M := fun s hs => by
    have h := hM s (Ico_subset_Icc_self hs)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h
    exact h
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => -c * x ^ (3 / 2 : ℝ))
    (s := fun _ => Icc (-M) M) (K := K) (fun _ _ => hK) hTc
    (fun s hs => (hT s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => (bound s hs).1) hSc (fun s hs => (hSd s hs.1).hasDerivWithinAt)
    (fun s hs => (bound s hs).2) (by rw [h0, hS]; simp)
  exact this (right_mem_Icc.2 ht)

end PhysicsMath.SoftMatter.Granular
