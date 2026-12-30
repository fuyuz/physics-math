module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.LinearODENonvanishing

/-!
# Running couplings at one loop

A gauge coupling `g` depends on the energy scale `μ` at which it is measured,
`μ dg/dμ = b g³/(16π²)` with a number `b`. With `α = g²/(4π)` the inverse coupling is linear in
`log μ`: `1/α(μ) = 1/α(μ₀) - (b/(2π)) log (μ/μ₀)`. A solution therefore has a scale `Λ` with
`1/α(μ) = -(b/(2π)) log (μ/Λ)`, which does not depend on `μ₀`. For `b < 0` the coupling vanishes
at high energies (asymptotic freedom) and there is a solution exactly for `μ > Λ`; for `b > 0` it
exists for `μ < Λ` and diverges at `Λ`.

## Physical assumptions
The equation of the running coupling, with the number `b`, is an input: it is calculated in quantum
field theory, not here.

## Main definitions
- `IsOneLoopRunning b g s`, `alpha g = g²/(4π)`, `scaleLambda b μ a`, `runningSolution b Λ`

## Main results
- `IsOneLoopRunning.inv_alpha`: `1/α` is linear in `log μ`
- `IsOneLoopRunning.inv_alpha_eq_log_scaleLambda`, `scaleLambda_eq`: the scale `Λ`
- `IsOneLoopRunning.tendsto_alpha_zero`: asymptotic freedom for `b < 0`
- `isOneLoopRunning_runningSolution`, `IsOneLoopRunning.scaleLambda_lt`: for `b < 0` solutions
  exist exactly above `Λ`
- `IsOneLoopRunning.lt_scaleLambda`, `tendsto_alpha_runningSolution`: for `b > 0` they exist only
  below `Λ`, where `α` diverges

## Not covered
The calculation of `b` for a non-abelian gauge theory, and higher orders (two loops and more). For
the electric charge `b` and the threshold at the mass of a particle are calculated in
`ParticlePhysics/VacuumPolarization/BetaFunction.lean`.

## References
- D. J. Gross, F. Wilczek, *Ultraviolet behavior of non-Abelian gauge theories*, Phys. Rev. Lett.
  30, 1343 (1973)
- H. D. Politzer, *Reliable perturbative results for strong interactions?*, Phys. Rev. Lett. 30,
  1346 (1973)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ParticlePhysics.Unification

/-- The coupling `g` obeys `μ dg/dμ = b g³/(16π²)` at the scales `μ ∈ s`. -/
def IsOneLoopRunning (b : ℝ) (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ μ ∈ s, HasDerivAt g (b * g μ ^ 3 / (16 * π ^ 2) / μ) μ

/-- `α = g²/(4π)`. -/
noncomputable def alpha (g : ℝ) : ℝ := g ^ 2 / (4 * π)

/-- The scale `Λ = μ exp (2π/(b α))` of a coupling with the value `a` at the scale `μ`. -/
noncomputable def scaleLambda (b μ a : ℝ) : ℝ := μ * exp (2 * π / (b * a))

/-- The coupling with the scale `Λ`: `g² = 8π²/(-b log (μ/Λ))`. -/
noncomputable def runningSolution (b Λ μ : ℝ) : ℝ := √(8 * π ^ 2 / (-b * log (μ / Λ)))

variable {b : ℝ} {g : ℝ → ℝ} {s : Set ℝ} {μ μ₀ : ℝ}

theorem alpha_pos {x : ℝ} (hx : x ≠ 0) : 0 < alpha x := by
  unfold alpha
  have := pi_pos
  positivity

/-- On an interval of positive scales a coupling that is not zero at one scale is never zero. -/
theorem IsOneLoopRunning.ne_zero (h : IsOneLoopRunning b g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0) : g μ ≠ 0 := by
  have hgc : ContinuousOn g s := fun x hx => (h x hx).continuousAt.continuousWithinAt
  refine ne_zero_of_hasDerivAt_mul hs hconv (c := fun x => b * g x ^ 2 / (16 * π ^ 2) / x) ?_
    (fun x hx => (h x hx).congr_deriv (by ring)) h₀ hμ hg
  exact ((continuousOn_const.mul (hgc.pow 2)).div_const _).div continuousOn_id
    fun x hx => (hpos hx).ne'

/-- **The inverse coupling is linear in `log μ`**:
`1/α(μ) = 1/α(μ₀) - (b/(2π)) log (μ/μ₀)`. -/
theorem IsOneLoopRunning.inv_alpha (h : IsOneLoopRunning b g s) (hs : IsOpen s)
    (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0) :
    (alpha (g μ))⁻¹ = (alpha (g μ₀))⁻¹ - b / (2 * π) * log (μ / μ₀) := by
  set F : ℝ → ℝ := fun x => (alpha (g x))⁻¹ + b / (2 * π) * log x with hF
  have hd : ∀ x ∈ s, HasDerivAt F 0 x := fun x hx => by
    have hgx := h.ne_zero hs hconv hpos h₀ hx hg
    have hx0 : x ≠ 0 := (hpos hx).ne'
    have h1 := (((h x hx).pow 2).div_const (4 * π)).fun_inv (alpha_pos hgx).ne'
    have h2 := (hasDerivAt_log hx0).const_mul (b / (2 * π))
    refine (h1.add h2).congr_deriv ?_
    have := pi_pos.ne'
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have e := hs.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hμ h₀
  simp only [hF] at e
  rw [log_div (hpos hμ).ne' (hpos h₀).ne']
  linear_combination e

/-- **The scale `Λ`**: `1/α(μ) = -(b/(2π)) log (μ/Λ)`. -/
theorem IsOneLoopRunning.inv_alpha_eq_log_scaleLambda (h : IsOneLoopRunning b g s)
    (hs : IsOpen s) (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s)
    (hg : g μ₀ ≠ 0) (hb : b ≠ 0) :
    (alpha (g μ))⁻¹ = -(b / (2 * π)) * log (μ / scaleLambda b μ₀ (alpha (g μ₀))) := by
  have hμ0 : μ₀ ≠ 0 := (hpos h₀).ne'
  have hμ' : μ ≠ 0 := (hpos hμ).ne'
  rw [h.inv_alpha hs hconv hpos h₀ hμ hg, scaleLambda,
    log_div hμ' (mul_ne_zero hμ0 (exp_pos _).ne'), log_mul hμ0 (exp_pos _).ne', log_exp,
    log_div hμ' hμ0]
  have := pi_pos.ne'
  have := (alpha_pos hg).ne'
  field_simp
  ring

/-- **`Λ` does not depend on the scale at which the coupling is measured.** -/
theorem scaleLambda_eq (h : IsOneLoopRunning b g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0) (hb : b ≠ 0) :
    scaleLambda b μ (alpha (g μ)) = scaleLambda b μ₀ (alpha (g μ₀)) := by
  have hμ0 : 0 < μ₀ := hpos h₀
  have hμ' : 0 < μ := hpos hμ
  have e := h.inv_alpha_eq_log_scaleLambda hs hconv hpos h₀ hμ hg hb
  have hΛ : 0 < scaleLambda b μ₀ (alpha (g μ₀)) := mul_pos hμ0 (exp_pos _)
  have hπ := pi_pos.ne'
  have e' : 2 * π / (b * alpha (g μ)) = -log (μ / scaleLambda b μ₀ (alpha (g μ₀))) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, e]
    field_simp
  rw [scaleLambda, e', exp_neg, exp_log (div_pos hμ' hΛ), inv_div,
    mul_div_cancel₀ _ hμ'.ne']

/-! ### Asymptotic freedom -/

/-- **Asymptotic freedom**: for `b < 0` the coupling vanishes at high energies. -/
theorem IsOneLoopRunning.tendsto_alpha_zero {a : ℝ} (h : IsOneLoopRunning b g (Ioi a))
    (ha : 0 ≤ a) (h₀ : a < μ₀) (hg : g μ₀ ≠ 0) (hb : b < 0) :
    Tendsto (fun μ => alpha (g μ)) atTop (𝓝 0) := by
  have hpos : Ioi a ⊆ Ioi 0 := Ioi_subset_Ioi ha
  have hc : 0 < -(b / (2 * π)) := neg_pos.2 (div_neg_of_neg_of_pos hb two_pi_pos)
  have h1 : Tendsto (fun μ => (alpha (g μ))⁻¹) atTop atTop := by
    have h2 : Tendsto (fun μ => (alpha (g μ₀))⁻¹ + -(b / (2 * π)) * log (μ / μ₀)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_log_atTop.comp (tendsto_id.atTop_div_const (ha.trans_lt h₀))).const_mul_atTop hc)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop a] with μ hμ
    rw [h.inv_alpha isOpen_Ioi (convex_Ioi a) hpos h₀ hμ hg, neg_mul, ← sub_eq_add_neg]
  exact h1.inv_tendsto_atTop.congr fun μ => inv_inv _

/-- For `μ` with `-b log (μ/Λ) > 0` the coupling `runningSolution` solves the equation. -/
theorem isOneLoopRunning_runningSolution (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    IsOneLoopRunning b (runningSolution b Λ) {μ | 0 < μ ∧ 0 < -b * log (μ / Λ)} := by
  rintro μ ⟨hμ, hL⟩
  have hL0 : -b * log (μ / Λ) ≠ 0 := hL.ne'
  have hb : b ≠ 0 := fun h => hL0 (by rw [h, neg_zero, zero_mul])
  have hlog : log (μ / Λ) ≠ 0 := right_ne_zero_of_mul hL0
  have hπ := pi_pos
  have hrad : 0 < 8 * π ^ 2 / (-b * log (μ / Λ)) := div_pos (by positivity) hL
  have h1 : HasDerivAt (fun x => log (x / Λ)) μ⁻¹ μ := by
    refine (((hasDerivAt_id μ).div_const Λ).log (div_pos hμ hΛ).ne').congr_deriv ?_
    rw [id]
    field_simp
  have h2 := ((h1.const_mul (-b)).fun_inv hL0).const_mul (8 * π ^ 2)
  refine (h2.sqrt hrad.ne').congr_deriv ?_
  have hsq : runningSolution b Λ μ ^ 2 = 8 * π ^ 2 / (-b * log (μ / Λ)) := sq_sqrt hrad.le
  have h0 : runningSolution b Λ μ ≠ 0 := (sqrt_pos.2 hrad).ne'
  rw [pow_succ (runningSolution b Λ μ) 2, hsq]
  have e : √(8 * π ^ 2 * (-b * log (μ / Λ))⁻¹) = runningSolution b Λ μ := by
    simp only [runningSolution, div_eq_mul_inv]
  rw [e]
  field_simp
  rw [hsq]
  field_simp
  ring

/-- The inverse coupling of `runningSolution`. -/
theorem inv_alpha_runningSolution {Λ : ℝ} (hL : 0 < -b * log (μ / Λ)) :
    (alpha (runningSolution b Λ μ))⁻¹ = -(b / (2 * π)) * log (μ / Λ) := by
  have hπ := pi_pos
  have hb : b ≠ 0 := fun h => hL.ne' (by rw [h, neg_zero, zero_mul])
  have hlog : log (μ / Λ) ≠ 0 := right_ne_zero_of_mul hL.ne'
  have hsq : runningSolution b Λ μ ^ 2 = 8 * π ^ 2 / (-b * log (μ / Λ)) :=
    sq_sqrt (div_pos (by positivity) hL).le
  rw [alpha, hsq]
  field_simp
  ring

private theorem pos_mul_log (h : IsOneLoopRunning b g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0) (hb : b ≠ 0) :
    0 < -b * log (μ / scaleLambda b μ₀ (alpha (g μ₀))) := by
  have h1 := inv_pos.2 (alpha_pos (h.ne_zero hs hconv hpos h₀ hμ hg))
  rw [h.inv_alpha_eq_log_scaleLambda hs hconv hpos h₀ hμ hg hb] at h1
  have e : -(b / (2 * π)) * log (μ / scaleLambda b μ₀ (alpha (g μ₀)))
      = -b * log (μ / scaleLambda b μ₀ (alpha (g μ₀))) / (2 * π) := by ring
  rw [e] at h1
  exact (div_pos_iff_of_pos_right two_pi_pos).1 h1

/-- For `b < 0` **no solution reaches down to `Λ`**: all scales of a solution are above it. -/
theorem IsOneLoopRunning.scaleLambda_lt (h : IsOneLoopRunning b g s) (hs : IsOpen s)
    (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0)
    (hb : b < 0) : scaleLambda b μ₀ (alpha (g μ₀)) < μ := by
  have h1 := pos_of_mul_pos_right (pos_mul_log h hs hconv hpos h₀ hμ hg hb.ne)
    (neg_nonneg.2 hb.le)
  have hΛ : 0 < scaleLambda b μ₀ (alpha (g μ₀)) := mul_pos (hpos h₀) (exp_pos _)
  exact (one_lt_div hΛ).1 ((log_pos_iff (div_pos (hpos hμ) hΛ).le).1 h1)

/-- For `b > 0` **no solution reaches up to `Λ`**: all scales of a solution are below it. -/
theorem IsOneLoopRunning.lt_scaleLambda (h : IsOneLoopRunning b g s) (hs : IsOpen s)
    (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0) (h₀ : μ₀ ∈ s) (hμ : μ ∈ s) (hg : g μ₀ ≠ 0)
    (hb : 0 < b) : μ < scaleLambda b μ₀ (alpha (g μ₀)) := by
  have h1 := pos_mul_log h hs hconv hpos h₀ hμ hg hb.ne'
  have hΛ : 0 < scaleLambda b μ₀ (alpha (g μ₀)) := mul_pos (hpos h₀) (exp_pos _)
  rw [neg_mul, neg_pos, mul_neg_iff] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact (div_lt_one hΛ).1 ((log_neg_iff (div_pos (hpos hμ) hΛ)).1 h1)
  · exact absurd h1 hb.not_gt

/-- For `b > 0` **the coupling diverges at the finite scale `Λ`**. -/
theorem tendsto_alpha_runningSolution (hb : 0 < b) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun μ => alpha (runningSolution b Λ μ)) (𝓝[<] Λ) atTop := by
  have hev : ∀ᶠ μ in 𝓝[<] Λ, 0 < -b * log (μ / Λ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ)]
      with μ h1 h2
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hb)
      (log_neg (div_pos h2 hΛ) ((div_lt_one hΛ).2 h1))
  have h0 : Tendsto (fun μ => (alpha (runningSolution b Λ μ))⁻¹) (𝓝[<] Λ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun μ => -(b / (2 * π)) * log (μ / Λ)) Λ :=
        continuousAt_const.mul ((continuousAt_id.div_const Λ).log (div_pos hΛ hΛ).ne')
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio Λ))
      rw [div_self hΛ.ne', log_one, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hev] with μ hμ
      rw [inv_alpha_runningSolution hμ]
    · filter_upwards [hev] with μ hμ
      rw [mem_Ioi, inv_alpha_runningSolution hμ]
      have e : -(b / (2 * π)) * log (μ / Λ) = -b * log (μ / Λ) / (2 * π) := by ring
      rw [e]
      exact div_pos hμ two_pi_pos
  exact h0.inv_tendsto_nhdsGT_zero.congr fun μ => inv_inv _

end PhysicsMath.ParticlePhysics.Unification
