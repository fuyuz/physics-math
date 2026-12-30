module

public import PhysicsMath.StatisticalMechanics.ContactProcess.Basic

/-!
# The mean-field equation of the contact process

On the complete graph the fraction `x` of infected sites obeys, up to fluctuations,
`ẋ = lam x (1 - x) - x`. For `lam > 1` every solution that starts with some infection tends to
`x = 1 - 1/lam`: in this approximation the infection persists for ever. For finite systems it does
not (`CompleteGraph.lean`), but it survives for an exponentially long time
(`ExtinctionTime.lean`).

## Physical assumptions
- The contact process on the complete graph (`ContactProcess/Basic.lean`).
- For `tendsto_of_solvesMeanField`: the fraction of infected sites obeys the mean-field equation,
  `SolvesMeanField`, which neglects its fluctuations. This approximation is not derived here; the
  exact equation for the mean is `hasDerivWithinAt_meanFraction`.

## Main results
- `hasDerivWithinAt_meanFraction`: `d/dt E x = lam E[x (1 - x)] - E x` for every `N`
- `tendsto_of_solvesMeanField`: the infected fraction tends to `1 - 1/lam`

Not covered: the limit `N → ∞` of the process (the theorem of Kurtz).

## References
- T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. **2**, 969 (1974)
-/

@[expose] public section

open Finset Filter Topology Set
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

namespace PhysicsMath.StatisticalMechanics.ContactProcess

variable {V : Type*} [Fintype V] [DecidableEq V] {lam t : ℝ}

/-- **The exact equation for the mean infected fraction**, `d/dt E x = lam E[x (1 - x)] - E x`,
for every number of sites. -/
theorem hasDerivWithinAt_meanFraction [Nonempty V] {p : ℝ → Finset V → ℝ} {s : Set ℝ}
    (h : SolvesMasterEquation
      (fun _ => contactRate (⊤ : SimpleGraph V) (lam / Fintype.card V)) p s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u => ∑ A, p u A * (A.card / Fintype.card V))
      (lam * ∑ A, p t A * (A.card / Fintype.card V * (1 - A.card / Fintype.card V))
        - ∑ A, p t A * (A.card / Fintype.card V)) s t := by
  refine (hasDerivWithinAt_expectation h ht fun A => (A.card : ℝ) / Fintype.card V).congr_deriv ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ x ∈ A, (((A.erase x).card : ℝ) / Fintype.card V - A.card / Fintype.card V)
      = -((A.card : ℝ) / Fintype.card V) := by
    rw [sum_congr rfl fun x hx => show ((A.erase x).card : ℝ) / Fintype.card V
        - A.card / Fintype.card V = -(1 / Fintype.card V) by
      rw [← card_erase_add_one hx]; push_cast; ring, sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ x ∈ Aᶜ, lam / Fintype.card V * ((⊤ : SimpleGraph V).neighborFinset x ∩ A).card
        * (((insert x A).card : ℝ) / Fintype.card V - A.card / Fintype.card V)
      = lam * (A.card / Fintype.card V * (1 - A.card / Fintype.card V)) := by
    have hnb : ∀ x ∈ Aᶜ, (⊤ : SimpleGraph V).neighborFinset x ∩ A = A := fun x hx => by
      rw [Finset.mem_compl] at hx
      refine inter_eq_right.2 fun y hy => ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
      exact fun h => hx (h ▸ hy)
    rw [sum_congr rfl fun x hx => show lam / Fintype.card V
          * ((⊤ : SimpleGraph V).neighborFinset x ∩ A).card
          * (((insert x A).card : ℝ) / Fintype.card V - A.card / Fintype.card V)
          = lam / Fintype.card V * A.card / Fintype.card V by
        rw [hnb x hx, card_insert_of_notMem (Finset.mem_compl.1 hx)]; push_cast; ring,
      sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub A.card_le_univ]
    field_simp
  rw [sum_contactRate_mul_eq, h1, h2]
  ring

/-- The **mean-field equation** `ẋ = lam x (1 - x) - x` of the infected fraction. -/
def SolvesMeanField (lam : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (lam * x t * (1 - x t) - x t) (Ici 0) t

/-- The solution of the mean-field equation that starts at `x₀`. -/
noncomputable def meanFieldSolution (lam x₀ t : ℝ) : ℝ :=
  (1 - lam⁻¹) / (1 + ((1 - lam⁻¹) / x₀ - 1) * Real.exp (-(lam - 1) * t))

private theorem meanFieldDenom_pos (hlam : 1 < lam) {x₀ t : ℝ} (hx : 0 < x₀) (ht : 0 ≤ t) :
    0 < 1 + ((1 - lam⁻¹) / x₀ - 1) * Real.exp (-(lam - 1) * t) := by
  have h1 : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  have h2 : Real.exp (-(lam - 1) * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : 0 < (1 - lam⁻¹) / x₀ * Real.exp (-(lam - 1) * t) :=
    mul_pos (div_pos h1 hx) (Real.exp_pos _)
  nlinarith

theorem solvesMeanField_meanFieldSolution (hlam : 1 < lam) {x₀ : ℝ} (hx : 0 < x₀) :
    SolvesMeanField lam (meanFieldSolution lam x₀) := fun t ht => by
  have hD := (meanFieldDenom_pos hlam hx ht).ne'
  have hl : lam ≠ 0 := (one_pos.trans hlam).ne'
  have hd : HasDerivAt (fun t => 1 + ((1 - lam⁻¹) / x₀ - 1) * Real.exp (-(lam - 1) * t))
      (((1 - lam⁻¹) / x₀ - 1) * (Real.exp (-(lam - 1) * t) * -(lam - 1))) t := by
    have he : HasDerivAt (fun t => Real.exp (-(lam - 1) * t))
        (Real.exp (-(lam - 1) * t) * -(lam - 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(lam - 1))).exp
    exact (he.const_mul _).const_add 1
  refine (((hasDerivAt_const t (1 - lam⁻¹)).div hd hD).congr_deriv ?_).hasDerivWithinAt
  have hk : lam * (1 - lam⁻¹) = lam - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hl]
  unfold meanFieldSolution
  generalize Real.exp (-(lam - 1) * t) = E at hD ⊢
  generalize (1 - lam⁻¹) / x₀ - 1 = c at hD ⊢
  generalize 1 - lam⁻¹ = k at hk ⊢
  field_simp
  linear_combination k * hk

/-- **The mean-field equation has only one solution** with a given start. -/
theorem eq_of_solvesMeanField {x y : ℝ → ℝ} (hx : SolvesMeanField lam x)
    (hy : SolvesMeanField lam y) (h0 : x 0 = y 0) (ht : 0 ≤ t) : x t = y t := by
  set c : ℝ → ℝ := fun u => lam * (1 - x u - y u) - 1 with hc
  have hxc : ContinuousOn x (Icc 0 t) := fun u hu =>
    ((hx u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 t) := fun u hu =>
    ((hy u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := c) (s := Icc 0 t) (by fun_prop)
  -- The square of the difference times `e^{-2Kt}` decreases.
  set w : ℝ → ℝ := fun u => (x u - y u) ^ 2 * Real.exp (-(2 * K) * u) with hw
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt w
      (2 * (c u - K) * ((x u - y u) ^ 2 * Real.exp (-(2 * K) * u))) (Icc 0 t) u := fun u hu => by
    have h1 := ((hx u hu.1).sub (hy u hu.1)).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
    have he : HasDerivAt (fun u => Real.exp (-(2 * K) * u))
        (Real.exp (-(2 * K) * u) * -(2 * K)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-(2 * K))).exp
    refine ((h1.fun_pow 2).mul he.hasDerivWithinAt).congr_deriv ?_
    simp only [hc, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hanti : AntitoneOn w (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    have := (le_abs_self _).trans (hK u (interior_subset hu))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have h1 : w t ≤ w 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h2 : w 0 = 0 := by simp [hw, h0]
  have h3 : (x t - y t) ^ 2 = 0 := by
    have h4 : w t = 0 := le_antisymm (h2 ▸ h1)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    exact (mul_eq_zero.1 h4).resolve_right (Real.exp_pos _).ne'
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- **For `lam > 1` the infected fraction tends to `1 - 1/lam`**, whenever some site is infected
at the start. -/
theorem tendsto_of_solvesMeanField (hlam : 1 < lam) {x : ℝ → ℝ} (hx : SolvesMeanField lam x)
    (h0 : 0 < x 0) : Tendsto x atTop (𝓝 (1 - lam⁻¹)) := by
  have h1 : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  have hstart : meanFieldSolution lam (x 0) 0 = x 0 := by
    rw [meanFieldSolution, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
      div_div_cancel₀ h1.ne']
  have he : Tendsto (fun t : ℝ => Real.exp (-(lam - 1) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.2 hlam)))
  have hlim : Tendsto (fun t => meanFieldSolution lam (x 0) t) atTop (𝓝 (1 - lam⁻¹)) := by
    have := (tendsto_const_nhds (x := 1 - lam⁻¹)).div
      ((he.const_mul ((1 - lam⁻¹) / x 0 - 1)).const_add 1) (by simp)
    unfold meanFieldSolution
    simpa only [mul_zero, add_zero, div_one, Pi.div_def] using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact eq_of_solvesMeanField (solvesMeanField_meanFieldSolution hlam h0) hx hstart ht

end PhysicsMath.StatisticalMechanics.ContactProcess
