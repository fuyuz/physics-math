module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Arc

/-!
# Phase-locked states of oscillators with different frequencies

In a **phase-locked state** all oscillators turn with the same frequency, which is then the mean
frequency. It exists only if the coupling is strong enough: `|ω i - Ω| ≤ |K| (N-1)/N` is
necessary, and `ω i - ω k < K` for all pairs is sufficient (Dörfler and Bullo).

## Physical assumptions
None.

## Main definitions
- `IsLockedState`

## Main results
- `isLockedState_iff_solution`, `isLockedState_of_constant_differences`
- `IsLockedState.abs_sub_meanValue_le`, `IsLockedState.abs_sub_le`: the necessary condition
- `exists_isLockedState`: the sufficient condition
- `IsKuramotoSolution.tendsto_lockedState`: phases that start in a short arc converge to a locked
  state

## Not covered
The exact critical coupling for given frequencies, and the stability of states outside the arc.

## References
- F. Dörfler, F. Bullo, *On the critical coupling for Kuramoto oscillators*,
  SIAM J. Appl. Dyn. Syst. **10**, 1070 (2011)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {ι : Type*} [Fintype ι] {ω x : ι → ℝ} {K D : ℝ} {θ : ℝ → ι → ℝ}

/-- A **phase-locked state**: every oscillator turns with the mean frequency. -/
def IsLockedState (ω : ι → ℝ) (K : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, kuramotoField ω K x i = meanValue ω

omit [Fintype ι] in
private theorem add_const_sub (x : ι → ℝ) (a : ℝ) (i j : ι) :
    (x j + a) - (x i + a) = x j - x i := by
  ring

theorem coupling_add_const (x : ι → ℝ) (a : ℝ) (i : ι) :
    coupling (fun j => x j + a) i = coupling x i := by
  simp only [coupling, add_const_sub]

/-- A common shift of all phases keeps a state locked. -/
theorem IsLockedState.add_const (h : IsLockedState ω K x) (a : ℝ) :
    IsLockedState ω K fun i => x i + a := fun i => by
  rw [kuramotoField, coupling_add_const]
  exact h i

/-- A state is locked exactly if the uniform rotation from it solves the equations. -/
theorem isLockedState_iff_solution :
    IsLockedState ω K x ↔ IsKuramotoSolution ω K fun t i => x i + meanValue ω * t := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t i => x i + meanValue ω * t) (fun _ : ι => meanValue ω) t :=
    fun t => hasDerivAt_pi.mpr fun i => by
      simpa using ((hasDerivAt_id t).const_mul (meanValue ω)).const_add (x i)
  have hf : ∀ (t : ℝ) (i : ι), kuramotoField ω K (fun i => x i + meanValue ω * t) i
      = kuramotoField ω K x i := fun t i => by
    rw [kuramotoField, coupling_add_const, kuramotoField]
  constructor
  · intro h t
    refine (hd t).congr_deriv (funext fun i => ?_)
    rw [hf, h i]
  · intro h i
    have := congrFun ((h 0).unique (hd 0)) i
    rwa [hf] at this

/-- **A solution whose phase differences are constant is locked** at every time. -/
theorem isLockedState_of_constant_differences (h : IsKuramotoSolution ω K θ)
    (hc : ∀ t i k, θ t i - θ t k = θ 0 i - θ 0 k) (t : ℝ) : IsLockedState ω K (θ t) := by
  intro i
  have : Nonempty ι := ⟨i⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : ∀ k, kuramotoField ω K (θ t) k = kuramotoField ω K (θ t) i := fun k => by
    have h1 := (h.hasDerivAt_apply t k).sub (h.hasDerivAt_apply t i)
    have h2 : HasDerivAt (fun s => θ s k - θ s i) 0 t := by
      simp only [hc _ k i]
      exact hasDerivAt_const t _
    exact sub_eq_zero.mp (h1.unique h2)
  rw [meanValue, ← sum_kuramotoField ω K (θ t), eq_div_iff hN]
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem abs_coupling_le (x : ι → ℝ) (i : ι) :
    |coupling x i| ≤ (Fintype.card ι - 1) / Fintype.card ι := by
  classical
  rw [coupling, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, sin_zero, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => abs_sin_le_one _).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

/-- **A necessary condition for locking**: every frequency is within `|K| (N-1)/N` of the mean. -/
theorem IsLockedState.abs_sub_meanValue_le (h : IsLockedState ω K x) (i : ι) :
    |ω i - meanValue ω| ≤ |K| * ((Fintype.card ι - 1) / Fintype.card ι) := by
  have h1 : ω i - meanValue ω = -(K * coupling x i) := by
    rw [← h i, kuramotoField]
    ring
  rw [h1, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coupling_le x i) (abs_nonneg K)

/-- Any two frequencies of a locked state differ by at most `2 |K| (N-1)/N`. -/
theorem IsLockedState.abs_sub_le (h : IsLockedState ω K x) (i k : ι) :
    |ω i - ω k| ≤ 2 * (|K| * ((Fintype.card ι - 1) / Fintype.card ι)) := by
  have h1 := h.abs_sub_meanValue_le i
  have h2 := h.abs_sub_meanValue_le k
  rw [abs_sub_comm] at h2
  have := _root_.abs_sub_le (ω i) (meanValue ω) (ω k)
  linarith

/-- **A sufficient condition for locking**: if `ω i - ω k < K sin D` for all pairs, with
`0 < D ≤ π/2`, there is a locked state whose phase differences are at most `D`. -/
theorem exists_isLockedState (hK : 0 ≤ K) (hD0 : 0 < D) (hD : D ≤ π / 2)
    (hω : ∀ i k, ω i - ω k < K * sin D) :
    ∃ x, IsLockedState ω K x ∧ ∀ i k, x i - x k ≤ D := by
  set ν : ι → ℝ := fun i => ω i - meanValue ω with hν
  have hνs : ∑ i, ν i = 0 := by
    simp only [hν, Finset.sum_sub_distrib, meanValue, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rcases isEmpty_or_nonempty ι
    · simp
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ hN, sub_self]
  set C : Set (ι → ℝ) := {x | (∀ i k, x i - x k ≤ D) ∧ ∑ i, x i = 0} with hC
  have hCc : IsCompact C := by
    have hclosed : IsClosed C := by
      have h1 : IsClosed {x : ι → ℝ | ∀ i k, x i - x k ≤ D} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun k =>
          isClosed_le ((continuous_apply i).sub (continuous_apply k)) continuous_const
      exact h1.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const)
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -D) (b := D)).of_isClosed_subset
      hclosed fun x hx i _ => ?_
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have h1 : ∑ k, (x i - x k) = Fintype.card ι * x i := by
      rw [Finset.sum_sub_distrib, hx.2, sub_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have h2 : ∑ k, (x i - x k) ≤ ∑ _k : ι, D := Finset.sum_le_sum fun k _ => hx.1 i k
    have h3 : ∑ _k : ι, (-D) ≤ ∑ k, (x i - x k) :=
      Finset.sum_le_sum fun k _ => by linarith [hx.1 k i]
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2 h3
    exact ⟨le_of_mul_le_mul_left h3 hN, le_of_mul_le_mul_left h2 hN⟩
  have h0C : (0 : ι → ℝ) ∈ C := ⟨fun _ _ => by simpa using hD0.le, by simp⟩
  have hUc : Continuous (kuramotoPotential ν K) := by
    unfold kuramotoPotential
    fun_prop
  obtain ⟨x, hx, hmin⟩ := hCc.exists_isMinOn ⟨0, h0C⟩ hUc.continuousOn
  obtain ⟨θ, hθ0, hθ⟩ := exists_isKuramotoSolution ν K x
  have hstay : ∀ t, 0 ≤ t → θ t ∈ C := fun t ht => by
    refine ⟨fun i k => ?_, ?_⟩
    swap
    · have h1 := hθ.meanPhase_eq t
      simp only [meanValue, hθ0, hx.2, hνs, zero_div, mul_zero, add_zero] at h1
      have hN : (Fintype.card ι : ℝ) ≠ 0 ∨ IsEmpty ι := by
        rcases isEmpty_or_nonempty ι
        · exact Or.inr inferInstance
        · exact Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rcases hN with hN | _
      · exact (div_eq_zero_iff.mp h1).resolve_right hN
      · simp
    have hev : ∀ᶠ D' in 𝓝[>] D, θ t i - θ t k < D' := by
      have h1 : ∀ᶠ D' in 𝓝 D, ∀ a b : ι, ν a - ν b < K * sin D' := by
        refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
        refine (continuous_const.mul continuous_sin).continuousAt.eventually_const_lt ?_
        rw [show ν a - ν b = ω a - ω b by simp only [hν]; ring]
        exact hω a b
      have h2 : ∀ᶠ D' in 𝓝[>] D, D' < π := by
        refine mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds ?_)
        linarith [pi_pos]
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2, self_mem_nhdsWithin]
        with D' h1 h2 h3
      refine hθ.sub_lt_of_sub_lt hK h2.le h1 (fun a b => ?_) ht i k
      rw [hθ0]
      exact (hx.1 a b).trans_lt h3
    exact ge_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono fun _ => le_of_lt)
  have hconst : ∀ t ∈ Ici (0 : ℝ), kuramotoPotential ν K (θ t) = kuramotoPotential ν K x := by
    intro t ht
    have hanti : Antitone fun s => kuramotoPotential ν K (θ s) := by
      refine antitone_of_hasDerivAt_nonpos (fun s => hθ.hasDerivAt_potential s) fun s => ?_
      exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine le_antisymm ?_ (hmin (hstay t ht))
    have := hanti ht
    simpa only [hθ0] using this
  have hz : HasDerivWithinAt (fun s => kuramotoPotential ν K (θ s)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (kuramotoPotential ν K x)).congr hconst
      (hconst 0 self_mem_Ici)
  have h0 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _
    (hθ.hasDerivAt_potential 0).hasDerivWithinAt hz
  rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, hθ0] at h0
  refine ⟨x, fun i => ?_, hx.1⟩
  have h1 := pow_eq_zero_iff two_ne_zero |>.mp (h0 i (Finset.mem_univ i))
  simp only [kuramotoField, hν] at h1 ⊢
  linarith

/-- With `ω i - ω k < K` for all pairs there is a locked state in a quarter circle. -/
theorem exists_isLockedState_of_lt (hK : 0 ≤ K) (hω : ∀ i k, ω i - ω k < K) :
    ∃ x, IsLockedState ω K x ∧ ∀ i k, x i - x k ≤ π / 2 :=
  exists_isLockedState hK (by positivity) le_rfl fun i k => by
    rw [sin_pi_div_two, mul_one]
    exact hω i k

private theorem cos_mul_sq_le {a b : ℝ} (hD : D ≤ π) (ha : a ∈ Icc (-D) D)
    (hb : b ∈ Icc (-D) D) : cos D * (a - b) ^ 2 ≤ (a - b) * (sin a - sin b) := by
  have hmono : MonotoneOn (fun y => sin y - cos D * y) (Icc (-D) D) := by
    have hd : ∀ y, HasDerivAt (fun y => sin y - cos D * y) (cos y - cos D) y := fun y => by
      simpa using (hasDerivAt_sin y).fun_sub ((hasDerivAt_id y).const_mul (cos D))
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) fun y hy => sub_nonneg.mpr ?_
    have hy' := interior_subset hy
    rw [← cos_abs y]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hD (abs_le.mpr hy')
  rcases le_total a b with h | h
  · have := hmono ha hb h
    simp only at this
    nlinarith
  · have := hmono hb ha h
    simp only at this
    nlinarith

/-- **Synchronization with different frequencies**: if `ω i - ω k < K sin D` with `0 < D < π/2`,
every solution that starts with phase differences below `D` converges, up to the uniform rotation
with the mean frequency, to a locked state. -/
theorem IsKuramotoSolution.tendsto_lockedState (h : IsKuramotoSolution ω K θ) (hK : 0 < K)
    (hD0 : 0 < D) (hD : D < π / 2) (hω : ∀ i k, ω i - ω k < K * sin D)
    (h0 : ∀ i k, θ 0 i - θ 0 k < D) :
    ∃ x, IsLockedState ω K x ∧ ∀ i, Tendsto (fun t => θ t i - meanValue ω * t) atTop (𝓝 (x i)) := by
  obtain ⟨y, hy, hyD⟩ := exists_isLockedState hK.le hD0 hD.le hω
  set a : ℝ := meanValue (θ 0) - meanValue y with ha
  set x : ι → ℝ := fun i => y i + a with hx
  have hxl : IsLockedState ω K x := hy.add_const a
  have hsol := isLockedState_iff_solution.mp hxl
  have hsum : ∑ i, θ 0 i = ∑ i, (x i + meanValue ω * 0) := by
    simp only [mul_zero, add_zero, hx, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ha, meanValue]
    rcases isEmpty_or_nonempty ι
    · simp
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  have hc : ∀ t, 0 ≤ t → ∀ i j,
      cos D * ((θ t j - θ t i) - ((x j + meanValue ω * t) - (x i + meanValue ω * t))) ^ 2
      ≤ ((θ t j - θ t i) - ((x j + meanValue ω * t) - (x i + meanValue ω * t)))
        * (sin (θ t j - θ t i) - sin ((x j + meanValue ω * t) - (x i + meanValue ω * t))) := by
    intro t ht i j
    have h1 : ∀ i k, θ t i - θ t k < D :=
      h.sub_lt_of_sub_lt hK.le (by linarith [pi_pos]) hω h0 ht
    refine cos_mul_sq_le (by linarith [pi_pos]) ⟨by linarith [h1 i j], (h1 j i).le⟩ ?_
    have h2 : (x j + meanValue ω * t) - (x i + meanValue ω * t) = y j - y i := by
      simp only [hx]
      ring
    rw [h2]
    exact ⟨by linarith [hyD i j], hyD j i⟩
  have hcos : 0 < cos D := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hD⟩
  refine ⟨x, hxl, fun i => ?_⟩
  set V₀ := ∑ i, (θ 0 i - (x i + meanValue ω * 0)) ^ 2 with hV₀
  have hlim : Tendsto (fun t => √(V₀ * exp (-(2 * K * cos D * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => exp (-(2 * K * cos D * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using (h1.const_mul V₀).sqrt
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := h.sum_sq_sub_le hsol hK.le hsum hc ht
  refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans ((Finset.single_le_sum
    (f := fun i => (θ t i - (x i + meanValue ω * t)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h1))
  rw [Real.norm_eq_abs, sq_abs]
  ring

end PhysicsMath.StatisticalMechanics.SelfOrganization
