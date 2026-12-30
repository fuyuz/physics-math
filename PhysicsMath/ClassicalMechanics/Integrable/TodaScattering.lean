module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.ClassicalMechanics.Integrable.Toda
public import PhysicsMath.Mathematics.Barbalat

/-!
# Scattering in the open Toda chain

For a solution of the chain on the whole time axis the particles separate for `t → ±∞`: all forces
vanish, every momentum has a limit, and the limits are `-2` times the eigenvalues of `L`, which are
constants of the motion. In the future the momenta are ordered increasingly, and in the past they
are the same numbers in the opposite order: **the particles exchange their momenta as if they had
passed through each other** (Moser). Exact consequences of the equations of `Toda.lean`; no new
postulate.

## Main results
- `IsTodaSolution.reverse`: time reversal
- `IsTodaSolution.tendsto_todaBond_atTop`, `..._atBot`: the forces vanish
- `IsTodaSolution.scattering`: the limits of the momenta

## Not covered
The phase shifts (the constant terms of the positions for large times), which need the explicit
solution by inverse spectral theory.

## References
- J. Moser, *Finitely many mass points on the line under the influence of an exponential
  potential – an integrable system*, Lecture Notes in Physics **38**, 467 (1975)
-/

@[expose] public section

open Matrix Polynomial Finset Filter PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ} {q p : ℝ → Fin N → ℝ}

/-- **Time reversal**: run backwards with the opposite momenta, a solution is a solution. -/
theorem IsTodaSolution.reverse (h : IsTodaSolution q p) :
    IsTodaSolution (fun t => q (-t)) (fun t i => -p (-t) i) where
  velocity t i := (h.velocity (-t) i).comp_of_eq t (hasDerivAt_neg t) rfl |>.congr_deriv
    (by rw [mul_neg_one])
  force t i := ((h.force (-t) i).comp_of_eq t (hasDerivAt_neg t) rfl).fun_neg.congr_deriv
    (by rw [mul_neg_one, neg_neg])

/-- The energy bounds the momenta and the forces. -/
theorem sq_le_todaEnergy (q p : Fin N → ℝ) (i : Fin N) : p i ^ 2 ≤ 2 * todaEnergy q p := by
  have h1 : p i ^ 2 ≤ ∑ j, p j ^ 2 :=
    single_le_sum (f := fun j => p j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 : 0 ≤ todaPotential q := sum_nonneg fun _ _ => todaBond_nonneg _ _
  rw [todaEnergy]
  linarith

theorem todaBond_le_todaEnergy (q p : Fin N → ℝ) (k : ℕ) : todaBond q k ≤ todaEnergy q p := by
  have h0 : 0 ≤ ∑ j, p j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : todaBond q k ≤ todaPotential q := by
    by_cases hk : k < N
    · exact single_le_sum (f := fun j => todaBond q j) (fun _ _ => todaBond_nonneg _ _)
        (mem_range.2 hk)
    · rw [todaBond, dite_eq_right (fun h => hk h.2)]
      exact sum_nonneg fun _ _ => todaBond_nonneg _ _
  rw [todaEnergy]
  linarith

theorem abs_extendZero_le {v : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) (k : ℕ) :
    |extendZero v k| ≤ C := by
  unfold extendZero
  split_ifs
  exacts [h _, by rwa [abs_zero]]

/-- The sum `b_0 + ⋯ + b_{k-1}` grows at the rate `2 a_k²`. -/
private theorem hasDerivAt_sum_flaschkaB (h : IsTodaSolution q p) {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    HasDerivAt (fun s => ∑ i ∈ range k, flaschkaB (p s) i)
      (2 * flaschkaA (q t) k ^ 2) t := by
  have d := HasDerivAt.fun_sum (u := range k) fun i hi =>
    h.hasDerivAt_flaschkaB (k := i) (lt_of_lt_of_le (mem_range.1 hi) hk) t
  refine d.congr_deriv ?_
  rw [← mul_sum, sum_range_sub (fun i => flaschkaA (q t) i ^ 2), flaschkaA_zero]
  ring

/-- The partial sums of the `b_i` converge and the couplings vanish. -/
private theorem tendsto_sum_flaschkaB_and_todaBond (h : IsTodaSolution q p) {k : ℕ} (hk : k ≤ N) :
    (∃ S, Tendsto (fun t => ∑ i ∈ range k, flaschkaB (p t) i) atTop (𝓝 S)) ∧
      Tendsto (fun t => todaBond (q t) k) atTop (𝓝 0) := by
  set E := todaEnergy (q 0) (p 0) with hE
  have hp : ∀ t i, |p t i| ≤ √(2 * E) := fun t i => by
    refine Real.abs_le_sqrt ?_
    rw [hE, ← h.energy_eq t]
    exact sq_le_todaEnergy _ _ _
  set S := fun t => ∑ i ∈ range k, flaschkaB (p t) i with hS
  have dS : ∀ t, HasDerivAt S (2 * flaschkaA (q t) k ^ 2) t :=
    hasDerivAt_sum_flaschkaB h hk
  have mono : Monotone S := monotone_of_deriv_nonneg (fun t => (dS t).differentiableAt)
    fun t => by
      rw [(dS t).deriv]
      positivity
  have bdd : BddAbove (Set.range S) := by
    refine ⟨∑ _i ∈ range k, √(2 * E), ?_⟩
    rintro _ ⟨t, rfl⟩
    refine sum_le_sum fun i _ => ?_
    have := abs_le.1 (abs_extendZero_le (Real.sqrt_nonneg _) (hp t) i)
    rw [flaschkaB]
    linarith [Real.sqrt_nonneg (2 * E)]
  have lim := tendsto_atTop_ciSup mono bdd
  refine ⟨⟨_, lim⟩, ?_⟩
  have e : ∀ t, 2 * flaschkaA (q t) k ^ 2 = todaBond (q t) k / 2 := fun t => by
    rw [sq_flaschkaA]
    ring
  have hE0 : 0 ≤ E := (todaBond_nonneg (q 0) 0).trans (todaBond_le_todaEnergy _ _ _)
  have lip : LipschitzWith (Real.toNNReal (E * √(2 * E)))
      (fun t => todaBond (q t) k / 2) := by
    have d := fun t => (hasDerivAt_todaBond (h.velocity t) k).div_const 2
    refine lipschitzWith_of_nnNorm_deriv_le (fun t => (d t).differentiableAt) fun t => ?_
    rw [(d t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ (mul_nonneg hE0 (Real.sqrt_nonneg _)), Real.norm_eq_abs, abs_div,
      abs_mul, abs_two, div_le_iff₀ two_pos, abs_of_nonneg (todaBond_nonneg _ _)]
    have hb : todaBond (q t) k ≤ E := by
      rw [hE, ← h.energy_eq t]
      exact todaBond_le_todaEnergy _ _ _
    have hv : |extendZero (p t) (k - 1) - extendZero (p t) k| ≤ √(2 * E) * 2 := by
      have h1 := abs_extendZero_le (Real.sqrt_nonneg _) (hp t) (k - 1)
      have h2 := abs_extendZero_le (Real.sqrt_nonneg _) (hp t) k
      exact (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul hb hv (abs_nonneg _) hE0).trans_eq (by ring)
  have h0 := tendsto_zero_of_tendsto_of_lipschitzOnWith (a := 0) lim
    (fun t _ => ((dS t).congr_deriv (e t)).hasDerivWithinAt) lip.lipschitzOnWith
  simpa using h0.mul_const 2

/-- **The forces vanish for `t → ∞`**: the particles separate. -/
theorem IsTodaSolution.tendsto_todaBond_atTop (h : IsTodaSolution q p) (k : ℕ) :
    Tendsto (fun t => todaBond (q t) k) atTop (𝓝 0) := by
  by_cases hk : k ≤ N
  · exact (tendsto_sum_flaschkaB_and_todaBond h hk).2
  · have e : ∀ t, todaBond (q t) k = 0 := fun t =>
      dite_eq_right fun h' => hk h'.2.le
    simp only [e, tendsto_const_nhds]

/-- **The forces vanish for `t → -∞`.** -/
theorem IsTodaSolution.tendsto_todaBond_atBot (h : IsTodaSolution q p) (k : ℕ) :
    Tendsto (fun t => todaBond (q t) k) atBot (𝓝 0) := by
  simpa [Function.comp_def] using
    (h.reverse.tendsto_todaBond_atTop k).comp tendsto_neg_atBot_atTop

private theorem tendsto_flaschkaA {l : Filter ℝ} {k : ℕ}
    (h : Tendsto (fun t => todaBond (q t) k) l (𝓝 0)) :
    Tendsto (fun t => flaschkaA (q t) k) l (𝓝 0) := by
  simpa [flaschkaA] using h.sqrt.div_const 2

private theorem exists_tendsto_flaschkaB (h : IsTodaSolution q p) :
    ∃ β : Fin N → ℝ, ∀ i : Fin N, Tendsto (fun t => flaschkaB (p t) i) atTop (𝓝 (β i)) := by
  have key : ∀ i : Fin N, ∃ b, Tendsto (fun t => flaschkaB (p t) i) atTop (𝓝 b) := fun i => by
    obtain ⟨S, hS⟩ := (tendsto_sum_flaschkaB_and_todaBond h i.2.le).1
    obtain ⟨S', hS'⟩ := (tendsto_sum_flaschkaB_and_todaBond h (Nat.succ_le_of_lt i.2)).1
    refine ⟨S' - S, (hS'.sub hS).congr fun t => ?_⟩
    rw [sum_range_succ, add_sub_cancel_left]
  choose β hβ using key
  exact ⟨β, hβ⟩

/-- If the couplings vanish and the `b_i` converge along `l`, the limits are the eigenvalues. -/
private theorem charpoly_eq_prod_of_tendsto (h : IsTodaSolution q p) {l : Filter ℝ} [l.NeBot]
    (ha : ∀ k, Tendsto (fun t => todaBond (q t) k) l (𝓝 0)) {β : Fin N → ℝ}
    (hb : ∀ i : Fin N, Tendsto (fun t => flaschkaB (p t) i) l (𝓝 (β i))) :
    (todaL (q 0) (p 0)).charpoly = ∏ i, (X - C (β i)) := by
  refine Polynomial.funext fun x => ?_
  have hL : Tendsto (fun t => todaL (q t) (p t)) l (𝓝 (diagonal β)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [todaL, tridiagonal, of_apply, tridiagonalEntry, Fin.val_inj]
    rcases eq_or_ne j i with rfl | hij
    · simpa using hb j
    · simp only [hij, ite_false, diagonal_apply_ne' β hij]
      split_ifs
      exacts [tendsto_flaschkaA (ha _), tendsto_flaschkaA (ha _), tendsto_const_nhds]
  have hd : Tendsto (fun t => (scalar (Fin N) x - todaL (q t) (p t)).det) l
      (𝓝 (scalar (Fin N) x - diagonal β).det) :=
    ((continuous_const.sub continuous_id).matrix_det.tendsto _).comp hL
  have hc : ∀ t, (scalar (Fin N) x - todaL (q t) (p t)).det
      = (scalar (Fin N) x - todaL (q 0) (p 0)).det := h.isLaxPair.det_scalar_sub_eq x
  simp only [hc] at hd
  rw [eval_charpoly, tendsto_nhds_unique tendsto_const_nhds hd, scalar_apply, diagonal_sub,
    det_diagonal, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- Limits that are eigenvalues are ordered decreasingly in the future. -/
private theorem strictAnti_of_tendsto (h : IsTodaSolution q p) {β : Fin N → ℝ}
    (hb : ∀ i : Fin N, Tendsto (fun t => flaschkaB (p t) i) atTop (𝓝 (β i)))
    (hc : (todaL (q 0) (p 0)).charpoly = ∏ i, (X - C (β i))) : StrictAnti β := by
  have inj : Function.Injective β := by
    have hn := roots_charpoly_todaL_nodup (q 0) (p 0)
    rw [hc, prod_eq_multiset_prod, ← Function.comp_def (fun a => X - C a),
      ← Multiset.map_map, roots_multiset_prod_X_sub_C] at hn
    exact fun i j e => Multiset.inj_on_of_nodup_map hn i (mem_univ_val i) j (mem_univ_val j) e
  have step : ∀ (k : ℕ) (hk : k + 1 < N), β ⟨k + 1, hk⟩ < β ⟨k, by omega⟩ := by
    intro k hk
    refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) fun e => by
      simpa using inj e
    -- otherwise the coupling grows from some time on, although it tends to zero
    have hd := (hb ⟨k + 1, hk⟩).sub (hb ⟨k, by omega⟩)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.eventually_const_lt (sub_pos.2 hlt))
    have d := h.hasDerivAt_flaschkaA (k + 1)
    have apos : ∀ t, 0 < flaschkaA (q t) (k + 1) := fun t => flaschkaA_pos _ (by omega) hk
    have mono : MonotoneOn (fun t => flaschkaA (q t) (k + 1)) (Set.Ici T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
        (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
        fun t ht => ?_
      rw [interior_Ici] at ht
      exact mul_nonneg (apos t).le (by
        rw [add_tsub_cancel_right]
        exact (hT t (Set.mem_Ioi.1 ht).le).le)
    have h0 := tendsto_flaschkaA (h.tendsto_todaBond_atTop (k + 1))
    exact (apos T).not_ge (ge_of_tendsto h0 (eventually_atTop.2
      ⟨T, fun t ht => mono Set.self_mem_Ici ht ht⟩))
  intro i j hij
  have : ∀ m (hm : m < N), (i : ℕ) < m → β ⟨m, hm⟩ < β i := by
    intro m hm him
    induction m, (Nat.succ_le_of_lt him) using Nat.le_induction with
    | base => exact step i hm
    | succ m hm' ih =>
      exact (step m hm).trans (ih (by omega) (by omega))
  exact this j j.2 hij

/-- **Scattering in the open Toda chain** (Moser). There are velocities `v₀ < v₁ < ⋯` such that
`pᵢ → vᵢ` for `t → ∞` and `pᵢ → v_{N-1-i}` for `t → -∞`, and the `-vᵢ/2` are the eigenvalues of
`L`. -/
theorem IsTodaSolution.scattering (h : IsTodaSolution q p) :
    ∃ v : Fin N → ℝ, StrictMono v ∧ (∀ i, Tendsto (fun t => p t i) atTop (𝓝 (v i))) ∧
      (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (v i.rev))) ∧
      (todaL (q 0) (p 0)).charpoly = ∏ i, (X - C (-v i / 2)) := by
  obtain ⟨β, hβ⟩ := exists_tendsto_flaschkaB h
  obtain ⟨γ, hγ⟩ := exists_tendsto_flaschkaB h.reverse
  have hc := charpoly_eq_prod_of_tendsto h h.tendsto_todaBond_atTop hβ
  have anti := strictAnti_of_tendsto h hβ hc
  have past : ∀ i : Fin N, Tendsto (fun t => flaschkaB (p t) i) atBot (𝓝 (-γ i)) := fun i => by
    have := ((hγ i).comp tendsto_neg_atBot_atTop).neg
    refine this.congr fun t => ?_
    simp [flaschkaB, extendZero, neg_div]
  have hc' := charpoly_eq_prod_of_tendsto h h.tendsto_todaBond_atBot past
  -- the reversed solution has the eigenvalues `-β`, in the opposite order
  have hγanti : StrictAnti γ := by
    have hr := charpoly_eq_prod_of_tendsto h.reverse h.reverse.tendsto_todaBond_atTop hγ
    exact strictAnti_of_tendsto h.reverse hγ hr
  have rev : (fun i => -γ i) = fun i => β i.rev := by
    have m₁ : StrictMono fun i => -γ i := fun i j hij => neg_lt_neg (hγanti hij)
    have m₂ : StrictMono fun i : Fin N => β i.rev := fun i j hij => anti (Fin.rev_lt_rev.2 hij)
    refine (m₁.range_inj_of_wellFoundedLT m₂).1 (Set.ext fun x => ?_)
    have key : ∀ f : Fin N → ℝ, (todaL (q 0) (p 0)).charpoly = ∏ i, (X - C (f i)) →
        (x ∈ Set.range f ↔ (todaL (q 0) (p 0)).charpoly.IsRoot x) := by
      intro f hf
      rw [hf, isRoot_prod]
      simp [sub_eq_zero, eq_comm]
    have e : Set.range (fun i : Fin N => β i.rev) = Set.range β :=
      Fin.rev_surjective.range_comp β
    rw [e, key _ hc', key β hc]
  have lim : ∀ (l : Filter ℝ) (b : ℝ) (i : Fin N),
      Tendsto (fun t => flaschkaB (p t) i) l (𝓝 b) → Tendsto (fun t => p t i) l (𝓝 (-2 * b)) := by
    intro l b i hb
    refine (hb.const_mul (-2)).congr fun t => ?_
    rw [flaschkaB, extendZero_fin]
    ring
  refine ⟨fun i => -2 * β i, fun i j hij => ?_, fun i => lim _ _ _ (hβ i), fun i => ?_, ?_⟩
  · exact mul_lt_mul_of_neg_left (anti hij) (by norm_num)
  · have e : -γ i = β i.rev := congrFun rev i
    exact lim _ _ _ (e ▸ past i)
  · rw [hc]
    exact prod_congr rfl fun i _ => by
      rw [show -(-2 * β i) / 2 = β i by ring]

end PhysicsMath.ClassicalMechanics.Integrable
