module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.ClassicalMechanics.Integrable.Toda
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The solutions of the open Toda chain exist for all times

Every initial state of the chain has a solution on the whole time axis, so that the statements about
solutions in `Toda.lean` and `TodaScattering.lean` are about all of its motions. The force
`e^x` is first replaced by `e^{min x M}`, which is Lipschitz continuous; the energy of the modified
system is conserved and, for large `M`, keeps the arguments below `M`. Exact; no new postulate.

## Main results
- `exists_isTodaSolution`: a solution with given positions and momenta at `t = 0`
-/

@[expose] public section

open Finset Real PhysicsMath.Mathematics intervalIntegral
open scoped NNReal

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ}

/-- The force with a cut-off, `e^{min x M}`. -/
private noncomputable def cutExp (M x : ℝ) : ℝ := exp (min x M)

/-- Its primitive, which equals `e^x` below the cut-off. -/
private noncomputable def cutPrim (M x : ℝ) : ℝ := 1 + ∫ y in (0 : ℝ)..x, cutExp M y

private theorem continuous_cutExp (M : ℝ) : Continuous (cutExp M) :=
  continuous_exp.comp (continuous_id.min continuous_const)

private theorem hasDerivAt_cutPrim (M x : ℝ) : HasDerivAt (cutPrim M) (cutExp M x) x :=
  ((continuous_cutExp M).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add 1

private theorem cutPrim_of_le {M x : ℝ} (hM : 0 ≤ M) (hx : x ≤ M) : cutPrim M x = exp x := by
  have e : ∫ y in (0 : ℝ)..x, cutExp M y = ∫ y in (0 : ℝ)..x, exp y := by
    refine integral_congr fun y hy => ?_
    have : y ≤ M := hy.2.trans (max_le hM hx)
    simp only [cutExp, min_eq_left this]
  rw [cutPrim, e, integral_exp, exp_zero, add_sub_cancel]

private theorem monotone_cutPrim (M : ℝ) : Monotone (cutPrim M) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_cutPrim M x).differentiableAt) fun x => by
    rw [(hasDerivAt_cutPrim M x).deriv]
    exact (exp_pos _).le

private theorem cutPrim_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ cutPrim M x := by
  rcases le_total x M with h | h
  · rw [cutPrim_of_le hM h]
    exact (exp_pos _).le
  · have := monotone_cutPrim M h
    rw [cutPrim_of_le hM le_rfl] at this
    exact (exp_pos M).le.trans this

private theorem lipschitzWith_cutExp (M : ℝ) : LipschitzWith (exp M).toNNReal (cutExp M) := by
  have h : LipschitzOnWith (exp M).toNNReal exp (Set.Iic M) := by
    refine (convex_Iic M).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => differentiableAt_exp) fun x hx => ?_
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, norm_of_nonneg (exp_pos _).le,
      Real.coe_toNNReal _ (exp_pos _).le]
    exact exp_le_exp.2 hx
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (h.dist_le_mul _ (min_le_right x M) _ (min_le_right y M)).trans ?_
  gcongr
  rw [dist_eq, dist_eq]
  exact (abs_min_sub_min_le_max x M y M).trans (by simp)

/-- The difference of positions `q_{k-1} - q_k` across the `k`-th bond. -/
private noncomputable def gap (q : Fin N → ℝ) (k : ℕ) : ℝ :=
  extendZero q (k - 1) - extendZero q k

private noncomputable def cutBond (M : ℝ) (q : Fin N → ℝ) (k : ℕ) : ℝ :=
  if 0 < k ∧ k < N then cutExp M (gap q k) else 0

private theorem todaBond_eq_gap (q : Fin N → ℝ) (k : ℕ) :
    todaBond q k = if 0 < k ∧ k < N then exp (gap q k) else 0 := by
  by_cases h : 0 < k ∧ k < N
  · have h1 : k - 1 < N := by omega
    rw [ite_eq_left h, todaBond_of_mem q h.1 h.2, gap, extendZero, extendZero, dite_eq_left h1,
      dite_eq_left h.2]
  · rw [ite_eq_right h, todaBond, dite_eq_right h]

private theorem sum_mul_force (v : Fin N → ℝ) (b : ℕ → ℝ) (h0 : b 0 = 0) (hN : b N = 0) :
    ∑ i : Fin N, v i * (b i - b (i + 1))
      + ∑ k ∈ range N, b k * (extendZero v (k - 1) - extendZero v k) = 0 := by
  have e : ∑ i : Fin N, v i * (b i - b (i + 1))
      = ∑ i ∈ range N, extendZero v i * (b i - b (i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => extendZero v i * (b i - b (i + 1))]
    simp only [extendZero_fin]
  have shift : ∑ i ∈ range N, extendZero v i * b (i + 1)
      = ∑ k ∈ range N, b k * extendZero v (k - 1) := by
    have h := sum_range_succ' (fun k => b k * extendZero v (k - 1)) N
    rw [sum_range_succ, hN, h0, zero_mul, zero_mul, add_zero, add_zero] at h
    rw [h]
    exact sum_congr rfl fun i _ => by rw [add_tsub_cancel_right, mul_comm]
  rw [e]
  simp only [mul_sub, sum_sub_distrib]
  rw [shift, sum_congr rfl fun i (_ : i ∈ range N) => mul_comm (extendZero v i) (b i)]
  ring

/-- The vector field of the chain with the cut-off force. -/
private noncomputable def cutField (M : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (z.2, fun i => cutBond M z.1 i - cutBond M z.1 (i + 1))

private theorem exists_lipschitzWith_cutField (M : ℝ) :
    ∃ K, LipschitzWith K (cutField (N := N) M) := by
  have hext : ∀ k, ∃ K, LipschitzWith K fun q : Fin N → ℝ => extendZero q k := by
    intro k
    by_cases h : k < N
    · have e : (fun q : Fin N → ℝ => extendZero q k) = fun q => q ⟨k, h⟩ :=
        funext fun q => dite_eq_left h
      exact ⟨1, e ▸ LipschitzWith.eval _⟩
    · have e : (fun q : Fin N → ℝ => extendZero q k) = fun _ => 0 :=
        funext fun q => dite_eq_right h
      exact ⟨0, e ▸ LipschitzWith.const 0⟩
  have hb : ∀ k, ∃ K, LipschitzWith K fun q : Fin N → ℝ => cutBond M q k := by
    intro k
    by_cases h : 0 < k ∧ k < N
    · obtain ⟨K₁, h₁⟩ := hext (k - 1)
      obtain ⟨K₂, h₂⟩ := hext k
      have e : (fun q : Fin N → ℝ => cutBond M q k) = fun q => cutExp M (gap q k) :=
        funext fun q => ite_eq_left h
      refine ⟨(exp M).toNNReal * (K₁ + K₂), ?_⟩
      rw [e]
      exact (lipschitzWith_cutExp M).comp (h₁.sub h₂)
    · have e : (fun q : Fin N → ℝ => cutBond M q k) = fun _ => 0 :=
        funext fun q => ite_eq_right h
      exact ⟨0, e ▸ LipschitzWith.const 0⟩
  choose K hK using hb
  set C := ∑ i : Fin N, (K i + K (i + 1)) with hC
  have hforce : LipschitzWith C fun q : Fin N → ℝ =>
      fun i : Fin N => cutBond M q i - cutBond M q (i + 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    refine ((hK i).sub (hK (i + 1))).dist_le_mul x y |>.trans ?_
    gcongr
    exact single_le_sum (f := fun i : Fin N => K i + K (i + 1)) (fun _ _ => zero_le)
      (mem_univ i)
  exact ⟨_, LipschitzWith.prod_snd.prodMk (hforce.comp LipschitzWith.prod_fst)⟩

/-- The energy of the chain with the cut-off force. -/
private noncomputable def cutEnergy (M : ℝ) (q p : Fin N → ℝ) : ℝ :=
  (∑ i, p i ^ 2) / 2
    + ∑ k ∈ range N, if 0 < k ∧ k < N then cutPrim M (gap q k) else 0

/-- The chain with the cut-off force conserves its energy. -/
private theorem cutEnergy_eq {M : ℝ} {q p : ℝ → Fin N → ℝ}
    (dq : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t)
    (dp : ∀ t i, HasDerivAt (fun s => p s i) (cutBond M (q t) i - cutBond M (q t) (i + 1)) t)
    (t : ℝ) : cutEnergy M (q t) (p t) = cutEnergy M (q 0) (p 0) := by
  set W : ℝ → ℕ → ℝ := fun t k => if 0 < k ∧ k < N then cutPrim M (gap (q t) k) else 0 with hW
  set H := fun t => (∑ i, p t i ^ 2) / 2 + ∑ k ∈ range N, W t k with hH
  have dext : ∀ t k, HasDerivAt (fun s => extendZero (q s) k) (extendZero (p t) k) t := by
    intro t k
    unfold extendZero
    split_ifs with h
    exacts [dq t _, hasDerivAt_const _ _]
  have dW : ∀ t k, HasDerivAt (fun s => W s k)
      (cutBond M (q t) k * (extendZero (p t) (k - 1) - extendZero (p t) k)) t := by
    intro t k
    by_cases h : 0 < k ∧ k < N
    · simp only [hW, cutBond, ite_eq_left h]
      exact (hasDerivAt_cutPrim M _).comp t ((dext t (k - 1)).sub (dext t k))
    · simp only [hW, cutBond, ite_eq_right h, zero_mul]
      exact hasDerivAt_const _ _
  have dH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      (dp t i).fun_pow 2).div_const 2
    have h2 := HasDerivAt.fun_sum (u := range N) fun k (_ : k ∈ range N) => dW t k
    refine (h1.fun_add h2).congr_deriv ?_
    have e : (∑ i, ((2 : ℕ) : ℝ) * p t i ^ (2 - 1)
          * (cutBond M (q t) i - cutBond M (q t) (i + 1))) / 2
        = ∑ i : Fin N, p t i * (cutBond M (q t) i - cutBond M (q t) (i + 1)) := by
      rw [sum_div]
      exact sum_congr rfl fun i _ => by
        push_cast
        ring
    rw [e]
    exact sum_mul_force (p t) _ (by simp [cutBond]) (by simp [cutBond])
  exact is_const_of_deriv_eq_zero (fun s => (dH s).differentiableAt) (fun s => (dH s).deriv) t 0

/-- **The open Toda chain has a solution for all times** with any given positions and momenta at
`t = 0`. -/
theorem exists_isTodaSolution (q₀ p₀ : Fin N → ℝ) :
    ∃ q p : ℝ → Fin N → ℝ, IsTodaSolution q p ∧ q 0 = q₀ ∧ p 0 = p₀ := by
  set E := todaEnergy q₀ p₀ with hE
  have hE0 : 0 ≤ E := (todaBond_nonneg q₀ 0).trans (by
    rw [todaBond_zero, hE, todaEnergy]
    exact add_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
      (sum_nonneg fun _ _ => todaBond_nonneg _ _))
  set M := log (E + 1) + ∑ k ∈ range N, |gap q₀ k| with hM
  have hlog : 0 ≤ log (E + 1) := log_nonneg (by linarith)
  have hsum : 0 ≤ ∑ k ∈ range N, |gap q₀ k| := sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M := add_nonneg hlog hsum
  have hEM : E < exp M := by
    have : exp (log (E + 1)) ≤ exp M := exp_le_exp.2 (le_add_of_nonneg_right hsum)
    rw [exp_log (by linarith)] at this
    linarith
  have hgap0 : ∀ k < N, gap q₀ k ≤ M := fun k hk =>
    (le_abs_self _).trans ((single_le_sum (f := fun k => |gap q₀ k|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hk)).trans (le_add_of_nonneg_left hlog))
  -- the flow of the system with the cut-off
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutField (N := N) M
  obtain ⟨Z, -, hZ0, hZ⟩ := exists_isTame_flow (b := fun _ => cutField M) (K := K)
    (hK.continuous.comp continuous_snd) fun _ => hK
  set q := fun t => (Z t (q₀, p₀)).1 with hq
  set p := fun t => (Z t (q₀, p₀)).2 with hp
  have dq : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t := fun t i =>
    hasDerivAt_pi.1 (hZ (q₀, p₀) t).fst i
  have dp : ∀ t i, HasDerivAt (fun s => p s i)
      (cutBond M (q t) i - cutBond M (q t) (i + 1)) t := fun t i =>
    hasDerivAt_pi.1 (hZ (q₀, p₀) t).snd i
  have q0 : q 0 = q₀ := by simp only [hq, hZ0]
  have p0 : p 0 = p₀ := by simp only [hp, hZ0]
  have H0 : cutEnergy M (q 0) (p 0) = E := by
    rw [hE, todaEnergy, todaPotential, cutEnergy, q0, p0]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [todaBond_eq_gap]
    split_ifs
    exacts [cutPrim_of_le hM0 (hgap0 k (mem_range.1 hk)), rfl]
  have below : ∀ t k, 0 < k → k < N → gap (q t) k ≤ M := by
    intro t k h0 hk
    by_contra hc
    set W : ℕ → ℝ := fun j => if 0 < j ∧ j < N then cutPrim M (gap (q t) j) else 0 with hW
    have h1 : exp M ≤ W k := by
      simp only [hW, ite_eq_left (And.intro h0 hk)]
      rw [← cutPrim_of_le hM0 le_rfl]
      exact monotone_cutPrim M (le_of_not_ge hc)
    have h2 : W k ≤ ∑ j ∈ range N, W j :=
      single_le_sum (fun j _ => by
        simp only [hW]
        split_ifs
        exacts [cutPrim_nonneg hM0 _, le_rfl]) (mem_range.2 hk)
    have h3 : ∑ j ∈ range N, W j ≤ cutEnergy M (q t) (p t) :=
      le_add_of_nonneg_left (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    rw [cutEnergy_eq dq dp, H0] at h3
    linarith
  have bond : ∀ t k, cutBond M (q t) k = todaBond (q t) k := by
    intro t k
    rw [todaBond_eq_gap, cutBond]
    split_ifs with h
    · rw [cutExp, min_eq_left (below t k h.1 h.2)]
    · rfl
  exact ⟨q, p, ⟨dq, fun t i => by simpa only [bond] using dp t i⟩, q0, p0⟩

end PhysicsMath.ClassicalMechanics.Integrable
