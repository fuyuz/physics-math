module

public import PhysicsMath.Mathematics.MeanSquareLimit
public import PhysicsMath.Mathematics.PositiveInvariance
public import PhysicsMath.StatisticalMechanics.ContactProcess.CompleteGraph
public import PhysicsMath.StatisticalMechanics.ContactProcess.MeanField
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.MeanSquare

/-!
# The mean-field equation of the contact process is the limit of large graphs

On the complete graph on `N` sites the fraction `k/N` of infected sites differs from the solution
`x` of the mean-field equation `ẋ = lam x (1 - x) - x` by `E|k(t)/N - x(t)|² ≤ C/N` on every finite
time interval, if it does at the start. So the approximation of `ContactProcess/MeanField.lean` is
a theorem about the jump process. It says nothing about times that grow with `N`: for `lam > 1`
the infection dies out for every `N` in the end, while the limit equation tends to `1 - 1/lam`.
The limits `t → ∞` and `N → ∞` do not commute.

## Physical assumptions
The contact process on the complete graph (`ContactProcess/CompleteGraph.lean`): a Markov jump
process with the infection rate `lam / N` per pair of sites.

## Main results
- `kurtz_birthDeath`, `kurtz_contact`: `E|k/N - x|² ≤ C/N`
- `limits_do_not_commute_contact`: `lim_N lim_t E k/N = 0`, but
  `lim_t lim_N E k/N = 1 - 1/lam > 0`

Not covered: other graphs, times that grow with `N` (see `ContactProcess/ExtinctionTime.lean` for
the size of the time to extinction).

## References
- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov
  processes*, J. Appl. Probab. **7**, 49 (1970)
-/

@[expose] public section

open Finset Set Real Filter
open scoped Topology RealInnerProductSpace
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open ContactProcess Mathematics

variable {lam : ℝ} {x : ℝ → ℝ} {N : ℕ}

/-- A solution of the mean-field equation that starts nonnegative stays nonnegative. -/
theorem nonneg_of_solvesMeanField (hx : SolvesMeanField lam x) (h0 : 0 ≤ x 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ x t := by
  set F : (Unit → ℝ) → Unit → ℝ := fun y _ => lam * y () * (1 - y ()) - y () with hF
  have h1 : ContDiff ℝ 1 fun y : Unit → ℝ => y () := contDiff_pi.mp contDiff_id ()
  have hFd : ContDiff ℝ 1 F := contDiff_pi.mpr fun _ =>
    ((contDiff_const.mul h1).mul (contDiff_const.sub h1)).sub h1
  have hq : IsQuasipositive F := fun y _ u hu => by
    have h : y () = 0 := hu
    simp [hF, h]
  exact nonneg_of_quasipositive hFd.locallyLipschitz hq (c := fun t _ => x t)
    (fun t ht => hasDerivWithinAt_pi.mpr fun _ => hx t ht) (fun _ => h0) ht ()

/-- **The number of infected sites follows the mean-field equation**: if the processes on the
complete graphs of `N` sites start with `E|k/N - x(0)|² ≤ C₀/N`, then
`E|k(t)/N - x(t)|² ≤ C/N` on `[0, T]`, with a constant `C` that does not depend on `N`. -/
theorem kurtz_birthDeath (hlam : 0 ≤ lam) (hx : SolvesMeanField lam x) (h0 : 0 ≤ x 0)
    (C₀ T : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, N ≠ 0 → ∀ q : ℝ → Fin (N + 1) → ℝ,
      SolvesMasterEquation (fun _ => birthDeathRate N lam) q (Icc 0 T) →
      IsDistribution (q 0) → ∑ k, q 0 k * ((k.val : ℝ) / N - x 0) ^ 2 ≤ C₀ / N →
      ∀ t ∈ Icc 0 T, ∑ k, q t k * ((k.val : ℝ) / N - x t) ^ 2 ≤ C / N := by
  refine ⟨(C₀ + T * (1 + lam)) * exp ((2 * lam + 1) * T), fun N hN q hq hq0 hinit t ht => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsq : ∀ (k : Fin (N + 1)) (y : ℝ),
      ‖(k.val : ℝ) / N - y‖ ^ 2 = ((k.val : ℝ) / N - y) ^ 2 := fun k y => by
    rw [Real.norm_eq_abs, sq_abs]
  have hdrift : ∀ i : Fin (N + 1),
      ‖drift (birthDeathRate N lam) (fun k => (k.val : ℝ) / N) i
        - (lam * ((i.val : ℝ) / N) * (1 - (i.val : ℝ) / N) - (i.val : ℝ) / N)‖ ≤ 0 := fun i => by
    have h := sum_birthDeathRate_mul (N := N) (lam := lam) (fun k => (k : ℝ) / N) i
    have h1 : (i.val : ℝ) * (((i.val - 1 : ℕ) : ℝ) / N - (i.val : ℝ) / N)
        = -((i.val : ℝ) / N) := by
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · simp [h0]
      rw [Nat.cast_pred h0]
      ring
    rw [norm_le_zero_iff, sub_eq_zero]
    refine h.trans ?_
    rw [h1, Nat.cast_add_one]
    field_simp
    ring
  have hdisp : ∀ i : Fin (N + 1),
      dispersion (birthDeathRate N lam) (fun k => (k.val : ℝ) / N) i ≤ (1 + lam) / N := fun i => by
    have h := sum_birthDeathRate_mul (N := N) (lam := lam)
      (fun k => ((k : ℝ) / N - (i.val : ℝ) / N) ^ 2) i
    simp only [sub_self, zero_pow two_ne_zero, sub_zero] at h
    simp only [dispersion, Real.norm_eq_abs, sq_abs]
    rw [h]
    have h1 : (i.val : ℝ) * (((i.val - 1 : ℕ) : ℝ) / N - (i.val : ℝ) / N) ^ 2
        = (i.val : ℝ) / N / N := by
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · simp [h0]
      rw [Nat.cast_pred h0]
      ring
    have h2 : lam * i.val * (N - i.val) / N * ((((i.val + 1 : ℕ) : ℝ)) / N - (i.val : ℝ) / N) ^ 2
        = lam * ((i.val : ℝ) / N) * (1 - (i.val : ℝ) / N) / N := by
      rw [Nat.cast_add_one]
      field_simp
      ring
    rw [h1, h2, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have hi : (i.val : ℝ) / N ≤ 1 :=
      (div_le_one hN0).2 (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt)
    have hi0 : 0 ≤ (i.val : ℝ) / N := by positivity
    refine add_le_add hi ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hlam
      ((mul_le_mul hi (sub_le_self _ hi0) (sub_nonneg.2 hi) zero_le_one).trans_eq (one_mul 1))
  have hL : ∀ t ∈ Icc 0 T, ∀ i : Fin (N + 1),
      ⟪(i.val : ℝ) / N - x t,
        (lam * ((i.val : ℝ) / N) * (1 - (i.val : ℝ) / N) - (i.val : ℝ) / N)
          - (lam * x t * (1 - x t) - x t)⟫ ≤ lam * ‖(i.val : ℝ) / N - x t‖ ^ 2 := fun t ht i => by
    rw [hsq, RCLike.inner_apply, conj_trivial]
    set a : ℝ := (i.val : ℝ) / N with ha
    have ha0 : 0 ≤ a := by positivity
    have hxt := nonneg_of_solvesMeanField hx h0 ht.1
    have h : (lam * a * (1 - a) - a - (lam * x t * (1 - x t) - x t)) * (a - x t)
        = lam * (a - x t) ^ 2 - (lam * (a + x t) + 1) * (a - x t) ^ 2 := by ring
    rw [h]
    exact sub_le_self _ (mul_nonneg (add_nonneg (mul_nonneg hlam (add_nonneg ha0 hxt))
      zero_le_one) (sq_nonneg _))
  have key := meanSquare_error_le (isRateMatrix_birthDeathRate hlam) hq hq0
    (X := fun k : Fin (N + 1) => (k.val : ℝ) / N) (F := fun y => lam * y * (1 - y) - y)
    (fun t ht => (hx t ht.1).mono Icc_subset_Ici_self) hdrift hdisp hL (by positivity) ht
  simp only [hsq, zero_pow two_ne_zero, zero_add] at key
  refine key.trans ?_
  have h00 : 0 ≤ ∑ k, q 0 k * ((k.val : ℝ) / N - x 0) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hq0.nonneg k) (sq_nonneg _)
  have hη : 0 ≤ (1 + lam) / N := div_nonneg (add_nonneg zero_le_one hlam) hN0.le
  have htot : ∑ k, q 0 k * ((k.val : ℝ) / N - x 0) ^ 2 + t * ((1 + lam) / N)
      ≤ (C₀ + T * (1 + lam)) / N := by
    rw [add_div C₀, mul_div_assoc]
    exact add_le_add hinit (mul_le_mul_of_nonneg_right ht.2 hη)
  have hexp : exp ((2 * lam + 1) * t) ≤ exp ((2 * lam + 1) * T) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  rw [mul_div_right_comm]
  exact mul_le_mul htot hexp (exp_pos _).le
    ((add_nonneg h00 (mul_nonneg ht.1 hη)).trans htot)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The mean of a function of the number of infected sites. -/
private theorem sum_infectedNumber (p : Finset V → ℝ) (f : ℕ → ℝ) :
    ∑ k : Fin (Fintype.card V + 1), (∑ A with infectedNumber A = k, p A) * f k.val
      = ∑ A, p A * f A.card := by
  rw [← sum_fiberwise_of_maps_to (g := infectedNumber) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun A hA => ?_
  rw [← (mem_filter.1 hA).2]
  rfl

/-- **The same for the contact process itself**: `E(|A_t|/N - x(t))² ≤ C/N`. -/
theorem kurtz_contact (hlam : 0 ≤ lam) (hx : SolvesMeanField lam x) (h0 : 0 ≤ x 0) (C₀ T : ℝ) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V], ∀ p : ℝ → Finset V → ℝ,
      SolvesMasterEquation
        (fun _ => contactRate (⊤ : SimpleGraph V) (lam / Fintype.card V)) p (Icc 0 T) →
      IsDistribution (p 0) →
      ∑ A, p 0 A * ((A.card : ℝ) / Fintype.card V - x 0) ^ 2 ≤ C₀ / Fintype.card V →
      ∀ t ∈ Icc 0 T,
        ∑ A, p t A * ((A.card : ℝ) / Fintype.card V - x t) ^ 2 ≤ C / Fintype.card V := by
  obtain ⟨C, hC⟩ := kurtz_birthDeath hlam hx h0 C₀ T
  refine ⟨C, fun V _ _ _ p hp hp0 hinit t ht => ?_⟩
  have key := hC (Fintype.card V) Fintype.card_ne_zero _
    (solves_birthDeath_of_solves_contact hp)
    ⟨fun k => sum_nonneg fun A _ => hp0.nonneg A, by
      rw [sum_fiberwise_of_maps_to fun _ _ => mem_univ _]
      exact hp0.sum_eq_one⟩
    (by rwa [sum_infectedNumber (p 0) fun k => ((k : ℝ) / Fintype.card V - x 0) ^ 2]) t ht
  rwa [sum_infectedNumber (p t) fun k => ((k : ℝ) / Fintype.card V - x t) ^ 2] at key

/-- **The limits of long times and large graphs do not commute**: let `lam > 1` and let all sites of
the complete graph on `n + 1` sites be infected at the start. For every `n` the mean fraction of
infected sites tends to `0` for `t → ∞`. At every fixed time it tends for `n → ∞` to the solution
`x` of the mean-field equation that starts at `1`, and `x` tends to `1 - 1/lam > 0`. -/
theorem limits_do_not_commute_contact (hlam : 1 < lam)
    (p : ∀ n : ℕ, ℝ → Finset (Fin (n + 1)) → ℝ)
    (hp : ∀ n : ℕ, SolvesMasterEquation
      (fun _ => contactRate (⊤ : SimpleGraph (Fin (n + 1))) (lam / (n + 1 : ℕ))) (p n) (Ici 0))
    (h0 : ∀ n, p n 0 = Pi.single Finset.univ 1) :
    (∀ n : ℕ, Tendsto (fun t => ∑ A, p n t A * ((A.card : ℝ) / (n + 1 : ℕ))) atTop (𝓝 0)) ∧
      ∃ x : ℝ → ℝ, SolvesMeanField lam x ∧ x 0 = 1 ∧
        (∀ t, 0 ≤ t → Tendsto
          (fun n : ℕ => ∑ A, p n t A * ((A.card : ℝ) / (n + 1 : ℕ))) atTop (𝓝 (x t))) ∧
        Tendsto x atTop (𝓝 (1 - lam⁻¹)) ∧ 0 < 1 - lam⁻¹ := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam.le
  have hrate : ∀ n : ℕ, IsRateMatrix
      (contactRate (⊤ : SimpleGraph (Fin (n + 1))) (lam / (n + 1 : ℕ))) := fun n =>
    isRateMatrix_contactRate (div_nonneg hlam0 (Nat.cast_nonneg _))
  have hstart : ∀ n, IsDistribution (p n 0) := fun n => by
    rw [h0]
    exact ⟨fun A => by
      rw [Pi.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl], by simp⟩
  have hd : ∀ n, ∀ t, 0 ≤ t → IsDistribution (p n t) := fun n t ht =>
    isDistribution_of_solves_Ici (hrate n) (hp n) (hstart n) ht
  have hfrac : ∀ (n : ℕ) (A : Finset (Fin (n + 1))), (A.card : ℝ) / (n + 1 : ℕ) ≤ 1 := fun n A => by
    rw [div_le_one (by positivity)]
    exact_mod_cast A.card_le_univ.trans_eq (Fintype.card_fin _)
  have hx0 : meanFieldSolution lam 1 0 = 1 := by
    have hk : 1 - lam⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)).ne'
    rw [meanFieldSolution, mul_zero, exp_zero, mul_one, div_one, add_sub_cancel, div_self hk]
  refine ⟨fun n => ?_, meanFieldSolution lam 1, solvesMeanField_meanFieldSolution hlam one_pos,
    hx0, fun t ht => ?_, ?_, sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)⟩
  · have hlim : Tendsto (fun t => 1 - emptyProbability (p n) t) atTop (𝓝 0) := by
      simpa using (tendsto_emptyProbability (div_nonneg hlam0 (Nat.cast_nonneg _)) (hp n)
        (hstart n)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact sum_nonneg fun A _ => mul_nonneg ((hd n t ht).nonneg A) (by positivity)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 : ∀ A : Finset (Fin (n + 1)), p n t A * ((A.card : ℝ) / (n + 1 : ℕ))
          ≤ p n t A - if A = ∅ then p n t A else 0 := fun A => by
        split_ifs with hA
        · simp [hA]
        rw [sub_zero]
        exact mul_le_of_le_one_right ((hd n t ht).nonneg A) (hfrac n A)
      refine (sum_le_sum fun A _ => h1 A).trans_eq ?_
      rw [sum_sub_distrib, (hd n t ht).sum_eq_one, sum_ite_eq' Finset.univ ∅,
        ite_eq_left (Finset.mem_univ _)]
  · obtain ⟨C, hC⟩ := kurtz_contact hlam0 (solvesMeanField_meanFieldSolution hlam one_pos)
      (hx0.symm ▸ zero_le_one) 0 t
    refine tendsto_sum_mul_of_sum_mul_sq_le (C := C) (V := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
      (fun n => (hd n t ht).nonneg) (fun n => (hd n t ht).sum_eq_one)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) fun n => ?_
    have hcard : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
    have key := hC (Fin (n + 1)) (p n) (by
        rw [hcard]
        exact fun u hu A => (hp n u hu.1 A).mono Icc_subset_Ici_self) (hstart n) (by
        have h : ∑ A, p n 0 A * ((A.card : ℝ) / (n + 1 : ℕ) - 1) ^ 2 = 0 := by
          refine sum_eq_zero fun A _ => ?_
          rcases eq_or_ne A Finset.univ with rfl | hA
          · rw [card_univ, hcard, div_self (by positivity), sub_self, zero_pow two_ne_zero,
              mul_zero]
          · rw [h0, Pi.single_eq_of_ne hA, zero_mul]
        rw [hcard, hx0, h, zero_div]) t ⟨ht, le_rfl⟩
    rwa [hcard] at key
  · exact tendsto_of_solvesMeanField hlam (solvesMeanField_meanFieldSolution hlam one_pos)
      (hx0.symm ▸ one_pos)

end PhysicsMath.StatisticalMechanics.PopulationProcesses
