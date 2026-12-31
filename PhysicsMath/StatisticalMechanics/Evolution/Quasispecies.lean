module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.HalfLineODE
public import PhysicsMath.Mathematics.Logistic
public import PhysicsMath.Mathematics.PerronFrobenius
public import PhysicsMath.Mathematics.PositiveInvariance
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Relaxation

/-!
# Eigen's quasispecies and the error threshold

A population of types with the fractions `x i` that replicate with errors. A type `j` replicates at
the rate `f j`, and its copy is of the type `i` with the probability `Q i j`. With
`W i j = Q i j f j` the fractions obey `x i' = ∑ j, W i j x j - x i ∑ j k, W j k x k`.

If `W` is irreducible there is **exactly one stationary distribution**, the quasispecies, its mean
fitness is Perron's root of `W`, and **every solution tends to it**: weighted with the left
eigenvector of Perron, the fractions obey the master equation of a Markov chain.

**The error threshold**: a master sequence of fitness `σ > 1` is copied without error with the
probability `q`; all other sequences have fitness `1`, and errors are never undone. The master
survives exactly if `σ q > 1`, with the fraction `(σ q - 1)/(σ - 1)`. If a sequence of length `L`
is copied without error with the probability `q ^ L`, this bounds its length by
`L < log σ / (-log q)`.

## Physical assumptions
The growth rates and the model of mutation are inputs that describe the types. The population is
large.

## Main definitions
- `mutationMatrix Q f`, `quasispeciesField W`, `SolvesQuasispecies W x`

## Main results
- `exists_solvesQuasispecies`, `SolvesQuasispecies.isDistribution`
- `exists_quasispecies`: **the quasispecies**, and every solution tends to it
- `existsUnique_stationary_quasispecies`
- `sum_mutationMatrix_mulVec`: the mean rate of production is the mean fitness
- `tendsto_master_fraction`, `tendsto_master_extinct`: **the error threshold**
- `one_lt_mul_pow_iff`: the largest length

## References
- M. Eigen, *Selforganization of matter and the evolution of biological macromolecules*,
  Naturwissenschaften **58**, 465 (1971), doi 10.1007/BF00623322
-/

@[expose] public section

open Set Real Filter Matrix
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open Canonical Mathematics Mathematics.PerronFrobenius StochasticThermodynamics

variable {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}

/-- The matrix `W i j = Q i j f j`: `j` replicates at the rate `f j`, and the copy is of the type
`i` with the probability `Q i j`. -/
def mutationMatrix (Q : Matrix ι ι ℝ) (f : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => Q i j * f j

/-- The right-hand side `(W x) i - x i ∑ j, (W x) j` of the equation of the quasispecies. -/
def quasispeciesField (W : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (W *ᵥ x) i - x i * ∑ j, (W *ᵥ x) j

/-- **The equation of the quasispecies** for all times `t ≥ 0`. -/
def SolvesQuasispecies (W : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (quasispeciesField W (x t)) (Ici 0) t

/-- If every copy is of some type, the types are produced at the total rate `∑ f j x j`. -/
theorem sum_mutationMatrix_mulVec {Q : Matrix ι ι ℝ} (hQ : ∀ j, ∑ i, Q i j = 1) (f y : ι → ℝ) :
    ∑ i, (mutationMatrix Q f *ᵥ y) i = ∑ j, f j * y j := by
  simp only [mulVec, dotProduct, mutationMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hQ j, one_mul]

omit [Fintype ι] in
/-- Errors that connect all types make `W` irreducible. -/
theorem isIrreducibleMetzler_mutationMatrix {Q : Matrix ι ι ℝ} {f : ι → ℝ}
    (hQ : IsIrreducibleMetzler Q) (hf : ∀ j, 0 < f j) :
    IsIrreducibleMetzler (mutationMatrix Q f) where
  offDiag_nonneg i j h := mul_nonneg (hQ.offDiag_nonneg i j h) (hf j).le
  connected i j := (hQ.connected i j).lift id fun _ b h => ⟨h.1, mul_pos h.2 (hf b)⟩

/-- A linear equation `y' = W y` with `W ≥ 0` off the diagonal keeps `y` nonnegative. -/
private theorem isQuasipositive_mulVec (hW : IsIrreducibleMetzler W) :
    IsQuasipositive fun y : ι → ℝ => W *ᵥ y := fun y hy i hi => by
  refine Finset.sum_nonneg fun j _ => ?_
  rcases eq_or_ne i j with rfl | h
  · rw [hi, mul_zero]
  · exact mul_nonneg (hW.offDiag_nonneg i j h) (hy j)

private theorem lipschitzWith_mulVec (W : Matrix ι ι ℝ) :
    ∃ L, LipschitzWith L fun y : ι → ℝ => W *ᵥ y :=
  ⟨_, (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)).lipschitzWith⟩

private theorem hasDerivWithinAt_dot (u : ι → ℝ) {y : ℝ → ι → ℝ} {d : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt y d s t) :
    HasDerivWithinAt (fun t => u ⬝ᵥ y t) (u ⬝ᵥ d) s t :=
  HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pi.1 h i).const_mul (u i)

namespace SolvesQuasispecies

variable (h : SolvesQuasispecies W x)
include h

theorem continuousOn : ContinuousOn x (Ici 0) := fun t ht => (h t ht).continuousWithinAt

private theorem continuousOn_rate : ContinuousOn (fun t => ∑ j, (W *ᵥ x t) j) (Ici 0) := by
  obtain ⟨L, hL⟩ := lipschitzWith_mulVec W
  exact continuousOn_finsetSum _ fun j _ =>
    (continuous_apply j).comp_continuousOn (hL.continuous.comp_continuousOn h.continuousOn)

/-- The fractions keep the sum `1`, whatever the matrix. -/
theorem sum_eq_one (h0 : ∑ i, x 0 i = 1) {t : ℝ} (ht : 0 ≤ t) : ∑ i, x t i = 1 := by
  set Φ := fun t => ∑ j, (W *ᵥ x t) j with hΦ
  have hΦc : ContinuousOn Φ (Ici 0) := h.continuousOn_rate
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => ∑ i, x u i - 1)
      (-Φ s * (∑ i, x s i - 1)) (Ici 0) s := fun s hs => by
    refine ((HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_pi.1 (h s hs) i).sub_const
      1).congr_deriv ?_
    simp only [quasispeciesField, Finset.sum_sub_distrib, ← Finset.sum_mul, hΦ]
    ring
  have := eq_mul_exp_of_hasDerivWithinAt (c := fun s => -Φ s) hΦc.neg hd ht
  rwa [h0, sub_self, zero_mul, sub_eq_zero] at this

/-- **The fractions stay a probability distribution.** -/
theorem isDistribution (hW : IsIrreducibleMetzler W) (h0 : IsDistribution (x 0)) {t : ℝ}
    (ht : 0 ≤ t) : IsDistribution (x t) := by
  set Φ := fun t => ∑ j, (W *ᵥ x t) j with hΦ
  have hΦc : ContinuousOn Φ (Ici 0) := h.continuousOn_rate
  refine ⟨?_, h.sum_eq_one h0.sum_eq_one ht⟩
  -- without the loss term the equation is linear
  set E := fun t => ∫ s in (0 : ℝ)..t, Φ (max s 0) with hE
  have hΦm : Continuous fun s => Φ (max s 0) :=
    hΦc.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hEd : ∀ s, HasDerivAt E (Φ (max s 0)) s := fun s =>
    (hΦm.integral_hasStrictDerivAt 0 s).hasDerivAt
  set y := fun t => exp (E t) • x t with hy
  have hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (W *ᵥ y s) (Ici 0) s := fun s hs => by
    refine ((hEd s).exp.hasDerivWithinAt.smul (h s hs)).congr_deriv ?_
    rw [max_eq_left (show 0 ≤ s from hs), hy]
    ext i
    simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, quasispeciesField, hΦ]
    ring
  obtain ⟨L, hL⟩ := lipschitzWith_mulVec W
  intro i
  have := nonneg_of_quasipositive hL.locallyLipschitz (isQuasipositive_mulVec hW) hyd
    (fun j => mul_nonneg (exp_pos _).le (h0.nonneg j)) ht i
  exact nonneg_of_mul_nonneg_right this (exp_pos _)

end SolvesQuasispecies

/-- A distribution has a positive scalar product with a positive vector. -/
private theorem dot_pos {u y : ι → ℝ} (hu : ∀ i, 0 < u i) (hy : IsDistribution y) :
    0 < u ⬝ᵥ y := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, y i ≠ 0 by rw [hy.sum_eq_one]; exact one_ne_zero)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (hy.nonneg j))
    ⟨i, Finset.mem_univ i, mul_pos (hu i) (lt_of_le_of_ne (hy.nonneg i) hi.symm)⟩

/-- **Solutions exist for all times** from every distribution. -/
theorem exists_solvesQuasispecies [Nonempty ι] (hW : IsIrreducibleMetzler W) {x₀ : ι → ℝ}
    (h0 : IsDistribution x₀) : ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ SolvesQuasispecies W x := by
  obtain ⟨u, hu, hWu⟩ := exists_pos_eigenvector hW.transpose
  rw [perronRoot_transpose hW] at hWu
  set lam := perronRoot W with hlam
  obtain ⟨L, hL⟩ := lipschitzWith_mulVec W
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_of_lipschitzWith hL x₀
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i := fun t ht i =>
    nonneg_of_quasipositive hL.locallyLipschitz (isQuasipositive_mulVec hW)
      (fun s _ => (hy s).hasDerivWithinAt) (by rw [hy0]; exact h0.nonneg) ht i
  -- the total is positive, because its weighted form grows exponentially
  have hpos : ∀ t, 0 ≤ t → 0 < ∑ i, y t i := by
    intro t ht
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => u ⬝ᵥ y s)
        (lam * (u ⬝ᵥ y s)) (Ici 0) s := fun s _ => by
      refine (hasDerivWithinAt_dot u (hy s).hasDerivWithinAt).congr_deriv ?_
      rw [dotProduct_mulVec, ← mulVec_transpose, hWu, smul_dotProduct, smul_eq_mul]
    have he := eq_mul_exp_of_hasDerivWithinAt (c := fun _ => lam) continuousOn_const hd ht
    have h1 : 0 < u ⬝ᵥ y t := by
      rw [he, hy0]
      exact mul_pos (dot_pos hu h0) (exp_pos _)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    exact Finset.sum_pos' (fun j _ => hnn t ht j) ⟨i, Finset.mem_univ i,
      lt_of_le_of_ne (hnn t ht i) (right_ne_zero_of_mul hi).symm⟩
  refine ⟨fun t => (∑ i, y t i)⁻¹ • y t, ?_, fun t ht => ?_⟩
  · simp only [hy0, h0.sum_eq_one, inv_one, one_smul]
  have hS : HasDerivAt (fun t => ∑ i, y t i) (∑ i, (W *ᵥ y t) i) t :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hy t) i
  have hne := (hpos t ht).ne'
  refine ((hS.inv hne).smul (hy t)).hasDerivWithinAt.congr_deriv ?_
  ext i
  simp only [quasispeciesField, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.inv_apply, ← Finset.mul_sum]
  field_simp
  ring

/-! ### The quasispecies -/

variable [DecidableEq ι]

/-- The rates `u j W j i / u i` of the jumps from `i` to `j`, for a left eigenvector `u`. -/
private noncomputable def chain (W : Matrix ι ι ℝ) (u : ι → ℝ) (i j : ι) : ℝ := u j * W j i / u i

private theorem masterRHS_chain {u : ι → ℝ} {lam : ℝ} (hu : ∀ i, 0 < u i)
    (hWu : Wᵀ *ᵥ u = lam • u) (y : ι → ℝ) (i : ι) :
    masterRHS (chain W u) (fun k => u k * y k) i = u i * (W *ᵥ y) i - lam * (u i * y i) := by
  have e : masterRHS (chain W u) (fun k => u k * y k) i
      = ∑ j, (u j * y j * chain W u j i - u i * y i * chain W u i j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [ite_eq_right hji, ite_eq_right hji.symm]
  have h1 : ∀ j, u j * y j * chain W u j i = u i * (W i j * y j) := fun j => by
    have := (hu j).ne'
    unfold chain
    field_simp
  have h2 : ∑ j, u i * y i * chain W u i j = lam * (u i * y i) := by
    have h3 : ∑ j, W j i * u j = lam * u i := by
      simpa [mulVec, dotProduct] using congrFun hWu i
    have h4 : ∑ j, chain W u i j = lam := by
      simp only [chain, ← Finset.sum_div, mul_comm (u _)]
      rw [h3, mul_div_assoc, div_self (hu i).ne', mul_one]
    rw [← Finset.mul_sum, h4, mul_comm]
  rw [e, Finset.sum_sub_distrib, h2, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum]
  simp only [mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
private theorem isRateMatrix_chain (hW : IsIrreducibleMetzler W) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    IsRateMatrix (chain W u) := fun i j h =>
  div_nonneg (mul_nonneg (hu j).le (hW.offDiag_nonneg j i h.symm)) (hu i).le

omit [Fintype ι] [DecidableEq ι] in
private theorem isIrreducible_chain (hW : IsIrreducibleMetzler W) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) : IsIrreducible (chain W u) := fun i j =>
  (hW.transpose.connected i j).lift id fun a b h =>
    ⟨h.1, div_pos (mul_pos (hu b) h.2) (hu a)⟩

/-- **The quasispecies**: an irreducible `W` has a positive distribution `v` with
`W v = λ v`, `λ` Perron's root, and every solution that starts from a distribution tends to it. -/
theorem exists_quasispecies [Nonempty ι] (hW : IsIrreducibleMetzler W) :
    ∃ v : ι → ℝ, IsDistribution v ∧ (∀ i, 0 < v i) ∧ W *ᵥ v = perronRoot W • v ∧
      ∀ x, SolvesQuasispecies W x → IsDistribution (x 0) → Tendsto x atTop (𝓝 v) := by
  obtain ⟨u, hu, hWu⟩ := exists_pos_eigenvector hW.transpose
  rw [perronRoot_transpose hW] at hWu
  set lam := perronRoot W with hlam
  obtain ⟨v₀, hv₀, hWv₀⟩ := exists_pos_eigenvector hW
  have hS : 0 < ∑ i, v₀ i := Finset.sum_pos (fun i _ => hv₀ i) Finset.univ_nonempty
  set v := (∑ i, v₀ i)⁻¹ • v₀ with hv
  have hvpos : ∀ i, 0 < v i := fun i => mul_pos (inv_pos.2 hS) (hv₀ i)
  have hvd : IsDistribution v := ⟨fun i => (hvpos i).le, by
    simp only [hv, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS.ne']⟩
  have hWv : W *ᵥ v = lam • v := by
    rw [hv, mulVec_smul, hWv₀, smul_comm]
  refine ⟨v, hvd, hvpos, hWv, fun x hx h0 => ?_⟩
  -- the stationary distribution of the chain
  set U := u ⬝ᵥ v with hU
  have hUpos : 0 < U := dot_pos hu hvd
  set P : ι → ℝ := fun i => u i * (U⁻¹ * v i) with hP
  have hPd : IsDistribution P := by
    refine ⟨fun i => mul_nonneg (hu i).le (mul_nonneg (inv_nonneg.2 hUpos.le) (hvpos i).le), ?_⟩
    simp only [hP, mul_left_comm (u _), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hUpos.ne'
  have hPs : IsStationaryDistribution (chain W u) P := fun i => by
    have := masterRHS_chain (W := W) hu hWu (U⁻¹ • v) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_smul, hWv] at this
    rw [hP, this]
    ring
  -- the weighted fractions solve the master equation
  have hZ : ∀ t, 0 ≤ t → 0 < u ⬝ᵥ x t := fun t ht => dot_pos hu (hx.isDistribution hW h0 ht)
  set p : ℝ → ι → ℝ := fun t i => u i * ((u ⬝ᵥ x t)⁻¹ * x t i) with hp
  have hpd : SolvesMasterEquation (fun _ => chain W u) p (Ici 0) := by
    intro t ht i
    have hne := (hZ t ht).ne'
    have hZd : HasDerivWithinAt (fun s => u ⬝ᵥ x s)
        ((u ⬝ᵥ x t) * (lam - ∑ j, (W *ᵥ x t) j)) (Ici 0) t := by
      refine (hasDerivWithinAt_dot u (hx t ht)).congr_deriv ?_
      have : quasispeciesField W (x t) = W *ᵥ x t - (∑ j, (W *ᵥ x t) j) • x t := by
        ext k
        simp only [quasispeciesField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (x t k)]
      rw [this, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, hWu,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    refine (((hZd.fun_inv hne).fun_mul (hasDerivWithinAt_pi.1 (hx t ht) i)).const_mul
      (u i)).congr_deriv ?_
    have := masterRHS_chain (W := W) hu hWu ((u ⬝ᵥ x t)⁻¹ • x t) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_smul] at this
    rw [hp]
    refine Eq.trans ?_ this.symm
    simp only [quasispeciesField]
    field_simp
    ring
  have hsum : ∀ t, 0 ≤ t → ∑ i, p t i = 1 := fun t ht => by
    simp only [hp, mul_left_comm (u _), ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hZ t ht).ne'
  have hlim := tendsto_of_solvesMasterEquation (isRateMatrix_chain hW hu)
    (isIrreducible_chain hW hu) hPd hPs hpd (hsum 0 le_rfl)
  -- back to the fractions
  have hq : ∀ i, Tendsto (fun t => p t i / u i) atTop (𝓝 (U⁻¹ * v i)) := fun i => by
    have := (hlim i).div_const (u i)
    rwa [hP, mul_div_cancel_left₀ _ (hu i).ne'] at this
  have hqs := tendsto_finsetSum Finset.univ fun i _ => hq i
  rw [← Finset.mul_sum, hvd.sum_eq_one, mul_one] at hqs
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (hq i).div hqs (inv_ne_zero hUpos.ne')
  rw [mul_div_cancel_left₀ _ (inv_ne_zero hUpos.ne')] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : ∀ k, p t k / u k = (u ⬝ᵥ x t)⁻¹ * x t k := fun k => by
    rw [hp, mul_div_cancel_left₀ _ (hu k).ne']
  simp only [Pi.div_apply, e, ← Finset.mul_sum, (hx.isDistribution hW h0 ht).sum_eq_one, mul_one]
  exact mul_div_cancel_left₀ _ (inv_ne_zero (hZ t ht).ne')

/-- **Exactly one distribution is stationary.** -/
theorem existsUnique_stationary_quasispecies [Nonempty ι] (hW : IsIrreducibleMetzler W) :
    ∃! v : ι → ℝ, IsDistribution v ∧ quasispeciesField W v = 0 := by
  obtain ⟨v, hv, -, hWv, hlim⟩ := exists_quasispecies hW
  refine ⟨v, ⟨hv, ?_⟩, fun w ⟨hw, hw0⟩ => ?_⟩
  · ext i
    simp only [quasispeciesField, hWv, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hv.sum_eq_one, Pi.zero_apply]
    ring
  have hsol : SolvesQuasispecies W fun _ => w := fun t _ => by
    rw [hw0]
    exact hasDerivWithinAt_const _ _ _
  exact tendsto_nhds_unique tendsto_const_nhds (hlim _ hsol hw)

/-! ### The error threshold -/

section Threshold

variable {Q : Matrix ι ι ℝ} {f : ι → ℝ} {m : ι} {σ q : ℝ}

/-- Without back mutation and with the fitness `1` of all others, the fraction of the master obeys
the logistic equation `y' = y ((σ q - 1) - (σ - 1) y)`. -/
private theorem master_equation (hQ : ∀ j, ∑ i, Q i j = 1) (hback : ∀ j, j ≠ m → Q m j = 0)
    (hq : Q m m = q) (hm : f m = σ) (hf : ∀ j, j ≠ m → f j = 1) {y : ι → ℝ}
    (hy : ∑ i, y i = 1) :
    quasispeciesField (mutationMatrix Q f) y m = y m * ((σ * q - 1) - (σ - 1) * y m) := by
  have h1 : (mutationMatrix Q f *ᵥ y) m = q * σ * y m := by
    refine (Finset.sum_eq_single m (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ m) h).trans
      ?_
    · simp only [mutationMatrix, Matrix.of_apply, hback j hj, zero_mul]
    · simp only [mutationMatrix, Matrix.of_apply, hq, hm]
  have h2 : ∑ j, f j * y j = 1 + (σ - 1) * y m := by
    have : ∀ j, f j * y j = y j + if j = m then (σ - 1) * y m else 0 := fun j => by
      split_ifs with h
      · rw [h, hm]
        ring
      · rw [hf j h, one_mul, add_zero]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, hy,
      Finset.sum_ite_eq' Finset.univ m fun _ => (σ - 1) * y m, ite_eq_left (Finset.mem_univ m)]
  rw [quasispeciesField, h1, sum_mutationMatrix_mulVec hQ, h2]
  ring

/-- **Above the error threshold**, `σ q > 1`, a master that is present keeps the fraction
`(σ q - 1)/(σ - 1)`. -/
theorem tendsto_master_fraction (hQ : ∀ j, ∑ i, Q i j = 1) (hback : ∀ j, j ≠ m → Q m j = 0)
    (hq : Q m m = q) (hm : f m = σ) (hf : ∀ j, j ≠ m → f j = 1) (hσ : 1 < σ) (hsq : 1 < σ * q)
    (h : SolvesQuasispecies (mutationMatrix Q f) x) (h1 : ∑ i, x 0 i = 1)
    (h0 : 0 < x 0 m) :
    Tendsto (fun t => x t m) atTop (𝓝 ((σ * q - 1) / (σ - 1))) :=
  tendsto_logistic_of_pos (sub_pos.2 hsq) (sub_pos.2 hσ) (fun t ht =>
    (hasDerivWithinAt_pi.1 (h t ht) m).congr_deriv
      (master_equation hQ hback hq hm hf (h.sum_eq_one h1 ht))) h0

/-- **Below the error threshold**, `σ q ≤ 1`, the master dies out. -/
theorem tendsto_master_extinct (hQ : ∀ j, ∑ i, Q i j = 1) (hback : ∀ j, j ≠ m → Q m j = 0)
    (hq : Q m m = q) (hm : f m = σ) (hf : ∀ j, j ≠ m → f j = 1) (hσ : 1 < σ) (hsq : σ * q ≤ 1)
    (h : SolvesQuasispecies (mutationMatrix Q f) x) (h1 : ∑ i, x 0 i = 1)
    (h0 : 0 ≤ x 0 m) : Tendsto (fun t => x t m) atTop (𝓝 0) :=
  tendsto_logistic_zero (sub_nonpos.2 hsq) (sub_pos.2 hσ) (fun t ht =>
    (hasDerivWithinAt_pi.1 (h t ht) m).congr_deriv
      (master_equation hQ hback hq hm hf (h.sum_eq_one h1 ht))) h0

end Threshold

/-- **The longest sequence that can be kept**: with `q ^ L` the probability of a copy without
error, the master survives exactly if `L < log σ / (-log q)`. -/
theorem one_lt_mul_pow_iff {σ q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) :
    1 < σ * q ^ L ↔ (L : ℝ) < log σ / -log q := by
  have hl : 0 < -log q := neg_pos.2 (log_neg hq0 hq1)
  rw [lt_div_iff₀ hl, ← log_pos_iff (mul_pos hσ (pow_pos hq0 L)).le,
    log_mul hσ.ne' (pow_ne_zero _ hq0.ne'), log_pow, mul_neg]
  constructor <;> intro h <;> linarith

end PhysicsMath.StatisticalMechanics.Evolution
