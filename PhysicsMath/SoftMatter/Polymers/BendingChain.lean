module

public import PhysicsMath.Mathematics.GeometricPairSum
public import PhysicsMath.SoftMatter.Polymers.FreelyJointed

/-!
# The chain with bending energy and the worm-like chain

A polymer of `n + 1` links of length `ℓ` whose neighbouring directions prefer to be parallel, with
the energy `-κ ∑ t i · t (i+1)`. The correlation of the directions decays geometrically,
`⟨t i · t j⟩ = λ^{|i-j|}` with `λ = coth (κ/T) - T/κ`. Hence a long chain is a random walk with
longer steps. In the continuum limit this is the worm-like chain of Kratky and Porod.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`); the reference measure is
  that of the freely jointed chain.
- The bending energy `-κ ∑ t i · t (i+1)` is an **input** that describes the model. There is no
  interaction between links that are far apart along the chain.

## Main definitions
- `bendingEnergy`, `bendingMean`
- `wormLikeSquare`: `2 ℓₚ Λ - 2 ℓₚ² (1 - e^{-Λ/ℓₚ})`

## Main results
- `bendingMean_dotProduct`: `⟨t i · t j⟩ = λ^{|i-j|}`
- `meanSquare_bending`: `⟨R²⟩/ℓ² = N (1+λ)/(1-λ) - 2λ (1-λ^N)/(1-λ)²` for `N` links
- `tendsto_meanSquare_bending_div`: `⟨R²⟩/N → ℓ² (1+λ)/(1-λ)` for long chains
- `tendsto_meanSquare_wormLike`: the continuum limit at fixed length `Λ` and persistence length
  `ℓₚ`; `exists_bendingStiffness` shows that the stiffnesses of this limit exist
- `tendsto_wormLikeSquare_rod`, `tendsto_wormLikeSquare_coil`: a rod for `Λ ≪ ℓₚ` and a random
  walk with steps of length `2ℓₚ` for `Λ ≫ ℓₚ`

## Not covered
Self-avoidance, the worm-like chain as a measure on curves (only the limit of `⟨R²⟩` is taken),
its extension under a force, and dynamics.

## References
- O. Kratky, G. Porod, *Röntgenuntersuchung gelöster Fadenmoleküle*, Recl. Trav. Chim. Pays-Bas
  **68**, 1106 (1949)
-/

@[expose] public section

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

variable {n : ℕ} {ℓ T κ : ℝ}

/-- The bending energy `-κ ∑ t i · t (i+1)` of a chain of `n + 1` links. -/
def bendingEnergy (κ : ℝ) (t : Fin (n + 1) → Space3) : ℝ :=
  -(κ * ∑ i : Fin n, t i.castSucc ⬝ᵥ t i.succ)

/-- The mean value of `A` in the canonical state of the chain with bending energy at the
temperature `T`. -/
noncomputable def bendingMean (n : ℕ) (T κ : ℝ) (A : (Fin (n + 1) → Space3) → ℝ) : ℝ :=
  expectation (chainMeasure (n + 1))
    (gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) T⁻¹) A

/-- The Boltzmann weight as a product over the bonds, with `x = κ/T`. -/
private noncomputable def bondWeight (x : ℝ) (t : Fin (n + 1) → Space3) : ℝ :=
  ∏ i : Fin n, exp (x * (t i.castSucc ⬝ᵥ t i.succ))

private theorem continuous_bondWeight (x : ℝ) : Continuous (bondWeight (n := n) x) := by
  unfold bondWeight dotProduct
  fun_prop

theorem continuous_bendingEnergy (κ : ℝ) :
    Continuous (bendingEnergy κ : (Fin (n + 1) → Space3) → ℝ) := by
  unfold bendingEnergy dotProduct
  fun_prop

/-- The canonical state exists for every temperature. -/
theorem isGibbsIntegrable_bendingEnergy (κ β : ℝ) :
    IsGibbsIntegrable (chainMeasure (n + 1)) (bendingEnergy κ) β := by
  have h := continuous_bendingEnergy (n := n) κ
  exact ⟨integrable_pi_sphereMeasure (by fun_prop), integrable_pi_sphereMeasure (by fun_prop)⟩

/-- **The canonical density maximizes the entropy** at its mean energy. -/
theorem isEquilibrium_bending (κ β : ℝ) :
    IsEquilibrium (chainMeasure (n + 1)) (bendingEnergy κ)
      (expectation (chainMeasure (n + 1))
        (gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) β) (bendingEnergy κ))
      (gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) β) :=
  have := neZero_chainMeasure (n + 1)
  isEquilibrium_gibbsDensity (isGibbsIntegrable_bendingEnergy κ β)

private theorem exp_bendingEnergy (T κ : ℝ) (t : Fin (n + 1) → Space3) :
    exp (-T⁻¹ * bendingEnergy κ t) = bondWeight (κ / T) t := by
  rw [bondWeight, ← exp_sum, ← Finset.mul_sum, bendingEnergy]
  congr 1
  ring

/-- Splitting off the last link. -/
private theorem integral_chain_succ {F : (Fin (n + 2) → Space3) → ℝ} (hF : Continuous F) :
    ∫ t, F t ∂chainMeasure (n + 2)
      = ∫ t, ∫ s, F (Fin.snoc t s) ∂sphereMeasure 3 ∂chainMeasure (n + 1) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => sphereMeasure 3)
    (Fin.last (n + 1))
  have h' := h.symm
  have hi : Integrable F (chainMeasure (n + 2)) := integrable_pi_sphereMeasure hF
  have hi' := (h'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  have h'' : ∫ t, F t ∂chainMeasure (n + 2)
      = ∫ t, ∫ s, F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Space3)
        (Fin.last (n + 1))).symm (s, t)) ∂sphereMeasure 3 ∂chainMeasure (n + 1) := by
    rw [chainMeasure, ← h'.integral_comp' F]
    exact integral_prod_symm _ hi'
  rw [h'']
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun s => ?_))
  simp [Fin.insertNthEquiv, Fin.insertNth_last']

private theorem bondWeight_snoc (x : ℝ) (t : Fin (n + 1) → Space3) (s : Space3) :
    bondWeight x (Fin.snoc t s : Fin (n + 2) → Space3)
      = bondWeight x t * exp (x * (s ⬝ᵥ t (Fin.last n))) := by
  rw [bondWeight, Fin.prod_univ_castSucc, bondWeight]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, dotProduct_comm]

private theorem ae_unit (N : ℕ) : ∀ᵐ t ∂chainMeasure N, ∀ i, t i ⬝ᵥ t i = 1 :=
  eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => sphereMeasure 3) (i := i)).eventually
      (ae_dotProduct_self_eq_one (d := 3))

/-- The integral of the weight times a function of all links but the last one. -/
private theorem integral_bondWeight_castSucc (x : ℝ) {A : (Fin (n + 1) → Space3) → ℝ}
    (hA : Continuous A) :
    ∫ t : Fin (n + 2) → Space3, bondWeight x t * A (Fin.init t) ∂chainMeasure (n + 2)
      = (2 * π * expMoment 0 x) * ∫ t, bondWeight x t * A t ∂chainMeasure (n + 1) := by
  have h1 := continuous_bondWeight (n := n + 1) x
  have h2 : Continuous fun t : Fin (n + 2) → Space3 => A (Fin.init t) :=
    hA.comp (continuous_pi fun i => continuous_apply _)
  have h3 : Continuous fun t : Fin (n + 2) → Space3 => bondWeight x t * A (Fin.init t) :=
    h1.mul h2
  rw [integral_chain_succ h3, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_unit (n + 1)] with t ht
  simp only [bondWeight_snoc, Fin.init_snoc]
  rw [integral_mul_const, integral_const_mul, integral_sphere_exp (ht _)]
  ring

private theorem integral_bondWeight (x : ℝ) (n : ℕ) :
    ∫ t, bondWeight x t ∂chainMeasure (n + 1)
      = 4 * π * (2 * π * expMoment 0 x) ^ n := by
  induction n with
  | zero =>
    simp only [bondWeight, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one]
    rw [integral_const, smul_eq_mul, mul_one, chainMeasure, Measure.real, Measure.pi_univ,
      Fin.prod_univ_one, ← Measure.real, sphereMeasure_three_real_univ]
  | succ n ih =>
    have h := integral_bondWeight_castSucc (n := n) x (A := fun _ => 1) continuous_const
    simp only [mul_one] at h
    rw [h, ih]
    ring

private theorem integral_bondWeight_dotProduct (x : ℝ) :
    ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
      ∫ t, bondWeight x t * (t i ⬝ᵥ t j) ∂chainMeasure (n + 1)
        = 4 * π * (2 * π * expMoment 0 x) ^ n * langevin x ^ (j.val - i.val) := by
  intro n
  have hc : ∀ {m : ℕ} (i j : Fin m), Continuous fun t : Fin m → Space3 => t i ⬝ᵥ t j :=
    fun i j => by unfold dotProduct; fun_prop
  have hdiag : ∀ (m : ℕ) (i : Fin (m + 1)),
      ∫ t, bondWeight x t * (t i ⬝ᵥ t i) ∂chainMeasure (m + 1)
        = 4 * π * (2 * π * expMoment 0 x) ^ m := by
    intro m i
    rw [← integral_bondWeight]
    refine integral_congr_ae ?_
    filter_upwards [ae_unit (m + 1)] with t ht
    rw [ht i, mul_one]
  induction n with
  | zero =>
    intro i j _
    obtain rfl : i = j := Fin.ext (by lia)
    simp [hdiag]
  | succ n ih =>
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · -- the last link does not occur
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
        ⟨⟨i.val, lt_of_le_of_lt hij j.isLt⟩, rfl⟩
      have h := integral_bondWeight_castSucc (n := n) x (A := fun t => t i ⬝ᵥ t j) (hc i j)
      rw [show ∫ t, bondWeight x t * (t i.castSucc ⬝ᵥ t j.castSucc) ∂chainMeasure (n + 2)
        = ∫ t, bondWeight x t * (Fin.init t i ⬝ᵥ Fin.init t j) ∂chainMeasure (n + 2) from rfl,
        h, ih i j (Fin.castSucc_le_castSucc_iff.1 hij), Fin.val_castSucc, Fin.val_castSucc]
      ring
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      swap
      · simp [hdiag]
      have h1 : Continuous fun t : Fin (n + 2) → Space3 =>
          bondWeight x t * (t i.castSucc ⬝ᵥ t (Fin.last (n + 1))) :=
        (continuous_bondWeight x).mul (hc _ _)
      have h2 : ∫ t, bondWeight x t * (t i.castSucc ⬝ᵥ t (Fin.last (n + 1)))
            ∂chainMeasure (n + 2)
          = (2 * π * expMoment 0 x) * langevin x
            * ∫ t, bondWeight x t * (t i ⬝ᵥ t (Fin.last n)) ∂chainMeasure (n + 1) := by
        rw [integral_chain_succ h1, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_unit (n + 1)] with t ht
        simp only [bondWeight_snoc, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc,
          integral_const_mul]
        simp only [dotProduct_comm (t i)]
        rw [integral_sphere_exp_mul (ht _), integral_mul_exp_eq_langevin]
        ring
      rw [h2, ih i (Fin.last n) (Fin.le_last _), Fin.val_last, Fin.val_last, Fin.val_castSucc,
        Nat.sub_add_comm (Nat.le_of_lt_succ i.isLt), pow_succ, pow_succ]
      ring

/-- **The correlation of the directions decays geometrically**: `⟨t i · t j⟩ = λ^{|i-j|}` with
`λ = coth (κ/T) - T/κ`. -/
theorem bendingMean_dotProduct (T κ : ℝ) (i j : Fin (n + 1)) :
    bendingMean n T κ (fun t => t i ⬝ᵥ t j) = langevin (κ / T) ^ Nat.dist i j := by
  wlog hij : i ≤ j generalizing i j with H
  · have h : (fun t : Fin (n + 1) → Space3 => t i ⬝ᵥ t j) = fun t => t j ⬝ᵥ t i :=
      funext fun t => dotProduct_comm _ _
    rw [h, Nat.dist_comm]
    exact H j i (le_of_not_ge hij)
  have hZ : statePartitionFunction (chainMeasure (n + 1)) (bendingEnergy κ) T⁻¹
      = 4 * π * (2 * π * expMoment 0 (κ / T)) ^ n := by
    simp only [statePartitionFunction, exp_bendingEnergy, integral_bondWeight]
  have h : bendingMean n T κ (fun t => t i ⬝ᵥ t j)
      = (∫ t, bondWeight (κ / T) t * (t i ⬝ᵥ t j) ∂chainMeasure (n + 1))
        / (4 * π * (2 * π * expMoment 0 (κ / T)) ^ n) := by
    rw [bendingMean, expectation, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [gibbsDensity, exp_bendingEnergy, hZ]
    ring
  have := expMoment_zero_pos (κ / T)
  rw [h, integral_bondWeight_dotProduct _ _ _ _ hij, Nat.dist_eq_sub_of_le hij,
    mul_div_cancel_left₀ _ (by positivity)]

/-- **The mean square of the end-to-end vector** of a chain of `N = n + 1` links:
`⟨R²⟩ = ℓ² (N (1+λ)/(1-λ) - 2λ (1-λ^N)/(1-λ)²)`. -/
theorem meanSquare_bending (ℓ T κ : ℝ) (n : ℕ) :
    bendingMean n T κ (fun t => endToEnd ℓ t ⬝ᵥ endToEnd ℓ t)
      = ℓ ^ 2 * ((n + 1 : ℕ) * (1 + langevin (κ / T)) / (1 - langevin (κ / T))
        - 2 * langevin (κ / T) * (1 - langevin (κ / T) ^ (n + 1))
          / (1 - langevin (κ / T)) ^ 2) := by
  have hint : ∀ A : (Fin (n + 1) → Space3) → ℝ, Continuous A →
      Integrable (fun t => gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) T⁻¹ t * A t)
        (chainMeasure (n + 1)) := by
    intro A hA
    have := continuous_bendingEnergy (n := n) κ
    refine integrable_pi_sphereMeasure (Continuous.mul ?_ hA)
    unfold gibbsDensity
    fun_prop
  have hc : ∀ i j : Fin (n + 1), Continuous fun t : Fin (n + 1) → Space3 => t i ⬝ᵥ t j :=
    fun i j => by unfold dotProduct; fun_prop
  have hsq : ∀ t : Fin (n + 1) → Space3, endToEnd ℓ t ⬝ᵥ endToEnd ℓ t
      = ℓ ^ 2 * ∑ i, ∑ j, t i ⬝ᵥ t j := by
    intro t
    rw [endToEnd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sum_dotProduct,
      ← mul_assoc, ← sq]
    simp only [dotProduct_sum]
  have hsum : bendingMean n T κ (fun t => endToEnd ℓ t ⬝ᵥ endToEnd ℓ t)
      = ℓ ^ 2 * ∑ i, ∑ j, bendingMean n T κ (fun t => t i ⬝ᵥ t j) := by
    have h : ∀ t : Fin (n + 1) → Space3,
        gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) T⁻¹ t
          * (endToEnd ℓ t ⬝ᵥ endToEnd ℓ t)
        = ℓ ^ 2 * ∑ i, ∑ j, gibbsDensity (chainMeasure (n + 1)) (bendingEnergy κ) T⁻¹ t
          * (t i ⬝ᵥ t j) := fun t => by
      simp only [hsq, ← Finset.mul_sum]
      ring
    simp only [bendingMean, expectation, h, integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint _ (hc i j)
    · exact fun i _ => integrable_finsetSum _ fun j _ => hint _ (hc i j)
  rw [hsum]
  simp only [bendingMean_dotProduct]
  rw [sum_sum_pow_dist (langevin_lt_one _).ne]

/-- **A long chain is a random walk with longer steps**: `⟨R²⟩/N → ℓ² (1+λ)/(1-λ)`. -/
theorem tendsto_meanSquare_bending_div (ℓ T κ : ℝ) :
    Tendsto (fun n : ℕ => bendingMean n T κ (fun t => endToEnd ℓ t ⬝ᵥ endToEnd ℓ t) / (n + 1 : ℕ))
      atTop (𝓝 (ℓ ^ 2 * ((1 + langevin (κ / T)) / (1 - langevin (κ / T))))) := by
  set q := langevin (κ / T) with hq
  have hq1 : q < 1 := langevin_lt_one _
  have hqm : -1 < q := by
    -- `L` is odd
    have hodd : ∀ x, langevin (-x) = -langevin x := fun x => by
      simp only [langevin, cosh_neg, sinh_neg, inv_neg, div_neg]
      ring
    have := langevin_lt_one (-(κ / T))
    rw [hodd, ← hq] at this
    linarith
  have h0 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hpow : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.2 ⟨hqm, hq1⟩)).comp
      (tendsto_add_atTop_nat 1)
  have h := ((h0.mul ((hpow.const_sub 1).const_mul (2 * q / (1 - q) ^ 2))).const_sub
    ((1 + q) / (1 - q))).const_mul (ℓ ^ 2)
  rw [zero_mul, sub_zero] at h
  refine h.congr fun n => ?_
  rw [meanSquare_bending, ← hq]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have : (1 - q) ≠ 0 := (sub_pos.2 hq1).ne'
  field_simp

/-! ### The worm-like chain -/

/-- The mean square end-to-end distance `2 ℓₚ Λ - 2 ℓₚ² (1 - e^{-Λ/ℓₚ})` of the worm-like chain of
length `Λ` and persistence length `ℓₚ`. -/
noncomputable def wormLikeSquare (lp Λ : ℝ) : ℝ :=
  2 * lp * Λ - 2 * lp ^ 2 * (1 - exp (-(Λ / lp)))

/-- For every number of links there is a bending stiffness with the correlation `e^{-ℓ/ℓₚ}`
between neighbours. -/
theorem exists_bendingStiffness {T ℓ lp : ℝ} (hT : T ≠ 0) (hℓ : 0 < ℓ) (hlp : 0 < lp) :
    ∃ κ, langevin (κ / T) = exp (-(ℓ / lp)) := by
  obtain ⟨x, -, hx⟩ := exists_langevin_eq (exp_pos (-(ℓ / lp))).le
    (exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hℓ hlp)))
  exact ⟨x * T, by rw [mul_div_cancel_right₀ x hT]; exact hx⟩

/-- **The worm-like chain is the continuum limit**: chains of `n + 1` links of length
`ℓ = Λ/(n+1)`, with the correlation `λ = e^{-ℓ/ℓₚ}` of neighbours, have mean square end-to-end
distances that tend to that of Kratky and Porod. -/
theorem tendsto_meanSquare_wormLike {T lp Λ : ℝ} (hlp : 0 < lp) (hΛ : 0 < Λ) {κ : ℕ → ℝ}
    (hκ : ∀ n : ℕ, langevin (κ n / T) = exp (-(Λ / (n + 1 : ℕ) / lp))) :
    Tendsto (fun n : ℕ => bendingMean n T (κ n)
        (fun t => endToEnd (Λ / (n + 1 : ℕ)) t ⬝ᵥ endToEnd (Λ / (n + 1 : ℕ)) t))
      atTop (𝓝 (wormLikeSquare lp Λ)) := by
  set a := Λ / lp with ha
  have ha0 : 0 < a := div_pos hΛ hlp
  set q : ℕ → ℝ := fun n => exp (-(a / (n + 1 : ℕ))) with hq
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun n => inv_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)⟩
  have hq1 : Tendsto q atTop (𝓝 1) := by
    have h := ((tendsto_nhds_of_tendsto_nhdsWithin hinv).const_mul a).neg.rexp
    rw [mul_zero, neg_zero, exp_zero] at h
    exact h
  -- `N (1 - q) → a`
  have hm : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 - q n)) atTop (𝓝 a) := by
    have hd : HasDerivAt (fun x => 1 - exp (-(a * x))) a 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul a).neg.exp).const_sub 1
      exact this.congr_deriv (by simp)
    refine (hd.tendsto_slope_zero.comp hinv).congr fun n => ?_
    simp only [Function.comp_apply, zero_add, mul_zero, neg_zero, exp_zero, sub_self, sub_zero,
      inv_inv, smul_eq_mul, hq, div_eq_mul_inv]
  have hlim := ((((hq1.const_add 1).div hm ha0.ne').sub
    ((hq1.const_mul (2 * (1 - exp (-a)))).div (hm.pow 2) (pow_ne_zero 2 ha0.ne'))).const_mul
      (Λ ^ 2))
  have hval : Λ ^ 2 * ((1 + 1) / a - 2 * (1 - exp (-a)) * 1 / a ^ 2) = wormLikeSquare lp Λ := by
    rw [wormLikeSquare, ← ha, show Λ = a * lp by rw [ha]; field_simp]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr fun n => ?_
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hqn : langevin (κ n / T) = q n := by
    rw [hκ, hq, ha]
    dsimp only
    congr 2
    ring
  have hpow : q n ^ (n + 1) = exp (-a) := by
    rw [hq]
    dsimp only
    rw [← exp_natCast_mul]
    congr 1
    field_simp
  have h1 : (1 - q n) ≠ 0 := by
    rw [sub_ne_zero, ← hqn]
    exact (langevin_lt_one _).ne'
  rw [meanSquare_bending, hqn, hpow]
  simp only [Pi.div_apply]
  field_simp

/-- **A rod**: for a length much below the persistence length, `⟨R²⟩/Λ² → 1`. -/
theorem tendsto_wormLikeSquare_rod {lp : ℝ} (hlp : 0 < lp) :
    Tendsto (fun Λ => wormLikeSquare lp Λ / Λ ^ 2) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun Λ : ℝ => 2 * Λ / lp) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun Λ : ℝ => 2 * Λ / lp) (𝓝 0) (𝓝 (2 * 0 / lp)) :=
      (tendsto_id.const_mul 2).div_const lp
    rw [mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT hlp] with Λ hΛ
  set a := Λ / lp with ha
  have ha0 : 0 < a := div_pos hΛ.1 hlp
  have ha1 : |-a| ≤ 1 := by
    rw [abs_neg, abs_of_pos ha0]
    exact (div_le_one hlp).2 hΛ.2.le
  have hb := exp_bound ha1 (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, (-a) ^ m / (m.factorial : ℝ) = 1 - a + a ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hs, abs_neg, abs_of_pos ha0] at hb
  have hr : |exp (-a) - (1 - a + a ^ 2 / 2)| ≤ a ^ 3 :=
    hb.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have h1 : wormLikeSquare lp Λ / Λ ^ 2 - 1
      = 2 * (exp (-a) - (1 - a + a ^ 2 / 2)) / a ^ 2 := by
    rw [wormLikeSquare, ← ha, show Λ = a * lp by rw [ha]; field_simp]
    have := hlp.ne'
    have := ha0.ne'
    field_simp
    ring
  rw [h1, Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos (pow_pos ha0 2),
    div_le_iff₀ (pow_pos ha0 2)]
  have h2 : 2 * Λ / lp * a ^ 2 = 2 * a ^ 3 := by rw [ha]; ring
  rw [h2]
  linarith

/-- **A coil**: for a length much above the persistence length, `⟨R²⟩/Λ → 2ℓₚ`, as for a random
walk with steps of length `2ℓₚ`. -/
theorem tendsto_wormLikeSquare_coil {lp : ℝ} (hlp : 0 < lp) :
    Tendsto (fun Λ => wormLikeSquare lp Λ / Λ) atTop (𝓝 (2 * lp)) := by
  have he : Tendsto (fun Λ : ℝ => exp (-(Λ / lp))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hlp)
  have h := (tendsto_inv_atTop_zero.mul ((he.const_sub 1).const_mul (2 * lp ^ 2))).const_sub
    (2 * lp)
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with Λ hΛ
  rw [wormLikeSquare]
  field_simp

end PhysicsMath.SoftMatter.Polymers
