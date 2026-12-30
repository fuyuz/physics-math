module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.CooperativeSystem
public import PhysicsMath.Mathematics.SignValue
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.TwoTime

/-!
# Glauber's dynamics at high temperature

If `∑_j tanh(β|J_ij|) ≤ q < 1` for every `i` and there is no field, the mean of every spin decays
like `e^{-(1-q)t}`, from every initial distribution and whatever the number of spins.

## Physical assumptions
Those of `Glauber.lean`, with `h = 0`.

## Main results
- `abs_mean_spin_le`

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
-/

@[expose] public section

open Finset Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {β : ℝ}

omit [Fintype V] in
private theorem flipSpin_comm (i j : V) (σ : V → ℤˣ) :
    flipSpin i (flipSpin j σ) = flipSpin j (flipSpin i σ) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext k
  unfold flipSpin
  simp only [Function.update_apply, hij, hij.symm, ite_false]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hij
  · rfl
  · rfl
  · rfl

private theorem glauberRate_flip_self (j : V) (σ : V → ℤˣ) :
    glauberRate J 0 β j (flipSpin j σ) + glauberRate J 0 β j σ = 1 := by
  have h : localField J 0 (flipSpin j σ) j = localField J 0 σ j := by
    unfold localField
    congr 1
    exact sum_congr rfl fun k hk => by
      rw [spin_flipSpin_of_ne σ (Finset.ne_of_mem_erase hk)]
  unfold glauberRate
  rw [h, spin_flipSpin_self]
  ring

private theorem abs_tanh_sub_tanh_le {a x y : ℝ} (ha : 0 ≤ a)
    (h : (x = y + 2 * a) ∨ (x = y - 2 * a)) : |tanh x - tanh y| ≤ 2 * tanh a := by
  have key : ∀ u v : ℝ, u = v + 2 * a → |tanh u - tanh v| ≤ 2 * tanh a := by
    intro u v huv
    set m := v + a with hm
    have hu : u = m + a := by rw [huv, hm]; ring
    have hv : v = m - a := by rw [hm]; ring
    have hc1 := cosh_pos (m + a)
    have hc2 := cosh_pos (m - a)
    have hca := cosh_pos a
    have hcm := cosh_pos m
    have hsa : 0 ≤ sinh a := sinh_nonneg_iff.2 ha
    have hdiff : tanh (m + a) - tanh (m - a)
        = sinh (2 * a) / (cosh (m + a) * cosh (m - a)) := by
      rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ hc1.ne' hc2.ne',
        show 2 * a = (m + a) - (m - a) by ring, sinh_sub (m + a) (m - a)]
    have hprod : cosh a ^ 2 ≤ cosh (m + a) * cosh (m - a) := by
      have e : cosh (m + a) * cosh (m - a) = cosh a ^ 2 + sinh m ^ 2 := by
        rw [cosh_add, cosh_sub]
        have h1 := cosh_sq_sub_sinh_sq a
        have h2 := cosh_sq_sub_sinh_sq m
        linear_combination (cosh a ^ 2) * h2 + (sinh m ^ 2) * h1
      rw [e]
      linarith [sq_nonneg (sinh m)]
    have h0 : 0 ≤ tanh (m + a) - tanh (m - a) := by
      rw [hdiff]
      exact div_nonneg (sinh_nonneg_iff.2 (by linarith)) (mul_pos hc1 hc2).le
    rw [hu, hv, abs_of_nonneg h0, hdiff, sinh_two_mul, tanh_eq_sinh_div_cosh]
    refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hsa) hca.le)
      (pow_pos hca 2) hprod).trans_eq ?_
    have := hca.ne'
    field_simp
  rcases h with h | h
  · exact key x y h
  · rw [abs_sub_comm]
    exact key y x (by linarith)

/-- Flipping another spin changes the rate of a spin by at most `tanh(β|J|)`. -/
private theorem abs_glauberRate_flip_sub_le (hβ : 0 ≤ β) {i j : V} (hij : i ≠ j)
    (σ : V → ℤˣ) :
    |glauberRate J 0 β i (flipSpin j σ) - glauberRate J 0 β i σ| ≤ tanh (β * |J i j|) := by
  have hfield : localField J 0 (flipSpin j σ) i = localField J 0 σ i - 2 * (J i j * spin σ j) := by
    have hj : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
    unfold localField
    rw [← add_sum_erase _ (fun k => J i k * spin (flipSpin j σ) k) hj,
      ← add_sum_erase _ (fun k => J i k * spin σ k) hj, spin_flipSpin_self,
      sum_congr rfl fun k hk => by rw [spin_flipSpin_of_ne σ (Finset.ne_of_mem_erase hk)]]
    ring
  have ha : 0 ≤ β * |J i j| := mul_nonneg hβ (abs_nonneg _)
  have h : β * localField J 0 (flipSpin j σ) i
        = β * localField J 0 σ i + 2 * (β * |J i j|)
      ∨ β * localField J 0 (flipSpin j σ) i
        = β * localField J 0 σ i - 2 * (β * |J i j|) := by
    have hs : |J i j * spin σ j| = |J i j| := by rw [abs_mul, abs_spin, mul_one]
    rw [hfield]
    rcases abs_choice (J i j * spin σ j) with h | h <;> rw [hs] at h
    · right; rw [h]; ring
    · left
      have h' : J i j * spin σ j = -|J i j| := by linarith
      rw [h']; ring
  have ht := abs_tanh_sub_tanh_le ha h
  have hsi : spin (flipSpin j σ) i = spin σ i := spin_flipSpin_of_ne σ hij
  unfold glauberRate
  rw [hsi, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
  have e : 1 - spin σ i * tanh (β * localField J 0 (flipSpin j σ) i)
        - (1 - spin σ i * tanh (β * localField J 0 σ i))
      = -(spin σ i * (tanh (β * localField J 0 (flipSpin j σ) i)
          - tanh (β * localField J 0 σ i))) := by ring
  rw [e, abs_neg, abs_mul, abs_spin, one_mul, mul_comm (tanh (β * |J i j|))]
  exact ht

private theorem backwardOp_glauberRates (f : (V → ℤˣ) → ℝ) (σ : V → ℤˣ) :
    backwardOp (glauberRates J 0 β) f σ
      = ∑ i, glauberRate J 0 β i σ * (f (flipSpin i σ) - f σ) := by
  rw [backwardOp_apply]
  unfold glauberRates moveRates
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_ite_eq Finset.univ (flipSpin i σ), ite_eq_left (Finset.mem_univ _)]

/-- **High temperature**: if `∑_{j ≠ i} tanh(β|J_ij|) ≤ q` for every `i` and there is no field,
then `|⟨σ_k⟩_t| ≤ e^{-(1-q)t}`. -/
theorem abs_mean_spin_le (hβ : 0 ≤ β) {q : ℝ}
    (hq : ∀ i, ∑ j ∈ univ.erase i, tanh (β * |J i j|) ≤ q) {p : ℝ → (V → ℤˣ) → ℝ}
    (hp : SolvesMasterEquation (fun _ => glauberRates J 0 β) p (Ici 0))
    (h0 : IsDistribution (p 0)) {t : ℝ} (ht : 0 ≤ t) (k : V) :
    |meanOf (p t) fun σ => spin σ k| ≤ exp (-(1 - q) * t) := by
  set c := glauberRate J 0 β with hc
  set u : ℝ → (V → ℤˣ) → ℝ := fun τ =>
    transitionOp (glauberRates J 0 β) τ (fun σ => spin σ k) with hu
  set w : ℝ → V → (V → ℤˣ) → ℝ := fun τ j σ => u τ (flipSpin j σ) - u τ σ with hw
  set K : V → V → ℝ := fun j i => if i = j then -1 else tanh (β * |J i j|) with hK
  have htanh : ∀ i j, 0 ≤ tanh (β * |J i j|) := fun i j => by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 (mul_nonneg hβ (abs_nonneg _))) (cosh_pos _).le
  have hoff : ∀ j i, j ≠ i → 0 ≤ K j i := fun j i h => by
    simp only [hK, ite_eq_right h.symm]
    exact htanh i j
  -- the equation of the evolved spin
  have hud : ∀ τ σ, HasDerivAt (fun τ => u τ σ) (∑ i, c i σ * w τ i σ) τ := by
    intro τ σ
    have h := hasDerivAt_pi.1 (hasDerivAt_transitionOp (glauberRates J 0 β)
      (fun σ => spin σ k) τ) σ
    exact h.congr_deriv (backwardOp_glauberRates _ σ)
  -- the equations of the differences
  have hwd : ∀ τ j σ, HasDerivAt (fun τ => w τ j σ)
      (∑ i, c i (flipSpin j σ) * w τ i (flipSpin j σ) - ∑ i, c i σ * w τ i σ) τ := fun τ j σ =>
    (hud τ (flipSpin j σ)).sub (hud τ σ)
  have hwsplit : ∀ τ j σ, (∑ i, c i (flipSpin j σ) * w τ i (flipSpin j σ)
        - ∑ i, c i σ * w τ i σ)
      = -w τ j σ + ∑ i ∈ univ.erase j,
        (c i (flipSpin j σ) * (w τ j (flipSpin i σ) - w τ j σ)
          + (c i (flipSpin j σ) - c i σ) * w τ i σ) := by
    intro τ j σ
    have hj := Finset.mem_univ j
    rw [← add_sum_erase _ (fun i => c i (flipSpin j σ) * w τ i (flipSpin j σ)) hj,
      ← add_sum_erase _ (fun i => c i σ * w τ i σ) hj]
    have hjj : w τ j (flipSpin j σ) = -w τ j σ := by
      have e : flipSpin j (flipSpin j σ) = σ := flipSpin_involutive j σ
      simp only [hw, e, neg_sub]
    have hself : c j (flipSpin j σ) * w τ j (flipSpin j σ) - c j σ * w τ j σ = -w τ j σ := by
      rw [hjj]
      have := glauberRate_flip_self (J := J) (β := β) j σ
      linear_combination (-w τ j σ) * this
    have hother : ∀ i ∈ univ.erase j, c i (flipSpin j σ) * w τ i (flipSpin j σ)
          - c i σ * w τ i σ
        = c i (flipSpin j σ) * (w τ j (flipSpin i σ) - w τ j σ)
          + (c i (flipSpin j σ) - c i σ) * w τ i σ := by
      intro i _
      have e : w τ i (flipSpin j σ) = w τ i σ + (w τ j (flipSpin i σ) - w τ j σ) := by
        simp only [hw, flipSpin_comm i j]
        ring
      rw [e]
      ring
    rw [← sum_congr rfl hother, sum_sub_distrib, ← hself]
    ring
  -- comparison with the linear system `v' = K v`
  set v : ℝ → V → ℝ := fun τ => NormedSpace.exp (τ • LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.of K))) (Pi.single k 2) with hv
  have hvd : ∀ τ j, HasDerivAt (fun τ => v τ j) (∑ i, K j i * v τ i) τ := by
    intro τ j
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of K))) τ).clm_apply
      (hasDerivAt_const τ (Pi.single k 2 : V → ℝ))
    rw [map_zero, add_zero, mul_apply_eq_comp] at h
    exact hasDerivAt_pi.1 h j
  have hv0 : v 0 = Pi.single k 2 := by
    have h : (0 : ℝ) • LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of K)) = 0 :=
      zero_smul ℝ _
    simp only [hv, h, NormedSpace.exp_zero]
    rfl
  -- `v ∓ w` satisfies a cooperative system
  set sgn : Bool → ℝ := fun ε => if ε then 1 else -1 with hsgn
  set E : ℝ → V × (V → ℤˣ) × Bool → ℝ := fun τ a => v τ a.1 - sgn a.2.2 * w τ a.1 a.2.1 with hE
  set Δ : V → V → (V → ℤˣ) → ℝ := fun j i σ => c i (flipSpin j σ) - c i σ with hΔ
  set M : V × (V → ℤˣ) × Bool → V × (V → ℤˣ) × Bool → ℝ := fun a b =>
    -(if b = a then 1 else 0) + ∑ i ∈ univ.erase a.1,
      (c i (flipSpin a.1 a.2.1) * ((if b = (a.1, flipSpin i a.2.1, a.2.2) then 1 else 0)
          - (if b = a then 1 else 0))
        + (tanh (β * |J i a.1|) + Δ a.1 i a.2.1) / 2
          * (if b = (i, a.2.1, a.2.2) then 1 else 0)
        + (tanh (β * |J i a.1|) - Δ a.1 i a.2.1) / 2
          * (if b = (i, a.2.1, !a.2.2) then 1 else 0)) with hM
  have hsgnnot : ∀ ε, sgn (!ε) = -sgn ε := fun ε => by cases ε <;> simp [hsgn]
  have hsgnabs : ∀ ε, |sgn ε| = 1 := fun ε => by cases ε <;> simp [hsgn]
  have hΔle : ∀ j i σ, i ≠ j → |Δ j i σ| ≤ tanh (β * |J i j|) := fun j i σ h =>
    abs_glauberRate_flip_sub_le hβ h σ
  have hE0 : ∀ a, 0 ≤ E 0 a := by
    rintro ⟨j, σ, ε⟩
    have hu0 : u 0 = fun σ => spin σ k := transitionOp_zero _ _
    simp only [hE, hw, hu0, hv0]
    rcases eq_or_ne j k with rfl | hj
    · rw [Pi.single_eq_same, spin_flipSpin_self]
      have h : |sgn ε * (-spin σ j - spin σ j)| = 2 := by
        rw [abs_mul, hsgnabs, one_mul, show -spin σ j - spin σ j = -(2 * spin σ j) by ring,
          abs_neg, abs_mul, abs_two, abs_spin, mul_one]
      linarith [le_abs_self (sgn ε * (-spin σ j - spin σ j))]
    · rw [Pi.single_eq_of_ne hj, spin_flipSpin_of_ne σ hj.symm, sub_self, mul_zero, sub_zero]
  have hEd : ∀ τ a, HasDerivAt (fun τ => E τ a) (∑ b, M a b * E τ b) τ := by
    rintro τ ⟨j, σ, ε⟩
    refine ((hvd τ j).sub ((hwd τ j σ).const_mul (sgn ε))).congr_deriv ?_
    have hsum : ∑ b, M (j, σ, ε) b * E τ b
        = -E τ (j, σ, ε) + ∑ i ∈ univ.erase j,
          (c i (flipSpin j σ) * (E τ (j, flipSpin i σ, ε) - E τ (j, σ, ε))
            + (tanh (β * |J i j|) + Δ j i σ) / 2 * E τ (i, σ, ε)
            + (tanh (β * |J i j|) - Δ j i σ) / 2 * E τ (i, σ, !ε)) := by
      have hδ : ∀ x, ∑ b, (if b = x then (1 : ℝ) else 0) * E τ b = E τ x := fun x => by
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [hM]
      rw [sum_congr rfl fun b _ => (add_mul _ _ (E τ b)).trans
        (congrArg _ (sum_mul _ _ (E τ b))), sum_add_distrib, sum_comm]
      simp only [neg_mul, sum_neg_distrib, hδ]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, hδ]
    rw [hsum]
    have hwj := hwsplit τ j σ
    rw [hwj]
    have hKv : ∑ i, K j i * v τ i
        = -v τ j + ∑ i ∈ univ.erase j, tanh (β * |J i j|) * v τ i := by
      rw [← add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [hK, ite_true, neg_one_mul]
      exact congrArg _ (sum_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)])
    rw [hKv]
    have hterm : ∑ i ∈ univ.erase j,
          (c i (flipSpin j σ) * (E τ (j, flipSpin i σ, ε) - E τ (j, σ, ε))
            + (tanh (β * |J i j|) + Δ j i σ) / 2 * E τ (i, σ, ε)
            + (tanh (β * |J i j|) - Δ j i σ) / 2 * E τ (i, σ, !ε))
        = (∑ i ∈ univ.erase j, tanh (β * |J i j|) * v τ i)
          - sgn ε * ∑ i ∈ univ.erase j,
            (c i (flipSpin j σ) * (w τ j (flipSpin i σ) - w τ j σ)
              + (c i (flipSpin j σ) - c i σ) * w τ i σ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [hE, hsgnnot, hΔ]
      ring
    rw [hterm]
    simp only [hE]
    ring
  have hMoff : ∀ a b, a ≠ b → 0 ≤ M a b := by
    rintro ⟨j, σ, ε⟩ b hab
    simp only [hM, ite_eq_right hab.symm, neg_zero, zero_add, sub_zero]
    refine sum_nonneg fun i hi => add_nonneg (add_nonneg (mul_nonneg
      (glauberRate_pos _ _ _ _ _).le ?_) (mul_nonneg ?_ ?_)) (mul_nonneg ?_ ?_)
    all_goals first
      | (split_ifs <;> norm_num)
      | (have h := abs_le.1 (hΔle j i σ (Finset.ne_of_mem_erase hi))
         exact div_nonneg (by linarith [h.1, h.2]) zero_le_two)
  have hEnn : ∀ s, 0 ≤ s → ∀ a, 0 ≤ E s a := fun s hs a =>
    nonneg_of_cooperative (K := fun _ => M) (q := E) (τ := s) (fun _ _ => continuousOn_const)
      (fun _ _ a b h => hMoff a b h) (fun u _ a => (hEd u a).hasDerivWithinAt) hE0 s ⟨hs, le_rfl⟩ a
  have hwv : ∀ s, 0 ≤ s → ∀ j σ, |w s j σ| ≤ v s j := by
    intro s hs j σ
    have h1 := hEnn s hs (j, σ, true)
    have h2 := hEnn s hs (j, σ, false)
    simp only [hE, hsgn, ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul,
      sub_neg_eq_add] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the sum of the bounds decays
  have hS : ∑ j, v t j ≤ 2 * exp (-(1 - q) * t) := by
    set G : ℝ → ℝ := fun s => (∑ j, v s j) * exp ((1 - q) * s) with hG
    have hGd : ∀ s, HasDerivAt G ((∑ j, ∑ i, K j i * v s i) * exp ((1 - q) * s)
        + (∑ j, v s j) * (exp ((1 - q) * s) * (1 - q))) s := fun s => by
      have h1 := HasDerivAt.fun_sum (u := univ) fun j _ => hvd s j
      have h2 := ((hasDerivAt_id s).const_mul (1 - q)).exp
      rw [mul_one] at h2
      exact h1.mul h2
    have hanti : AntitoneOn G (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hGd s).continuousAt.continuousWithinAt)
        (fun s _ => (hGd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      have hv0' : ∀ i, 0 ≤ v s i := fun i =>
        (abs_nonneg _).trans (hwv s hs0 i (fun _ => 1))
      have hle : ∑ j, ∑ i, K j i * v s i ≤ -(1 - q) * ∑ j, v s j := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hv0' i)
        rw [← add_sum_erase _ _ (Finset.mem_univ i)]
        have e : ∑ j ∈ univ.erase i, K j i = ∑ j ∈ univ.erase i, tanh (β * |J i j|) :=
          sum_congr rfl fun j hj => by
            simp only [hK, ite_eq_right (Finset.ne_of_mem_erase hj).symm]
        rw [e]
        simp only [hK, ite_true]
        linarith [hq i]
      rw [(hGd s).deriv]
      have h := mul_le_mul_of_nonneg_right hle (exp_pos ((1 - q) * s)).le
      linarith
    have h := hanti self_mem_Ici ht ht
    have hG0 : G 0 = 2 := by
      simp only [hG, hv0, mul_zero, exp_zero, mul_one]
      rw [sum_pi_single']
      simp
    rw [hG0] at h
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact h
  -- the evolved spin is odd
  have hodd : ∀ σ, u t (-σ) = -u t σ := by
    have hcneg : ∀ i σ, c i (-σ) = c i σ := by
      intro i σ
      have hf : localField J 0 (-σ) i = -localField J 0 σ i := by
        unfold localField
        simp only [Pi.zero_apply, add_zero, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        have e : spin (-σ) j = -spin σ j := by
          simp [spin, signValue_neg]
        rw [e, mul_neg]
      have e : spin (-σ) i = -spin σ i := by simp [spin, signValue_neg]
      simp only [hc, glauberRate, hf, e, mul_neg, tanh_neg, neg_mul, neg_neg]
    have hflipneg : ∀ i (σ : V → ℤˣ), flipSpin i (-σ) = -flipSpin i σ := by
      intro i σ
      funext j
      unfold flipSpin
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    have h := transitionOp_unique (r := glauberRates J 0 β) (u := fun τ σ => -u τ (-σ))
      (f := fun σ => spin σ k) (by
        funext σ
        have hu0 : u 0 = fun σ => spin σ k := transitionOp_zero _ _
        simp [hu0, spin, signValue_neg]) (fun τ => ?_) t
    · intro σ
      have h' := congrFun h σ
      change -u t (-σ) = u t σ at h'
      linarith
    refine hasDerivAt_pi.2 fun σ => ?_
    refine (hud τ (-σ)).neg.congr_deriv ?_
    rw [backwardOp_glauberRates, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hcneg, hw, hflipneg]
    ring
  have hubound : ∀ σ, |u t σ| ≤ exp (-(1 - q) * t) := by
    intro σ
    have hflips : ∀ s : Finset V,
        |u t (fun i => if i ∈ s then -σ i else σ i) - u t σ| ≤ ∑ j ∈ s, v t j := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        set σ' : V → ℤˣ := fun i => if i ∈ s then -σ i else σ i with hσ'
        have e : (fun i => if i ∈ insert j s then -σ i else σ i) = flipSpin j σ' := by
          funext i
          unfold flipSpin
          rcases eq_or_ne i j with rfl | h
          · simp [hσ', hj]
          · simp [hσ', h]
        rw [e, sum_insert hj]
        calc |u t (flipSpin j σ') - u t σ|
            ≤ |u t (flipSpin j σ') - u t σ'| + |u t σ' - u t σ| := abs_sub_le _ _ _
          _ ≤ v t j + ∑ j ∈ s, v t j := add_le_add (hwv t ht j σ') ih
    have h := (hflips Finset.univ).trans hS
    have e : (fun i => if i ∈ Finset.univ then -σ i else σ i) = -σ := by
      funext i
      simp
    rw [e, hodd] at h
    have e2 : |-u t σ - u t σ| = 2 * |u t σ| := by
      rw [show -u t σ - u t σ = -(2 * u t σ) by ring, abs_neg, abs_mul, abs_two]
    linarith
  have hmean : (meanOf (p t) fun σ => spin σ k) = ∑ σ, p 0 σ * u t σ := by
    have h := sum_mul_eq_transitionOp hp le_rfl ht fun σ => spin σ k
    rwa [sub_zero] at h
  rw [hmean]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun σ => p 0 σ * exp (-(1 - q) * t)) fun σ _ => ?_).trans_eq
    (by rw [← sum_mul, h0.sum_eq_one, one_mul])
  rw [abs_mul, abs_of_nonneg (h0.nonneg σ)]
  exact mul_le_mul_of_nonneg_left (hubound σ) (h0.nonneg σ)

end PhysicsMath.StatisticalMechanics.OrderingDynamics
