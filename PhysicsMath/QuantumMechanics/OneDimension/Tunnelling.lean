module

public import PhysicsMath.Mathematics.SecondOrderGrowth
public import PhysicsMath.QuantumMechanics.OneDimension.Scattering

/-!
# Tunnelling through a barrier of any shape

Let `V ≥ E > 0` on `[a, b]` and `V = 0` outside, with `V` continuous on `[a, b]`. A classical
particle of energy `E` never passes. The transmission probability `T` of the quantum particle
satisfies

`ħ log T(ħ) → -2 ∫_a^b √(2m(V(x) - E)) dx` as `ħ → 0⁺`.

This is the exponential factor of the formula of Wentzel, Kramers and Brillouin (Gamow; Gurney
and Condon). No assumption on the turning points is needed: `V = E` may hold anywhere.

The proof divides `[a, b]` into `N` parts. The solution that is `e^{ik(x-b)}` right of the
barrier grows to the left, its real part at least like a product of hyperbolic cosines, and the
whole solution at most like a product of exponentials.

## Physical assumptions
Those of `Scattering.lean`.

## Main results
- `Scatterer.le_inv_transmission`, `Scatterer.inv_transmission_le`: bounds for **every** `ħ` in
  terms of a partition of the barrier
- `Scatterer.tendsto_mul_log_transmission`: **the semiclassical limit**
- `Scatterer.tendsto_mul_log_normSq`: the same for the amplitudes of the scattering solutions

## Not covered
The prefactor of `T` (for a barrier with steep edges see `Semiclassics/TunnellingPrefactor.lean`)
and the connection formulas at the turning points; energies for which the classically forbidden
region is only a part of `[a, b]`, or consists of several intervals (double barriers have
resonances, where the logarithm of `T` has no such limit).

## References
- G. Gamow, *Zur Quantentheorie des Atomkernes*, Z. Phys. **51**, 204 (1928)
- R. W. Gurney, E. U. Condon, *Wave mechanics and radioactive disintegration*, Nature **122**, 439
  (1928)
-/

@[expose] public section

open Set MeasureTheory Filter Topology Finset

namespace PhysicsMath.QuantumMechanics.OneDimension.Scatterer

open Mathematics Complex

variable (S : Scatterer) (ħ E : ℝ)

/-- The absolute value of the momentum in the forbidden region, `√(2m(V - E))`. -/
noncomputable def momentum (x : ℝ) : ℝ := √(2 * S.mass * (S.inner x - E))

theorem continuous_momentum : Continuous (S.momentum E) :=
  (continuous_const.mul (S.continuous_inner.sub continuous_const)).sqrt

/-- The points `b - jΔ` of the partition of `[a, b]` into `N` parts, counted from the right. -/
noncomputable def node (N j : ℕ) : ℝ := S.right - j * ((S.right - S.left) / N)

theorem node_zero (N : ℕ) : S.node N 0 = S.right := by simp [node]

theorem node_self {N : ℕ} (hN : N ≠ 0) : S.node N N = S.left := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [node]
  field_simp
  ring

private theorem node_sub (N j : ℕ) : S.node N j - S.node N (j + 1) = (S.right - S.left) / N := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

private theorem step_nonneg (N : ℕ) : 0 ≤ (S.right - S.left) / N :=
  div_nonneg (sub_nonneg.2 S.left_le_right) (Nat.cast_nonneg N)

private theorem node_le (N j : ℕ) : S.node N (j + 1) ≤ S.node N j := by
  linarith [S.node_sub N j, S.step_nonneg N]

/-- The parts of the partition lie in `[a, b]`. -/
theorem Icc_node_subset {N j : ℕ} (hj : j < N) :
    Icc (S.node N (j + 1)) (S.node N j) ⊆ Icc S.left S.right := by
  have hN : N ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j) hj)
  have hΔ := S.step_nonneg N
  refine Icc_subset_Icc ?_ ?_
  · rw [← S.node_self hN, node, node]
    have : ((j + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hj
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right this hΔ) _
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) hΔ)

/-- The solution that is `e^{ik(x-b)}` to the right of the barrier agrees on the barrier with a
solution `η` of the equation with the continuous potential `V` of the barrier. -/
theorem exists_stationaryState_inner :
    ∃ η ξ : ℝ → ℂ, IsStationaryState S.mass ħ S.inner E η ξ ∧
      η S.right = 1 ∧ ξ S.right = I * S.wavenumber ħ E ∧
      η S.left = S.rightSolution ħ E S.left ∧ ξ S.left = S.rightDeriv ħ E S.left := by
  have hc := continuous_waveCoefficient S.continuous_inner S.mass ħ E
  obtain ⟨η, ξ, h, h0, h1⟩ := hasSecondOrderSolutions_of_continuous (E := ℂ) hc S.right 1
    (I * S.wavenumber ħ E)
  have e := IsSecondOrderSolution.eqOn_Icc (S.isState_rightSolution ħ E) h
    (S.isRegularCoefficient_coefficient ħ E) (a := S.left) (b := S.right)
    (fun x hx => by
      rw [waveCoefficient, waveCoefficient, potential,
        indicator_of_mem (Ioo_subset_Icc_self hx)])
    ((S.rightSolution_right ħ E).trans h0.symm) ((S.rightDeriv_right ħ E).trans h1.symm)
  exact ⟨η, ξ, h, h0, h1, (e.1 ⟨le_rfl, S.left_le_right⟩).symm,
    (e.2 ⟨le_rfl, S.left_le_right⟩).symm⟩

variable {ħ E}

private theorem coefficient_eq (hV : ∀ x ∈ Icc S.left S.right, E ≤ S.inner x) {x : ℝ}
    (hx : x ∈ Icc S.left S.right) :
    waveCoefficient S.mass ħ S.inner E x = (S.momentum E x / ħ) ^ 2 := by
  have h : 0 ≤ 2 * S.mass * (S.inner x - E) :=
    mul_nonneg (mul_nonneg zero_le_two S.mass_pos.le) (sub_nonneg.2 (hV x hx))
  rw [waveCoefficient, momentum, div_pow, Real.sq_sqrt h]
  ring

private theorem inv_transmission_eq (hħ : 0 < ħ) (hE : 0 < E) :
    (S.transmission ħ E)⁻¹ = (2 + ‖S.rightSolution ħ E S.left‖ ^ 2
      + ħ ^ 2 * ‖S.rightDeriv ħ E S.left‖ ^ 2 / (2 * S.mass * E)) / 4 := by
  have := S.mass_pos
  rw [transmission, inv_div, normSq_eq_norm_sq, normSq_eq_norm_sq, S.wavenumber_sq hE.le]
  field_simp

variable (hħ : 0 < ħ) (hE : 0 < E) (hV : ∀ x ∈ Icc S.left S.right, E ≤ S.inner x)
include hħ hE hV

/-- **A lower bound for `1/T`**, hence an upper bound for `T`, for every `ħ`: if `p j` is a lower
bound of the momentum on the `j`-th part of the barrier, counted from the right. -/
theorem le_inv_transmission {N : ℕ} (hN : N ≠ 0) (p : ℕ → ℝ) (hp0 : ∀ j < N, 0 ≤ p j)
    (hp : ∀ j < N, ∀ x ∈ Icc (S.node N (j + 1)) (S.node N j), p j ≤ S.momentum E x) :
    (∏ j ∈ range N, Real.cosh (p j / ħ * ((S.right - S.left) / N))) ^ 2 / 4
      ≤ (S.transmission ħ E)⁻¹ := by
  obtain ⟨η, ξ, h, h0, h1, ha, -⟩ := S.exists_stationaryState_inner ħ E
  have d1 := h.hasDerivAt
  have d2 := h.hasDerivAt_deriv (continuous_waveCoefficient S.continuous_inner S.mass ħ E)
  set Δ := (S.right - S.left) / N with hΔ
  have r1 : ∀ x, HasDerivAt (fun x => (η x).re) (ξ x).re x := fun x =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (d1 x)
  have r2 : ∀ x, HasDerivAt (fun x => (ξ x).re)
      (waveCoefficient S.mass ħ S.inner E x * (η x).re) x := fun x => by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (d2 x)
    simpa [Function.comp_def] using this
  -- induction along the partition, from the right to the left
  have key : ∀ n ≤ N, (∏ j ∈ range n, Real.cosh (p j / ħ * Δ)) ≤ (η (S.node N n)).re ∧
      (ξ (S.node N n)).re ≤ 0 := by
    intro n
    induction n with
    | zero => simp [S.node_zero, h0, h1]
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      obtain ⟨ih1, ih2⟩ := ih hn'.le
      have hpos : 0 < ∏ j ∈ range n, Real.cosh (p j / ħ * Δ) :=
        prod_pos fun _ _ => Real.cosh_pos _
      -- in the mirrored variable `s = -x` the solution grows
      have m := mul_cosh_le_of_sq_le (q := fun s => waveCoefficient S.mass ħ S.inner E (-s))
        (y := fun s => (η (-s)).re) (z := fun s => -(ξ (-s)).re) (c := -S.node N n)
        (d := -S.node N (n + 1)) (κ := p n / ħ) (neg_le_neg (S.node_le N n))
        (fun s _ => by
          simpa [Function.comp_def] using (r1 (-s)).comp s (hasDerivAt_neg s))
        (fun s _ => by
          simpa [Function.comp_def] using ((r2 (-s)).comp s (hasDerivAt_neg s)).fun_neg)
        (fun s hs => by
          have hx : -s ∈ Icc (S.node N (n + 1)) (S.node N n) :=
            ⟨le_neg.1 hs.2, neg_le.1 hs.1⟩
          rw [S.coefficient_eq hV (S.Icc_node_subset hn' hx)]
          exact pow_le_pow_left₀ (div_nonneg (hp0 n hn') hħ.le)
            (div_le_div_of_nonneg_right (hp n hn' _ hx) hħ.le) 2)
        (by rw [neg_neg]; exact hpos.trans_le ih1)
        (by rw [neg_neg]; exact neg_nonneg.2 ih2)
      simp only [neg_neg] at m
      rw [neg_sub_neg, S.node_sub, ← hΔ] at m
      refine ⟨?_, neg_nonneg.1 m.2⟩
      rw [prod_range_succ]
      exact (mul_le_mul_of_nonneg_right ih1 (Real.cosh_pos _).le).trans m.1
  have h := (key N le_rfl).1
  rw [S.node_self hN, ha] at h
  have hP : 0 ≤ ∏ j ∈ range N, Real.cosh (p j / ħ * Δ) :=
    prod_nonneg fun _ _ => (Real.cosh_pos _).le
  have h2 := pow_le_pow_left₀ hP (h.trans (re_le_norm _)) 2
  rw [S.inv_transmission_eq hħ hE]
  refine div_le_div_of_nonneg_right (h2.trans ?_) (by norm_num)
  have := S.mass_pos
  have : 0 ≤ ħ ^ 2 * ‖S.rightDeriv ħ E S.left‖ ^ 2 / (2 * S.mass * E) := by positivity
  linarith

/-- **An upper bound for `1/T`**, hence a lower bound for `T`, for every `ħ`: if `P j` is an
upper bound of the momentum on the `j`-th part of the barrier and all `P j` lie in `[ε, B]`. -/
theorem inv_transmission_le {N : ℕ} (hN : N ≠ 0) (P : ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hεP : ∀ j < N, ε ≤ P j) (hPB : ∀ j < N, P j ≤ B)
    (hP : ∀ j < N, ∀ x ∈ Icc (S.node N (j + 1)) (S.node N j), S.momentum E x ≤ P j) :
    (S.transmission ħ E)⁻¹
      ≤ (2 + max 1 (1 / (2 * S.mass * E)) * (max 1 (B ^ 2) * max 1 (1 / ε ^ 2)) ^ N
          * (1 + 2 * S.mass * E)) / 4
        * Real.exp (2 * ((S.right - S.left) / N * ∑ j ∈ range N, P j) / ħ) := by
  have hm := S.mass_pos
  obtain ⟨η, ξ, h, h0, h1, ha, hb⟩ := S.exists_stationaryState_inner ħ E
  have d1 := h.hasDerivAt
  have d2 := h.hasDerivAt_deriv (continuous_waveCoefficient S.continuous_inner S.mass ħ E)
  set Δ := (S.right - S.left) / N with hΔ
  have hΔ0 : 0 ≤ Δ := S.step_nonneg N
  set G : ℝ → ℝ := fun x => ‖η x‖ ^ 2 + ħ ^ 2 * ‖ξ x‖ ^ 2 with hG
  set C := max 1 (B ^ 2) * max 1 (1 / ε ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x => by positivity
  have step : ∀ n < N, G (S.node N (n + 1)) ≤ C * Real.exp (2 * (P n / ħ) * Δ)
      * G (S.node N n) := by
    intro n hn
    have hPn : 0 < P n := hε.trans_le (hεP n hn)
    have m := energy_le_of_abs_le_sq (q := fun s => waveCoefficient S.mass ħ S.inner E (-s))
      (y := fun s => η (-s)) (z := fun s => -ξ (-s)) (c := -S.node N n)
      (d := -S.node N (n + 1)) (κ := P n / ħ) (neg_le_neg (S.node_le N n))
      (div_nonneg hPn.le hħ.le)
      (fun s _ => by simpa [Function.comp_def] using (d1 (-s)).scomp s (hasDerivAt_neg s))
      (fun s _ => by
        simpa [Function.comp_def] using ((d2 (-s)).scomp s (hasDerivAt_neg s)).fun_neg)
      (fun s hs => by
        have hx : -s ∈ Icc (S.node N (n + 1)) (S.node N n) := ⟨le_neg.1 hs.2, neg_le.1 hs.1⟩
        rw [S.coefficient_eq hV (S.Icc_node_subset hn hx), abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hħ.le)
          (div_le_div_of_nonneg_right (hP n hn _ hx) hħ.le) 2)
    simp only [neg_neg, norm_neg] at m
    rw [neg_sub_neg, S.node_sub, ← hΔ] at m
    set x := S.node N n
    set y := S.node N (n + 1)
    -- compare `‖η‖² + ħ²‖ξ‖²` with `P²‖η‖² + ħ²‖ξ‖²`
    have scale : ∀ u : ℝ, (P n / ħ) ^ 2 * ‖η u‖ ^ 2 + ‖ξ u‖ ^ 2
        = (P n ^ 2 * ‖η u‖ ^ 2 + ħ ^ 2 * ‖ξ u‖ ^ 2) / ħ ^ 2 := fun u => by
      field_simp
    rw [scale, scale, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at m
    have up : P n ^ 2 * ‖η x‖ ^ 2 + ħ ^ 2 * ‖ξ x‖ ^ 2 ≤ max 1 (B ^ 2) * G x := by
      simp only [hG]
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      exact (pow_le_pow_left₀ hPn.le (hPB n hn) 2).trans (le_max_right _ _)
    have down : G y ≤ max 1 (1 / ε ^ 2)
        * (P n ^ 2 * ‖η y‖ ^ 2 + ħ ^ 2 * ‖ξ y‖ ^ 2) := by
      simp only [hG]
      rw [mul_add]
      refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hε.le (hεP n hn) 2
    calc G y ≤ max 1 (1 / ε ^ 2) * (P n ^ 2 * ‖η y‖ ^ 2 + ħ ^ 2 * ‖ξ y‖ ^ 2) := down
      _ ≤ max 1 (1 / ε ^ 2) * ((max 1 (B ^ 2) * G x) * Real.exp (2 * (P n / ħ) * Δ)) := by
          gcongr
          exact m.trans (mul_le_mul_of_nonneg_right up (Real.exp_nonneg _))
      _ = C * Real.exp (2 * (P n / ħ) * Δ) * G x := by
          rw [hC]
          ring
  have key : ∀ n ≤ N, G (S.node N n)
      ≤ C ^ n * Real.exp (2 * (Δ * ∑ j ∈ range n, P j) / ħ) * G S.right := by
    intro n
    induction n with
    | zero => simp [S.node_zero]
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      refine (step n hn').trans ((mul_le_mul_of_nonneg_left (ih hn'.le)
        (mul_nonneg hC0 (Real.exp_nonneg _))).trans_eq ?_)
      have e : Real.exp (2 * (Δ * ∑ j ∈ range (n + 1), P j) / ħ)
          = Real.exp (2 * (Δ * ∑ j ∈ range n, P j) / ħ) * Real.exp (2 * (P n / ħ) * Δ) := by
        rw [← Real.exp_add, sum_range_succ]
        congr 1
        ring
      rw [e, pow_succ]
      ring
  have h := key N le_rfl
  rw [S.node_self hN] at h
  set X := Real.exp (2 * (Δ * ∑ j ∈ range N, P j) / ħ) with hX
  have hX1 : 1 ≤ X := by
    refine Real.one_le_exp (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hΔ0
      (sum_nonneg fun j hj => ?_))) hħ.le)
    exact hε.le.trans (hεP j (mem_range.1 hj))
  have hGb : G S.right = 1 + 2 * S.mass * E := by
    simp only [hG, h0, h1, norm_one, one_pow, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, sq_abs, S.wavenumber_sq hE.le]
    field_simp
  rw [hGb] at h
  set c := max 1 (1 / (2 * S.mass * E)) with hc
  have low : ‖η S.left‖ ^ 2 + ħ ^ 2 * ‖ξ S.left‖ ^ 2 / (2 * S.mass * E) ≤ c * G S.left := by
    simp only [hG]
    rw [mul_add, div_eq_inv_mul, ← one_div]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [S.inv_transmission_eq hħ hE, ← ha, ← hb, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have := low.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans (le_max_left _ _)))
  have e : c * (C ^ N * X * (1 + 2 * S.mass * E)) = c * C ^ N * (1 + 2 * S.mass * E) * X := by
    ring
  rw [e] at this
  rw [add_mul]
  linarith

omit hħ hE hV

/-- The integral of the momentum is close to its Riemann sum. -/
private theorem abs_sum_sub_integral_le {N : ℕ} (hN : N ≠ 0) {δ : ℝ}
    (hδ : ∀ j < N, ∀ x ∈ Icc (S.node N (j + 1)) (S.node N j),
      |S.momentum E x - S.momentum E (S.node N j)| ≤ δ) :
    |(S.right - S.left) / N * ∑ j ∈ range N, S.momentum E (S.node N j)
      - ∫ x in S.left..S.right, S.momentum E x| ≤ δ * (S.right - S.left) := by
  set Δ := (S.right - S.left) / N with hΔ
  have int : ∀ a b : ℝ, IntervalIntegrable (S.momentum E) volume a b := fun a b =>
    (S.continuous_momentum E).intervalIntegrable a b
  have key : ∀ n ≤ N, |Δ * ∑ j ∈ range n, S.momentum E (S.node N j)
      - ∫ x in S.node N n..S.right, S.momentum E x| ≤ n * (δ * Δ) := by
    intro n
    induction n with
    | zero => simp [S.node_zero]
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      have part : |Δ * S.momentum E (S.node N n)
          - ∫ x in S.node N (n + 1)..S.node N n, S.momentum E x| ≤ δ * Δ := by
        have c : Δ * S.momentum E (S.node N n)
            = ∫ _ in S.node N (n + 1)..S.node N n, S.momentum E (S.node N n) := by
          rw [intervalIntegral.integral_const, S.node_sub, smul_eq_mul]
        have len : δ * Δ = δ * |S.node N n - S.node N (n + 1)| := by
          rw [S.node_sub, abs_of_nonneg (S.step_nonneg N)]
        rw [c, ← intervalIntegral.integral_sub intervalIntegrable_const (int _ _),
          ← Real.norm_eq_abs, len]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [uIoc_of_le (S.node_le N n)] at hx
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hδ n hn' x (Ioc_subset_Icc_self hx)
      rw [← intervalIntegral.integral_add_adjacent_intervals (int _ (S.node N n)) (int _ _),
        sum_range_succ, mul_add, add_comm (∫ x in S.node N (n + 1)..S.node N n, S.momentum E x),
        add_sub_add_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add (ih hn'.le) part)
  have h := key N le_rfl
  have e : (N : ℝ) * (δ * Δ) = δ * (S.right - S.left) := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [hΔ]
    field_simp
  rwa [S.node_self hN, e] at h

include hE hV

/-- **Tunnelling through a barrier of any shape**: `ħ log T → -2 ∫ √(2m(V - E)) dx` for
`ħ → 0⁺`. -/
theorem tendsto_mul_log_transmission :
    Tendsto (fun ħ => ħ * Real.log (S.transmission ħ E)) (𝓝[>] 0)
      (𝓝 (-2 * ∫ x in S.left..S.right, S.momentum E x)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set L := S.right - S.left with hL
  have hL0 : 0 ≤ L := sub_nonneg.2 S.left_le_right
  set I₀ := ∫ x in S.left..S.right, S.momentum E x with hI
  set ε := δ / (8 * (L + 1)) with hεd
  have hε : 0 < ε := by positivity
  have hεL : 4 * (ε * L) < δ / 2 := by
    have : ε * (L + 1) = δ / 8 := by
      rw [hεd]
      field_simp
    linarith
  -- a partition on whose parts the momentum varies by less than `ε`
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := S.left) (b := S.right)).uniformContinuousOn_of_continuous
      (S.continuous_momentum E).continuousOn) ε hε
  obtain ⟨N, hNd⟩ := exists_nat_gt (L / d)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hL0 hd.le) hNd
  have hN : N ≠ 0 := Nat.cast_pos.1 hN0 |>.ne'
  have hΔd : L / N < d := by
    rw [div_lt_iff₀ hN0, mul_comm]
    exact (div_lt_iff₀ hd).1 hNd
  have osc : ∀ j < N, ∀ x ∈ Icc (S.node N (j + 1)) (S.node N j),
      |S.momentum E x - S.momentum E (S.node N j)| ≤ ε := by
    intro j hj x hx
    have hsub := S.Icc_node_subset hj
    have hdist : dist x (S.node N j) < d := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
      refine lt_of_le_of_lt ?_ hΔd
      rw [hL, ← S.node_sub N j]
      exact sub_le_sub_left hx.1 _
    have := hu x (hsub hx) _ (hsub ⟨S.node_le N j, le_rfl⟩) hdist
    exact (Real.dist_eq _ _ ▸ this).le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := S.left) (b := S.right)).exists_bound_of_continuousOn
    (S.continuous_momentum E).continuousOn
  set w : ℕ → ℝ := fun j => S.momentum E (S.node N j) with hw
  set p : ℕ → ℝ := fun j => max (w j - ε) 0 with hp
  set P : ℕ → ℝ := fun j => w j + ε with hP
  have hw0 : ∀ j, 0 ≤ w j := fun j => Real.sqrt_nonneg _
  have riemann := S.abs_sum_sub_integral_le hN osc
  rw [← hL, ← hI, abs_le] at riemann
  have sump : I₀ - 2 * (ε * L) ≤ L / N * ∑ j ∈ range N, p j := by
    have h1 : L / N * ∑ j ∈ range N, (w j - ε) ≤ L / N * ∑ j ∈ range N, p j :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_max_left _ _)
        (div_nonneg hL0 hN0.le)
    have h2 : L / N * ∑ j ∈ range N, (w j - ε) = L / N * ∑ j ∈ range N, w j - ε * L := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    linarith [riemann.1]
  have sumP : L / N * ∑ j ∈ range N, P j ≤ I₀ + 2 * (ε * L) := by
    have h2 : L / N * ∑ j ∈ range N, P j = L / N * ∑ j ∈ range N, w j + ε * L := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    linarith [riemann.2]
  set K := (2 + max 1 (1 / (2 * S.mass * E)) * (max 1 ((M + ε) ^ 2) * max 1 (1 / ε ^ 2)) ^ N
    * (1 + 2 * S.mass * E)) / 4 with hK
  have hK0 : 0 < K := by
    have := S.mass_pos
    positivity
  set c := (2 * N + 2) * Real.log 2 + |Real.log K| with hc
  have hc0 : 0 ≤ c := by
    have := Real.log_nonneg one_le_two
    positivity
  have small : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ * c < δ / 2 := by
    refine (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds).eventually_lt_const (half_pos hδ)
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const c
  filter_upwards [small, self_mem_nhdsWithin] with ħ hsmall hħ
  rw [Set.mem_Ioi] at hħ
  have hT := S.transmission_pos ħ E
  -- lower bound of `1/T`
  have low : Real.exp (2 * (L / N * ∑ j ∈ range N, p j) / ħ) / 2 ^ (2 * N + 2)
      ≤ (S.transmission ħ E)⁻¹ := by
    refine le_trans ?_ (S.le_inv_transmission hħ hE hV hN p (fun j _ => le_max_right _ _)
      fun j hj x hx => max_le ?_ (Real.sqrt_nonneg _))
    · have h1 : Real.exp (L / N * (∑ j ∈ range N, p j) / ħ) / 2 ^ N
          ≤ ∏ j ∈ range N, Real.cosh (p j / ħ * (L / N)) := by
        have e : Real.exp (L / N * (∑ j ∈ range N, p j) / ħ) / 2 ^ N
            = ∏ j ∈ range N, Real.exp (p j / ħ * (L / N)) / 2 := by
          rw [prod_div_distrib, prod_const, card_range, ← Real.exp_sum, mul_sum, sum_div]
          congr 2
          exact sum_congr rfl fun j _ => by ring
        rw [e]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        rw [Real.cosh_eq]
        exact div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (Real.exp_nonneg _)) zero_le_two
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have e : Real.exp (2 * (L / N * ∑ j ∈ range N, p j) / ħ) / 2 ^ (2 * N + 2)
          = (Real.exp (L / N * (∑ j ∈ range N, p j) / ħ) / 2 ^ N) ^ 2 / 4 := by
        rw [div_pow, ← Real.exp_natCast_mul, pow_add, mul_comm 2 N, pow_mul, div_div]
        congr 2
        · push_cast
          ring
        · norm_num
      rw [e]
      exact div_le_div_of_nonneg_right h2 (by norm_num)
    · have := abs_le.1 (osc j hj x hx)
      simp only [hw]
      linarith [this.1]
  -- upper bound of `1/T`
  have up : (S.transmission ħ E)⁻¹ ≤ K * Real.exp (2 * (L / N * ∑ j ∈ range N, P j) / ħ) := by
    refine S.inv_transmission_le hħ hE hV hN P hε (fun j _ => le_add_of_nonneg_left (hw0 j))
      (fun j hj => ?_) fun j hj x hx => ?_
    · have := hM _ (S.Icc_node_subset hj ⟨S.node_le N j, le_rfl⟩)
      exact add_le_add ((le_abs_self _).trans this) le_rfl
    · have := abs_le.1 (osc j hj x hx)
      simp only [hP, hw]
      linarith [this.2]
  have l1 := Real.log_le_log (by positivity) low
  have l2 := Real.log_le_log (inv_pos.2 hT) up
  rw [Real.log_inv, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp,
    Real.log_pow] at l1
  rw [Real.log_inv, Real.log_mul hK0.ne' (Real.exp_ne_zero _), Real.log_exp] at l2
  have m1 := mul_le_mul_of_nonneg_left l1 hħ.le
  have m2 := mul_le_mul_of_nonneg_left l2 hħ.le
  rw [mul_sub, mul_div_cancel₀ _ hħ.ne'] at m1
  rw [mul_add, mul_div_cancel₀ _ hħ.ne'] at m2
  push_cast at m1
  have k1 : ħ * ((2 * N + 2) * Real.log 2) ≤ ħ * c :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hħ.le
  have k2 : ħ * Real.log K ≤ ħ * c := by
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left ?_)) hħ.le
    have := Real.log_nonneg one_le_two
    positivity
  rw [mul_neg] at m1 m2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The semiclassical limit for the transmission amplitudes `t(ħ)` of the scattering
solutions. -/
theorem tendsto_mul_log_normSq {ψ φ : ℝ → ℝ → ℂ} {r t : ℝ → ℂ}
    (h : ∀ ħ, 0 < ħ → S.IsScattering ħ E (ψ ħ) (φ ħ) (r ħ) (t ħ)) :
    Tendsto (fun ħ => ħ * Real.log (normSq (t ħ))) (𝓝[>] 0)
      (𝓝 (-2 * ∫ x in S.left..S.right, S.momentum E x)) := by
  refine (S.tendsto_mul_log_transmission hE hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  rw [IsScattering.normSq_eq_transmission S hħ hE (h ħ hħ)]

end PhysicsMath.QuantumMechanics.OneDimension.Scatterer
