module

public import PhysicsMath.Mathematics.CyclicArgumentSum
public import PhysicsMath.Mathematics.RealRootedWinding
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.AffinityBound
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Discriminant

/-!
# The slowest mode of a single cycle winds once

The winding number of an oscillating mode can be read off from its exponent `λ` alone: the arguments
of the numbers `λ + ν j`, where `-ν j` are the zeros of `D(x) - 2 √(PQ)`, add up to `2π |W|`. A mode
with `|W| ≥ 2` is never the slowest one. This is a discrete oscillation theorem.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main results
- `SingleCycle.sum_arg_add_nu`: **`∑ arg (λ + ν j) = 2π |W|`**
- `SingleCycle.abs_windingNumber_eq_one`: **the slowest mode winds once around the ring**

Kolchinsky, Ohga and Ito prove such statements in another way.

## References
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The deformation that connects the diagonal matrix of the numbers `X j` with `λ + H`. -/
private theorem sum_arg_of_path {X Z : ZMod N → ℂ} (him : 0 < lam.im) (hX : ∀ j, 0 < (X j).im)
    (hXZ : ∀ j, X j + Z j = lam + (S.a j + S.b (j - 1)))
    (hdet : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ (cyclicTridiagonal
      (fun j => X j + (τ ^ 2 : ℝ) * Z j) (fun i => -((τ * √(S.a i * S.b i) : ℝ) : ℂ))
      fun i => -((τ * √(S.a i * S.b i) : ℝ) : ℂ)).det = r) :
    ∑ j, arg (X j) = ∑ j, arg (lam + S.nu j) := by
  have h := sum_arg_eq_of_cyclic_path S.three_le (d := fun τ j => X j + (τ ^ 2 : ℝ) * Z j)
    (c := fun i => √(S.a i * S.b i)) (z := fun j => lam + S.nu j) (fun i => by fun_prop)
    (fun τ hτ j => ?_) hdet (fun j => by rwa [add_im, ofReal_im, add_zero]) fun x => ?_
  · simpa using h
  · have h1 := congrArg im (hXZ j)
    simp only [add_im, ofReal_im, add_zero] at h1
    rw [add_im, im_ofReal_mul]
    have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.1 hτ.2
    have h3 : (X j).im + τ ^ 2 * (Z j).im = (1 - τ ^ 2) * (X j).im + τ ^ 2 * lam.im := by
      rw [← h1]
      ring
    rw [h3]
    rcases h2.eq_or_lt with h4 | h4
    · rw [h4]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h4) (hX j))
        (mul_nonneg (sq_nonneg _) him.le)
  · rw [prod_congr rfl fun j _ => (add_assoc x lam (S.nu j)).symm, ← S.det_add_eq_prod_nu]
    congr 1
    ext i j
    rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply, cyclicTridiagonal_apply,
      cyclicTridiagonal_apply]
    by_cases h1 : j = i
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1.symm, one_pow, ofReal_one, one_mul, hXZ]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (Ne.symm h1), zero_add]

omit [NeZero N] in
/-- The determinant along the path is positive. -/
private theorem exists_pos_eq {P C τ : ℝ} (hP : 0 < P) (hC : 0 ≤ C) (hCP : C < P)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - τ ^ N * C / P) * (P - τ ^ N * C) := by
  have h1 : τ ^ N * C ≤ C := mul_le_of_le_one_left hC (pow_le_one₀ hτ.1 hτ.2)
  refine mul_pos ?_ (by linarith)
  rw [sub_pos, div_lt_one hP]
  linarith

/-- **The winding number of a mode follows from its exponent**: `∑ arg (λ + ν j) = 2π |W|`. -/
theorem sum_arg_add_nu (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    ∑ j, arg (lam + S.nu j) = 2 * Real.pi * |windingNumber v| := by
  obtain ⟨hv, hturn⟩ := S.mode_turns h him
  obtain ⟨-, hsign, -⟩ := S.exists_slopeCycle h him
  have hJ := S.current_ne_zero h him.ne'
  have hP : 0 < ∏ i, S.a i := prod_pos fun i _ => S.a_pos i
  have hQ : 0 < ∏ i, S.b i := prod_pos fun i _ => S.b_pos i
  have hc : ∀ i, (√(S.a i * S.b i) : ℂ) * √(S.a i * S.b i) = S.a i * S.b i := fun i => by
    rw [← ofReal_mul, Real.mul_self_sqrt (mul_pos (S.a_pos i) (S.b_pos i)).le, ofReal_mul]
  have ha : ∀ i, (S.a i : ℂ) ≠ 0 := fun i => ofReal_ne_zero.2 (S.a_pos i).ne'
  have hb : ∀ i, (S.b i : ℂ) ≠ 0 := fun i => ofReal_ne_zero.2 (S.b_pos i).ne'
  have hsum : ∀ j, S.a (j - 1) * v (j - 1) / v j + S.b j * v (j + 1) / v j
      = lam + (S.a j + S.b (j - 1)) := fun j => by
    have h1 := S.mode_eq h (j - 1)
    rw [sub_add_cancel] at h1
    have h2 := hv j
    field_simp
    linear_combination h1
  have hwind : 2 * Real.pi * windingNumber v = ∑ i, arg (v (i + 1) / v i) := by
    rw [windingNumber, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hprod : ∏ i, v (i + 1) / v i = 1 := by
    rw [prod_div_distrib, prod_cyclic_succ, div_self (prod_ne_zero_iff.2 fun i _ => hv i)]
  have hA := S.affinity_ne_zero h him.ne'
  have hlt : ∀ {p q : ℝ}, 0 < p → 0 < q → q < p → √(p * q) < p := fun hp hq hqp => by
    rw [Real.sqrt_lt' hp, sq]
    exact mul_lt_mul_of_pos_left hqp hp
  have hpow : ∀ τ : ℝ, ∏ i, τ * √(S.a i * S.b i)
      = τ ^ N * √((∏ i, S.a i) * ∏ i, S.b i) := fun τ => by
    rw [prod_mul_distrib, prod_const, card_univ, ZMod.card, S.prod_sqrt]
  rcases lt_or_gt_of_ne hJ with hJ | hJ
  · have hW : 0 < windingNumber v := pos_of_mul_neg_left hsign hJ.le
    have hr : ∀ i, 0 < (v (i + 1) / v i).im := fun i => pos_of_mul_neg_right (hturn i) hJ.le
    have hPQ : ∏ i, S.a i < ∏ i, S.b i := by
      by_contra h1
      refine hJ.not_gt (S.current_pos_iff.2 (lt_of_le_of_ne ?_ hA.symm))
      rw [S.affinity_eq_log]
      exact Real.log_nonneg ((one_le_div hQ).2 (not_lt.1 h1))
    have hXp : ∏ i, (S.b i * (v (i + 1) / v i) : ℂ) = (∏ i, S.b i : ℝ) := by
      rw [prod_mul_distrib, hprod, mul_one, ofReal_prod]
    have hX0 : ∀ i, (S.b i * (v (i + 1) / v i) : ℂ) ≠ 0 := fun i =>
      mul_ne_zero (hb i) (div_ne_zero (hv _) (hv _))
    rw [abs_of_pos hW, hwind, ← S.sum_arg_of_path (X := fun i => S.b i * (v (i + 1) / v i))
      (Z := fun i => S.a (i - 1) * v (i - 1) / v i) him
      (fun i => by rw [im_ofReal_mul]; exact mul_pos (S.b_pos i) (hr i))
      (fun i => by rw [← hsum i]; ring) fun τ hτ => ?_]
    · exact sum_congr rfl fun i _ => arg_ofReal_mul (S.b_pos i) _
    · have hCQ : √((∏ i, S.a i) * ∏ i, S.b i) < ∏ i, S.b i := by
        rw [mul_comm]
        exact hlt hQ hP hPQ
      refine ⟨_, exists_pos_eq (N := N) hQ (Real.sqrt_nonneg _) hCQ hτ, ?_⟩
      have h1 := det_cyclicTridiagonal_of_factor' S.three_le
        (fun i => (S.b i * (v (i + 1) / v i) : ℂ))
        (fun i => ((τ * √(S.a i * S.b i) : ℝ) : ℂ) / (S.b i * (v (i + 1) / v i)))
        fun i => ((τ * √(S.a i * S.b i) : ℝ) : ℂ)
      rw [prod_div_distrib, hXp, ← ofReal_prod, hpow] at h1
      push_cast at h1 ⊢
      rw [← h1]
      congr 2
      · funext i
        have h2 := hX0 (i - 1)
        have h3 := hc (i - 1)
        have h4 := hv i
        have h5 := hv (i - 1)
        have h6 := hb (i - 1)
        rw [sub_add_cancel] at h2 ⊢
        field_simp
        linear_combination (-(τ : ℂ) ^ 2 * v (i - 1)) * h3
      · funext i
        rw [div_mul_cancel₀ _ (hX0 i)]
  · have hW : windingNumber v < 0 := neg_of_mul_neg_left hsign hJ.le
    have hr : ∀ i, (v (i + 1) / v i).im < 0 := fun i => neg_of_mul_neg_right (hturn i) hJ.le
    have hr' : ∀ i, 0 < (v i / v (i + 1)).im := fun i => by
      rw [← inv_div, inv_im]
      exact div_pos (neg_pos.2 (hr i)) (normSq_pos.2 (div_ne_zero (hv _) (hv _)))
    have hPQ : ∏ i, S.b i < ∏ i, S.a i := by
      by_contra h1
      refine (S.current_pos_iff.1 hJ).not_ge ?_
      rw [S.affinity_eq_log]
      exact Real.log_nonpos (div_pos hP hQ).le ((div_le_one hQ).2 (not_lt.1 h1))
    have hCP := hlt hP hQ hPQ
    have hXp : ∏ i, (S.a i * (v i / v (i + 1)) : ℂ) = (∏ i, S.a i : ℝ) := by
      rw [prod_mul_distrib, prod_congr rfl fun i _ => (inv_div (v (i + 1)) (v i)).symm,
        prod_inv_distrib, hprod, inv_one, mul_one, ofReal_prod]
    have hX0 : ∀ i, (S.a i * (v i / v (i + 1)) : ℂ) ≠ 0 := fun i =>
      mul_ne_zero (ha i) (div_ne_zero (hv _) (hv _))
    rw [abs_of_neg hW, mul_neg, hwind, ← S.sum_arg_of_path
      (X := fun i => S.a (i - 1) * (v (i - 1) / v i)) (Z := fun i => S.b i * v (i + 1) / v i) him
      (fun i => by
        have h1 := hr' (i - 1)
        rw [sub_add_cancel] at h1
        rw [im_ofReal_mul]
        exact mul_pos (S.a_pos _) h1)
      (fun i => by rw [← hsum i]; ring) fun τ hτ => ?_]
    · rw [← sum_cyclic_succ, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [add_sub_cancel_right, arg_ofReal_mul (S.a_pos i), ← inv_div, arg_inv, ite_eq_right]
      exact fun h1 => (hr i).ne (arg_eq_pi_iff.1 h1).2
    · refine ⟨_, exists_pos_eq (N := N) hP (Real.sqrt_nonneg _) hCP hτ, ?_⟩
      have h1 := det_cyclicTridiagonal_of_factor S.three_le
        (fun i => (S.a (i - 1) * (v (i - 1) / v i) : ℂ))
        (fun i => ((τ * √(S.a i * S.b i) : ℝ) : ℂ) / (S.a i * (v i / v (i + 1))))
        fun i => ((τ * √(S.a i * S.b i) : ℝ) : ℂ)
      have h2 : ∏ i, (S.a (i - 1) * (v (i - 1) / v i) : ℂ) = (∏ i, S.a i : ℝ) := by
        rw [← hXp, ← prod_cyclic_succ]
        simp only [add_sub_cancel_right]
      rw [prod_div_distrib, hXp, h2, ← ofReal_prod, hpow] at h1
      push_cast at h1 ⊢
      rw [← h1]
      congr 2
      · funext i
        have h2 := hX0 i
        have h3 := hc i
        have h4 := hv i
        have h5 := hv (i + 1)
        have h6 := ha i
        field_simp
        linear_combination (-(τ : ℂ) ^ 2 * v (i + 1)) * h3
      · funext i
        rw [add_sub_cancel_right, div_mul_cancel₀ _ (hX0 i)]

/-- **The slowest mode winds once around the ring.** -/
theorem abs_windingNumber_eq_one (h : IsSlowestMode S.rates lam v) (him : 0 < lam.im) :
    |windingNumber v| = 1 := by
  obtain ⟨⟨W, hW1, hW⟩, -⟩ := S.exists_slopeCycle h.toIsRelaxationMode him
  have hA := S.affinity_ne_zero h.toIsRelaxationMode him.ne'
  rcases hW1.eq_or_lt with h1 | h1
  · rw [hW, ← h1, Nat.cast_one]
  · exfalso
    have h2 : (2 : ℝ) ≤ W := by exact_mod_cast h1
    obtain ⟨z, hz0, hzre, hz⟩ := exists_root_of_two_pi_lt (S.nu_pos hA)
      (S.re_neg h.toIsRelaxationMode him.ne') him (S.prod_add_nu_eq h.toIsRelaxationMode) (by
        rw [S.sum_arg_add_nu h.toIsRelaxationMode him, hW]
        nlinarith [Real.two_pi_pos])
    obtain ⟨x, hx⟩ := S.exists_mode_iff.2 hz
    exact (h.re_le z x hz0 hx).not_gt hzre

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
