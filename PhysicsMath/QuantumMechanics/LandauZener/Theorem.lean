module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import PhysicsMath.QuantumMechanics.LandauZener.ExactSolution

/-!
# The theorem of Landau and Zener

A system that starts in one of the two states at `t → -∞` and is swept through the crossing of
`Equation.lean` is found in the same state at `t → +∞` with the probability `e^(-2π|G|²)`, and in
the other one with `1 - e^(-2π|G|²)`.

The proof is elementary. The exact solution `φ` of `ExactSolution.lean` ends in the first state,
its reversal `ψ` starts in it, and inner products of solutions are constant. Every solution that
starts in the first state is a multiple of `ψ`, so the final probability is
`|⟨φ,ψ⟩|² / (‖φ‖² ‖ψ‖²)`, which the values at `t = 0` give.

## Physical assumptions
The Schrödinger equation with the Hamiltonian of `Equation.lean`, and the Born rule: `|c_i|²` is
the probability of the state `i`.

## Main results
- `tendsto_of_start_first`: **the theorem of Landau and Zener**
- `tendsto_of_start_second`: the same for a start in the second state
- `exists_start_first`: such solutions exist

## References
- L. D. Landau, *Zur Theorie der Energieübertragung. II*, Phys. Z. Sowjetunion 2, 46 (1932)
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
- E. Majorana, *Atomi orientati in campo magnetico variabile*, Nuovo Cimento 9, 43 (1932)
-/

@[expose] public section

open Complex Filter
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.LandauZener

/-- `ψ(t) = (-φ₁(-t), φ₂(-t))`, the solution that starts in the first state. -/
theorem isSweepSolution_reversed {g : ℝ} (hg : g ≠ 0) :
    IsSweepSolution g (fun t => -sweepFirst g (-t)) (fun t => sweepSecond g (-t)) :=
  (isSweepSolution_sweep hg).reverse

/-- The values at `t = 0` of the exact solution: `‖φ‖²`, and `⟨φ,ψ⟩² / ‖φ‖⁴ = e^(-2πg²)`. -/
private theorem sweep_norms {g : ℝ} (hg : g ≠ 0) :
    0 < ‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2 ∧
      (‖sweepSecond g 0‖ ^ 2 - ‖sweepFirst g 0‖ ^ 2) ^ 2
        = Real.exp (-2 * Real.pi * g ^ 2)
          * (‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2) ^ 2 := by
  have hx : 0 < Real.pi * g ^ 2 / 2 :=
    div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hg)) two_pos
  set x := Real.pi * g ^ 2 / 2 with hx'
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  rw [norm_sweepFirst_zero_sq hg, norm_sweepSecond_zero_sq, ← hx']
  refine ⟨add_pos (div_pos Real.pi_pos (mul_pos two_pos hs))
    (div_pos Real.pi_pos (mul_pos two_pos hc)), ?_⟩
  have he : Real.exp (-2 * Real.pi * g ^ 2) = Real.exp (-x) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hx']
    push_cast
    ring
  have h1 : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have h2 : Real.exp (-x) * (Real.cosh x + Real.sinh x) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.sinh x - Real.cosh x = -(Real.exp (-x) ^ 2 * (Real.sinh x + Real.cosh x)) := by
    linear_combination (-1 : ℝ) * h1 + Real.exp (-x) * h2
  have h4 : Real.pi / (2 * Real.cosh x) - Real.pi / (2 * Real.sinh x)
      = -(Real.exp (-x) ^ 2
        * (Real.pi / (2 * Real.sinh x) + Real.pi / (2 * Real.cosh x))) := by
    field_simp
    linear_combination h3
  rw [h4, he]
  ring

/-- The theorem for a real coupling `g ≠ 0`. -/
private theorem tendsto_first_of_real {g : ℝ} (hg : g ≠ 0) {c₁ c₂ : ℝ → ℂ}
    (hc : IsSweepSolution g c₁ c₂) (h0 : Tendsto c₂ atBot (𝓝 0))
    (hn : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-2 * Real.pi * g ^ 2))) := by
  set φ₁ := sweepFirst g with hφ₁
  set φ₂ := sweepSecond g with hφ₂
  have hφ : IsSweepSolution g φ₁ φ₂ := isSweepSolution_sweep hg
  have hψ : IsSweepSolution g (fun t => -φ₁ (-t)) (fun t => φ₂ (-t)) := hφ.reverse
  obtain ⟨hN, hQ⟩ := sweep_norms hg
  rw [← hφ₁, ← hφ₂] at hN hQ
  set N := ‖φ₁ 0‖ ^ 2 + ‖φ₂ 0‖ ^ 2 with hNdef
  have hbound : ∀ (d₁ d₂ : ℝ → ℂ), IsSweepSolution g d₁ d₂ → ∀ t,
      ‖d₁ t‖ ^ 2 + ‖d₂ t‖ ^ 2 = ‖d₁ 0‖ ^ 2 + ‖d₂ 0‖ ^ 2 := fun d₁ d₂ hd t => hd.norm_eq t 0
  -- `⟨(-ψ̄₂, ψ̄₁), c⟩ = 0`
  have horth : ∀ t, -(φ₂ (-t)) * c₁ t + -(φ₁ (-t)) * c₂ t = 0 := by
    have hconst : ∀ t, -(φ₂ (-t)) * c₁ t + -(φ₁ (-t)) * c₂ t
        = -(φ₂ (-0)) * c₁ 0 + -(φ₁ (-0)) * c₂ 0 := fun t => by
      have h := hψ.conjSwap.inner_eq hc t 0
      simpa only [map_neg, conj_conj] using h
    have hlim : Tendsto (fun t => -(φ₂ (-t)) * c₁ t + -(φ₁ (-t)) * c₂ t) atBot (𝓝 0) := by
      have h1 : Tendsto (fun t => -(φ₂ (-t)) * c₁ t) atBot (𝓝 0) := by
        have h := (tendsto_sweepSecond g).comp tendsto_neg_atBot_atTop
        rw [← hφ₂] at h
        refine squeeze_zero_norm (a := fun t => ‖φ₂ (-t)‖) (fun t => ?_)
          (by simpa using h.norm)
        rw [norm_mul, norm_neg]
        refine mul_le_of_le_one_right (norm_nonneg _) ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
        linarith [hbound _ _ hc t, sq_nonneg ‖c₂ t‖]
      have h2 : Tendsto (fun t => -(φ₁ (-t)) * c₂ t) atBot (𝓝 0) := by
        refine squeeze_zero_norm (a := fun t => √N * ‖c₂ t‖) (fun t => ?_)
          (by simpa using h0.norm.const_mul √N)
        rw [norm_mul, norm_neg]
        refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _)
        linarith [hbound _ _ hφ (-t), sq_nonneg ‖φ₂ (-t)‖]
      simpa using h1.add h2
    have h00 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hconst t).symm) hlim
    intro t
    rw [hconst, h00]
  -- hence `c` is a multiple of `ψ`
  have hψ0 : ‖-φ₁ (-0)‖ ^ 2 + ‖φ₂ (-0)‖ ^ 2 = N := by rw [neg_zero, norm_neg]
  set k : ℂ := (conj (-φ₁ (-0)) * c₁ 0 + conj (φ₂ (-0)) * c₂ 0) / N with hk
  have hNC : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hNN : conj (-φ₁ (-0)) * -φ₁ (-0) + conj (φ₂ (-0)) * φ₂ (-0) = N := by
    rw [conj_mul', conj_mul']
    exact_mod_cast hψ0
  have hk1 : c₁ 0 = k * -φ₁ (-0) := by
    have h := horth 0
    rw [hk, div_mul_eq_mul_div, eq_div_iff hNC, ← hNN]
    linear_combination (-conj (φ₂ (-0))) * h
  have hk2 : c₂ 0 = k * φ₂ (-0) := by
    have h := horth 0
    rw [hk, div_mul_eq_mul_div, eq_div_iff hNC, ← hNN, map_neg]
    linear_combination (-conj (φ₁ (-0))) * h
  have hck : ∀ t, c₁ t = k * -φ₁ (-t) ∧ c₂ t = k * φ₂ (-t) := fun t => by
    have h := (hc.sub (hψ.const_mul k)).norm_eq t 0
    rw [← hk1, ← hk2, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at h
    have h1 := sq_nonneg ‖c₁ t - k * -φ₁ (-t)‖
    have h2 := sq_nonneg ‖c₂ t - k * φ₂ (-t)‖
    refine ⟨sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) h1))),
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) h2)))⟩
  have hkN : ‖k‖ ^ 2 * N = 1 := by
    have h := hn
    rw [(hck 0).1, (hck 0).2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, hψ0] at h
    exact h
  -- `⟨φ, c⟩` is constant and `φ₂ → 0`
  set I₀ : ℂ := conj (φ₁ 0) * c₁ 0 + conj (φ₂ 0) * c₂ 0 with hI₀
  have hI0val : I₀ = k * ((‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [hI₀, (hck 0).1, (hck 0).2, neg_zero]
    push_cast
    rw [← conj_mul', ← conj_mul']
    ring
  have hφ2 : Tendsto φ₂ atTop (𝓝 0) := tendsto_sweepSecond g
  have hlim : Tendsto (fun t => conj (φ₁ t) * c₁ t) atTop (𝓝 I₀) := by
    have h2 : Tendsto (fun t => conj (φ₂ t) * c₂ t) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => ‖φ₂ t‖) (fun t => ?_) (by simpa using hφ2.norm)
      rw [norm_mul, norm_conj]
      refine mul_le_of_le_one_right (norm_nonneg _) ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
      linarith [hbound _ _ hc t, sq_nonneg ‖c₁ t‖]
    have h := (tendsto_const_nhds (x := I₀)).sub h2
    rw [sub_zero] at h
    exact h.congr fun t => by rw [hI₀, ← hφ.inner_eq hc t 0, add_sub_cancel_right]
  have hφ1 : Tendsto (fun t => ‖φ₁ t‖ ^ 2) atTop (𝓝 N) := by
    have h : Tendsto (fun t => N - ‖φ₂ t‖ ^ 2) atTop (𝓝 N) := by
      simpa using (hφ2.norm.pow 2).const_sub N
    exact h.congr fun t => by rw [hNdef, ← hbound _ _ hφ t, add_sub_cancel_right]
  have hprod : Tendsto (fun t => ‖φ₁ t‖ ^ 2 * ‖c₁ t‖ ^ 2) atTop (𝓝 (‖I₀‖ ^ 2)) :=
    (hlim.norm.pow 2).congr fun t => by rw [norm_mul, norm_conj, mul_pow]
  have hval : ‖I₀‖ ^ 2 / N = Real.exp (-2 * Real.pi * g ^ 2) := by
    rw [div_eq_iff hN.ne', hI0val, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, hQ]
    linear_combination Real.exp (-2 * Real.pi * g ^ 2) * N * hkN
  rw [← hval]
  refine (hprod.div hφ1 hN.ne').congr' ?_
  filter_upwards [hφ1.eventually_ne hN.ne'] with t ht
  rw [Pi.div_apply, mul_div_cancel_left₀ _ ht]

variable {G : ℂ} {c₁ c₂ : ℝ → ℂ}

/-- **The theorem of Landau and Zener**: a solution that starts in the first state, `c₂ → 0` for
`t → -∞`, stays there with the probability `e^(-2π|G|²)` and ends in the second state with the
probability `1 - e^(-2π|G|²)`. -/
theorem tendsto_of_start_first (hc : IsSweepSolution G c₁ c₂) (h0 : Tendsto c₂ atBot (𝓝 0))
    (hn : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-2 * Real.pi * ‖G‖ ^ 2))) ∧
      Tendsto (fun t => ‖c₂ t‖ ^ 2) atTop (𝓝 (1 - Real.exp (-2 * Real.pi * ‖G‖ ^ 2))) := by
  have h1 : Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-2 * Real.pi * ‖G‖ ^ 2))) := by
    by_cases hG : G = 0
    · -- without coupling nothing happens
      subst hG
      have hz : IsSweepSolution 0 (fun _ => 0) c₂ :=
        ⟨fun t => (hasDerivAt_const t (0 : ℂ)).congr_deriv (by ring),
          fun t => (hc.second t).congr_deriv (by rw [map_zero, zero_mul, zero_mul])⟩
      have h2 : ∀ t, ‖c₂ t‖ = ‖c₂ 0‖ := fun t => by
        have h := hz.norm_eq t 0
        rwa [norm_zero, zero_pow two_ne_zero, zero_add, zero_add,
          pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h
      have h3 : ‖c₂ 0‖ = 0 := by
        have h := h0.norm
        rw [norm_zero] at h
        exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 t).symm) h
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
      refine tendsto_const_nhds.congr fun t => ?_
      have h := hc.norm_eq t 0
      rw [hn, h2, h3, zero_pow two_ne_zero, add_zero] at h
      exact h.symm
    · -- a change of the phase of `c₂` makes the coupling real
      have hg : ‖G‖ ≠ 0 := norm_ne_zero_iff.2 hG
      have hgC : (‖G‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hg
      set u : ℂ := G / ‖G‖ with hu
      have hu1 : ‖u‖ = 1 := by
        rw [hu, norm_div, norm_real, norm_norm, div_self hg]
      have hGu : (‖G‖ : ℂ) * u = G := mul_div_cancel₀ _ hgC
      have huG : u * conj G = ‖G‖ := by
        rw [hu, div_mul_eq_mul_div, mul_conj', pow_two, mul_div_cancel_right₀ _ hgC]
      have hd : IsSweepSolution (‖G‖ : ℝ) c₁ (fun t => u * c₂ t) := by
        refine ⟨fun t => (hc.first t).congr_deriv ?_,
          fun t => ((hc.second t).const_mul u).congr_deriv ?_⟩
        · rw [← mul_assoc (‖G‖ : ℂ), hGu]
        · rw [conj_ofReal]
          linear_combination (-I * c₁ t) * huG
      refine tendsto_first_of_real hg hd (by simpa using h0.const_mul u) ?_
      rw [norm_mul, hu1, one_mul, hn]
  refine ⟨h1, (h1.const_sub 1).congr fun t => ?_⟩
  rw [sub_eq_iff_eq_add', hc.norm_eq t 0, hn]

/-- **The start in the second state** gives the same probabilities. -/
theorem tendsto_of_start_second (hc : IsSweepSolution G c₁ c₂) (h0 : Tendsto c₁ atBot (𝓝 0))
    (hn : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖c₂ t‖ ^ 2) atTop (𝓝 (Real.exp (-2 * Real.pi * ‖G‖ ^ 2))) ∧
      Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (1 - Real.exp (-2 * Real.pi * ‖G‖ ^ 2))) := by
  have h := tendsto_of_start_first hc.conjSwap (by simpa using h0.star)
    (by rw [norm_neg, norm_conj, norm_conj, add_comm, hn])
  simpa only [norm_neg, norm_conj] using h

/-- **Solutions that start in the first state exist**, for every coupling. -/
theorem exists_start_first (G : ℂ) :
    ∃ c₁ c₂ : ℝ → ℂ, IsSweepSolution G c₁ c₂ ∧ Tendsto c₂ atBot (𝓝 0) ∧
      ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 := by
  by_cases hG : G = 0
  · subst hG
    have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(I * t ^ 2 / 4)))
        (-I * (t / 2 * cexp (-(I * t ^ 2 / 4)))) t := fun t => by
      have h1 : HasDerivAt (fun z : ℂ => -(I * z ^ 2 / 4)) (-I * (t / 2)) (t : ℂ) := by
        refine (((hasDerivAt_pow 2 (t : ℂ)).const_mul I).div_const 4).neg.congr_deriv ?_
        push_cast
        ring
      exact h1.cexp.comp_ofReal.congr_deriv (by ring)
    refine ⟨_, fun _ => 0, ⟨fun t => (h t).congr_deriv (by rw [zero_mul, add_zero]),
      fun t => (hasDerivAt_const t (0 : ℂ)).congr_deriv (by rw [map_zero]; ring)⟩,
      tendsto_const_nhds, ?_⟩
    rw [ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero,
      norm_one, norm_zero]
    ring
  · have hg : ‖G‖ ≠ 0 := norm_ne_zero_iff.2 hG
    have hgC : (‖G‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hg
    set u : ℂ := conj G / ‖G‖ with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, norm_conj, norm_real, norm_norm, div_self hg]
    have hGu : G * u = ‖G‖ := by
      rw [hu, mul_div_assoc', mul_conj', pow_two, mul_div_cancel_right₀ _ hgC]
    have huG : (‖G‖ : ℂ) * u = conj G := mul_div_cancel₀ _ hgC
    have hψ := isSweepSolution_reversed hg
    set ψ₁ : ℝ → ℂ := fun t => -sweepFirst ‖G‖ (-t) with hψ₁
    set ψ₂ : ℝ → ℂ := fun t => sweepSecond ‖G‖ (-t) with hψ₂
    have hd : IsSweepSolution G ψ₁ (fun t => u * ψ₂ t) := by
      refine ⟨fun t => (hψ.first t).congr_deriv ?_,
        fun t => ((hψ.second t).const_mul u).congr_deriv ?_⟩
      · rw [← mul_assoc G, hGu]
      · rw [conj_ofReal]
        linear_combination (-I * ψ₁ t) * huG
    set N := ‖ψ₁ 0‖ ^ 2 + ‖u * ψ₂ 0‖ ^ 2 with hN
    have hNpos : 0 < N := by
      have h := (sweep_norms hg).1
      rw [hN, norm_mul, hu1, one_mul]
      simpa only [hψ₁, hψ₂, neg_zero, norm_neg] using h
    have hk : ‖((√N)⁻¹ : ℂ)‖ ^ 2 = N⁻¹ := by
      rw [norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hNpos.le]
    refine ⟨_, _, hd.const_mul ((√N)⁻¹ : ℂ), ?_, ?_⟩
    · have h := (tendsto_sweepSecond ‖G‖).comp tendsto_neg_atBot_atTop
      simpa using (h.const_mul u).const_mul ((√N)⁻¹ : ℂ)
    · rw [norm_mul, norm_mul _ (u * ψ₂ 0), mul_pow, mul_pow, hk, ← mul_add, ← hN,
        inv_mul_cancel₀ hNpos.ne']

end PhysicsMath.QuantumMechanics.LandauZener
