module

public import PhysicsMath.Mathematics.ScalarLinearODE
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Ice and climate: two stable temperatures

Budyko's model of the temperature `T` of a planet: `C dT/dt = F (1 - A(T))/4 - (a + bT)`, with the
solar constant `F`, the outgoing heat radiation `a + bT`, `b > 0`, and an albedo that is `A_i` for
an icy planet, `T < T_c`, and `A_w < A_i` for a warm one, `T ≥ T_c`.

For `4(a + bT_c)/(1 - A_w) ≤ F < 4(a + bT_c)/(1 - A_i)` there are two equilibria, an icy and an
ice-free one; outside this interval there is only one. Every equilibrium away from `T_c` is stable:
a solution that starts nearby tends to it.

## Physical assumptions
- The balance of energy of the planet with a linear law of the outgoing radiation and a jump of the
  albedo at the temperature `T_c` is an input that describes the system.

## Main definitions
- `energyBalance`, `IsBudykoSolution`

## Main results
- `energyBalance_eq_zero_iff`, `two_equilibria`, `two_equilibria_interval`,
  `existsUnique_equilibrium`
- `IsBudykoSolution.eq_of_close`, `IsBudykoSolution.tendsto_of_close`,
  `exists_isBudykoSolution`

## References
- M. I. Budyko, *The effect of solar radiation variations on the climate of the Earth*, Tellus 21,
  611 (1969)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The absorbed minus the emitted power per area, `F (1 - A(T))/4 - (a + bT)`. -/
noncomputable def energyBalance (F a b Ai Aw Tc T : ℝ) : ℝ :=
  F * (1 - if T < Tc then Ai else Aw) / 4 - (a + b * T)

/-- A temperature history of the planet, `C dT/dt = energyBalance T` for `t ≥ 0`. -/
def IsBudykoSolution (C F a b Ai Aw Tc : ℝ) (T : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt T (energyBalance F a b Ai Aw Tc (T t) / C) t

variable {C F a b Ai Aw Tc T₀ : ℝ} {T : ℝ → ℝ}

/-- The equilibria: the icy temperature `(F(1 - A_i)/4 - a)/b` if it is below `T_c`, and the warm
one `(F(1 - A_w)/4 - a)/b` if it is not. -/
theorem energyBalance_eq_zero_iff (hb : 0 < b) (T : ℝ) :
    energyBalance F a b Ai Aw Tc T = 0 ↔
      (T < Tc ∧ T = (F * (1 - Ai) / 4 - a) / b) ∨
        (Tc ≤ T ∧ T = (F * (1 - Aw) / 4 - a) / b) := by
  have key : ∀ A : ℝ, F * (1 - A) / 4 - (a + b * T) = 0 ↔ T = (F * (1 - A) / 4 - a) / b :=
    fun A => by
      rw [eq_div_iff hb.ne']
      constructor <;> intro h <;> linarith
  unfold energyBalance
  split_ifs with h
  · rw [key]
    exact ⟨fun e => Or.inl ⟨h, e⟩,
      fun e => e.elim (fun e => e.2) fun e => absurd h (not_lt.2 e.1)⟩
  · rw [key]
    exact ⟨fun e => Or.inr ⟨not_lt.1 h, e⟩,
      fun e => e.elim (fun e => absurd e.1 h) fun e => e.2⟩

private theorem lt_Tc_iff (hb : 0 < b) {A : ℝ} (hA : A < 1) :
    (F * (1 - A) / 4 - a) / b < Tc ↔ F < 4 * (a + b * Tc) / (1 - A) := by
  rw [div_lt_iff₀ hb, lt_div_iff₀ (sub_pos.2 hA)]
  constructor <;> intro h <;> linarith

/-- The interval of solar constants with two climates is not empty. -/
theorem two_equilibria_interval (hA : Aw < Ai) (hAi : Ai < 1) (hc : 0 < a + b * Tc) :
    4 * (a + b * Tc) / (1 - Aw) < 4 * (a + b * Tc) / (1 - Ai) :=
  div_lt_div_of_pos_left (by linarith) (sub_pos.2 hAi) (by linarith)

/-- **Two climates**: in the interval `4(a + bT_c)/(1 - A_w) ≤ F < 4(a + bT_c)/(1 - A_i)` there is
an icy and an ice-free equilibrium. Inside the interval neither sits at `T_c`, so that both are
stable (`IsBudykoSolution.tendsto_of_close`). -/
theorem two_equilibria (hb : 0 < b) (hA : Aw < Ai) (hAi : Ai < 1)
    (h1 : 4 * (a + b * Tc) / (1 - Aw) ≤ F) (h2 : F < 4 * (a + b * Tc) / (1 - Ai)) :
    ∃ Ti Tw, Ti < Tc ∧ Tc ≤ Tw ∧ (4 * (a + b * Tc) / (1 - Aw) < F → Tc < Tw) ∧
      energyBalance F a b Ai Aw Tc Ti = 0 ∧ energyBalance F a b Ai Aw Tc Tw = 0 := by
  have hi := (lt_Tc_iff hb hAi).2 h2
  have hw : Tc ≤ (F * (1 - Aw) / 4 - a) / b :=
    not_lt.1 fun h => absurd ((lt_Tc_iff hb (hA.trans hAi)).1 h) (not_lt.2 h1)
  refine ⟨_, _, hi, hw, fun h => ?_, (energyBalance_eq_zero_iff hb _).2 (Or.inl ⟨hi, rfl⟩),
    (energyBalance_eq_zero_iff hb _).2 (Or.inr ⟨hw, rfl⟩)⟩
  rw [div_lt_iff₀ (sub_pos.2 (hA.trans hAi))] at h
  rw [lt_div_iff₀ hb]
  linarith

/-- Outside of the interval there is exactly one equilibrium. -/
theorem existsUnique_equilibrium (hb : 0 < b) (hA : Aw < Ai) (hAi : Ai < 1)
    (hc : 0 ≤ a + b * Tc)
    (h : F < 4 * (a + b * Tc) / (1 - Aw) ∨ 4 * (a + b * Tc) / (1 - Ai) ≤ F) :
    ∃! T, energyBalance F a b Ai Aw Tc T = 0 := by
  have hAw : Aw < 1 := hA.trans hAi
  have hle : 4 * (a + b * Tc) / (1 - Aw) ≤ 4 * (a + b * Tc) / (1 - Ai) :=
    div_le_div_of_nonneg_left (by linarith) (sub_pos.2 hAi) (by linarith)
  simp only [energyBalance_eq_zero_iff hb]
  rcases h with h | h
  · have hi := (lt_Tc_iff hb hAi).2 (h.trans_le hle)
    have hw := (lt_Tc_iff (F := F) (a := a) (Tc := Tc) hb hAw).2 h
    refine ⟨_, Or.inl ⟨hi, rfl⟩, fun y hy => hy.elim (fun e => e.2) fun e => ?_⟩
    exact absurd (e.2 ▸ e.1) (not_le.2 hw)
  · have hi : Tc ≤ (F * (1 - Ai) / 4 - a) / b :=
      not_lt.1 fun h' => absurd ((lt_Tc_iff hb hAi).1 h') (not_lt.2 h)
    have hw : Tc ≤ (F * (1 - Aw) / 4 - a) / b :=
      not_lt.1 fun h' => absurd ((lt_Tc_iff hb hAw).1 h') (not_lt.2 (hle.trans h))
    refine ⟨_, Or.inr ⟨hw, rfl⟩, fun y hy => hy.elim (fun e => ?_) fun e => e.2⟩
    exact absurd (e.2 ▸ e.1) (not_lt.2 hi)

/-! ### Stability -/

/-- Near an equilibrium `T₀ ≠ T_c` the balance is linear, `b (T₀ - T)`. -/
theorem energyBalance_eq_of_close (h0 : energyBalance F a b Ai Aw Tc T₀ = 0) {x : ℝ}
    (hx : |x - T₀| < |T₀ - Tc|) : energyBalance F a b Ai Aw Tc x = b * (T₀ - x) := by
  have hiff : (x < Tc ↔ T₀ < Tc) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases lt_or_ge T₀ Tc with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1 h2
      exact iff_of_true (by linarith) h
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 h2
      exact iff_of_false (not_lt.2 (by linarith)) (not_lt.2 h)
  unfold energyBalance at h0 ⊢
  simp only [hiff]
  linear_combination h0

namespace IsBudykoSolution

/-- A solution that starts closer to the equilibrium `T₀` than `T_c` is stays there and is given
by `T = T₀ + (T(0) - T₀) e^{-bt/C}`. -/
theorem eq_of_close (h : IsBudykoSolution C F a b Ai Aw Tc T) (hC : 0 < C) (hb : 0 < b)
    (h0 : energyBalance F a b Ai Aw Tc T₀ = 0) (hclose : |T 0 - T₀| < |T₀ - Tc|) {t : ℝ}
    (ht : 0 ≤ t) : T t = T₀ + (T 0 - T₀) * Real.exp (-(b / C * t)) := by
  obtain ⟨r, hr0, hr1⟩ := exists_between hclose
  have hr : 0 < r := (abs_nonneg _).trans_lt hr0
  have hstay : ∀ s, 0 ≤ s → |T s - T₀| < |T₀ - Tc| := by
    intro s hs
    have key : ∀ ⦃x⦄, x ∈ Icc 0 s → (T x - T₀) ^ 2 ≤ r ^ 2 := by
      refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s)
        (f := fun x => (T x - T₀) ^ 2)
        (f' := fun x => 2 * (T x - T₀) * (energyBalance F a b Ai Aw Tc (T x) / C))
        (B := fun _ => r ^ 2) (B' := fun _ => 0)
        (fun x hx => (((h x hx.1).sub_const T₀).pow 2).continuousAt.continuousWithinAt)
        (fun x hx => ?_) ?_ (fun x => hasDerivAt_const x _) fun x hx hfx => ?_
      · refine (((h x hx.1).sub_const T₀).pow 2).hasDerivWithinAt.congr_deriv ?_
        ring
      · exact sq_le_sq' (neg_le_of_abs_le hr0.le) (le_of_abs_le hr0.le)
      · have hax : |T x - T₀| = r := by
          rw [← abs_of_pos hr]
          exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hfx
        rw [energyBalance_eq_of_close h0 (hax.trans_lt hr1),
          show 2 * (T x - T₀) * (b * (T₀ - T x) / C) = -(2 * b / C * (T x - T₀) ^ 2) by ring,
          hfx, neg_lt_zero]
        positivity
    have h1 := key ⟨hs, le_rfl⟩
    refine lt_of_le_of_lt ?_ hr1
    exact abs_le_of_sq_le_sq h1 hr.le
  have h1 := eq_of_hasDerivWithinAt_affine (p := T) (β := b * T₀ / C) (γ := b / C) (q := T₀)
    (by ring) (fun s (hs : 0 ≤ s) => by
      refine (h s hs).hasDerivWithinAt.congr_deriv ?_
      rw [energyBalance_eq_of_close h0 (hstay s hs)]
      ring) ht
  exact h1

/-- **Stability**: a solution that starts near an equilibrium away from `T_c` tends to it. -/
theorem tendsto_of_close (h : IsBudykoSolution C F a b Ai Aw Tc T) (hC : 0 < C) (hb : 0 < b)
    (h0 : energyBalance F a b Ai Aw Tc T₀ = 0) (hclose : |T 0 - T₀| < |T₀ - Tc|) :
    Tendsto T atTop (𝓝 T₀) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(b / C * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (div_pos hb hC))
  have h2 := (h1.const_mul (T 0 - T₀)).const_add T₀
  rw [mul_zero, add_zero] at h2
  exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht =>
    (h.eq_of_close hC hb h0 hclose ht).symm)

end IsBudykoSolution

/-- Such solutions exist. -/
theorem exists_isBudykoSolution (hC : 0 < C) (hb : 0 < b)
    (h0 : energyBalance F a b Ai Aw Tc T₀ = 0) {x : ℝ} (hx : |x - T₀| < |T₀ - Tc|) :
    ∃ T, IsBudykoSolution C F a b Ai Aw Tc T ∧ T 0 = x := by
  refine ⟨fun t => T₀ + (x - T₀) * Real.exp (-(b / C * t)), fun t ht => ?_, by simp⟩
  have h1 : |T₀ + (x - T₀) * Real.exp (-(b / C * t)) - T₀| < |T₀ - Tc| := by
    rw [add_sub_cancel_left, abs_mul, Real.abs_exp]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)) hx
    exact neg_nonpos.2 (mul_nonneg (div_pos hb hC).le ht)
  refine ((((hasDerivAt_id t).const_mul (b / C)).neg.exp.const_mul (x - T₀)).const_add
    T₀).congr_deriv ?_
  rw [energyBalance_eq_of_close h0 h1]
  simp only [id_eq, Pi.neg_apply]
  ring

end PhysicsMath.Astrophysics.RadiativeTransfer
