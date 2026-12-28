module

public import PhysicsMath.SoftMatter.LiquidCrystals.NematicTransition

/-!
# The order parameter of the nematic phase

The theory of Maier and Saupe at and above the critical coupling `J_c` of `NematicTransition.lean`:
an ordered state exists already at `J_c`, the order parameter of an ordered equilibrium state does
not become small, and yet the isotropic state stays a local minimum up to `J = 5`. These are the
signs of a transition of first order with supercooling.

## Physical assumptions
The free energy of Maier and Saupe, an input (see `MaierSaupe.lean`).

## Main results
- `exists_ordered_isMinimizer_criticalCoupling`: at `J_c` the isotropic state coexists with an
  ordered one
- `exists_order_gap`: the order parameter of an ordered equilibrium state is bounded below by a
  positive constant, uniformly in `J ≥ J_c`
- `nonneg_of_small_order`: for `J < 5` the isotropic state has a lower free energy than all states
  with a small order parameter
- `exists_small_order_neg`: for `J ≥ 5` it is not a local minimum

## Not covered
The value of the jump (numerically `0.429`), the uniaxiality of the ordered state, and the kinetics
of supercooling.

## References
- W. Maier, A. Saupe, *Eine einfache molekulare Theorie des nematischen kristallinflüssigen
  Zustandes*, Z. Naturforsch. A **13**, 564 (1958)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {J : ℝ} {ρ : Space3 → ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}

/-! ### The jump of the order parameter -/

/-- The smallest norm that a mean field with `Φ_J ≤ 0` can have for `J ≤ J₁ < 5`. -/
private theorem gap_le_sqrt {J₁ : ℝ} (hJ : 0 < J) (h : J ≤ J₁) (hB : IsOrderParameter B)
    (h0 : 0 < frobeniusSq B) (hl : landau J B ≤ 0) :
    min 1 (1 / (3 * J₁) - 1 / 15) ≤ √(frobeniusSq B) := by
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have h1 : 1 / (3 * J₁) ≤ 1 / (3 * J) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hl.not_gt (landau_pos_of_small hB h0 hlt.1.le (hlt.2.trans_le (by linarith)))

private theorem gap_pos {J₁ : ℝ} (hJ : 0 < J₁) (h : J₁ < 5) :
    0 < min 1 (1 / (3 * J₁) - 1 / 15) := by
  refine lt_min one_pos (sub_pos.2 ?_)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- **At the critical coupling an ordered state coexists with the isotropic one.** -/
theorem exists_ordered_isMinimizer_criticalCoupling :
    ∃ ρ, IsMinimizer criticalCoupling ρ ∧ orderMatrix ρ ≠ 0 := by
  set Jc := criticalCoupling with hJc
  have hc : 0 < Jc := criticalCoupling_pos
  have hc5 : Jc < 46 / 10 := criticalCoupling_lt
  set J₁ : ℝ := 48 / 10 with hJ₁
  set δ := min 1 (1 / (3 * J₁) - 1 / 15) with hδ
  have hδ0 : 0 < δ := gap_pos (by norm_num [hJ₁]) (by norm_num [hJ₁])
  set K := {B | IsOrderParameter B ∧ δ ^ 2 ≤ frobeniusSq B ∧ frobeniusSq B ≤ (3 * J₁) ^ 2}
    with hK
  -- a mean field with `Φ_J < 0` for `J` slightly above `J_c` lies in `K`
  have hneg : ∀ J, Jc < J → J ≤ J₁ → ∃ B ∈ K, landau J B < 0 := by
    intro J h1 h2
    have hJ : 0 < J := hc.trans h1
    have : ¬∀ B, IsOrderParameter B → 0 ≤ landau J B := fun h =>
      h1.not_ge (le_criticalCoupling hJ h)
    push Not at this
    obtain ⟨B, hB, hl⟩ := this
    have h0 : 0 < frobeniusSq B := by
      refine (frobeniusSq_nonneg B).lt_of_ne fun h => ?_
      rw [(frobeniusSq_eq_zero).1 h.symm, landau, logMoment_zero,
        (frobeniusSq_eq_zero).2 rfl, zero_div, sub_zero] at hl
      exact lt_irrefl 0 hl
    have hsq := sq_sqrt h0.le
    have hgap := gap_le_sqrt hJ h2 hB h0 hl.le
    refine ⟨B, ⟨hB, ?_, ?_⟩, hl⟩
    · rw [← hsq]
      exact pow_le_pow_left₀ hδ0.le hgap 2
    · have h3 : logMoment B ≤ √(frobeniusSq B) := by
        simpa [logMoment_zero] using logMoment_le_add B 0
      rw [landau, sub_neg, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * J)] at hl
      have h4 : frobeniusSq B < √(frobeniusSq B) * (3 * J₁) :=
        hl.trans_le (mul_le_mul h3 (by linarith) (by positivity) (sqrt_nonneg _))
      have h5 : √(frobeniusSq B) < 3 * J₁ := by
        refine lt_of_mul_lt_mul_left ?_ (sqrt_nonneg (frobeniusSq B))
        rwa [mul_self_sqrt h0.le]
      rw [← hsq]
      exact pow_le_pow_left₀ (sqrt_nonneg _) h5.le 2
  have hJ₁c : Jc < J₁ := by rw [hJ₁]; linarith
  obtain ⟨B₀, hB₀, -⟩ := hneg J₁ hJ₁c le_rfl
  obtain ⟨B, hB, hmin⟩ := (isCompact_orderParameters (δ ^ 2) ((3 * J₁) ^ 2)).exists_isMinOn
    ⟨B₀, hB₀⟩ (continuous_landau Jc).continuousOn
  -- its value at `J_c` is zero
  have hle : landau Jc B ≤ 0 := by
    have hlim : Filter.Tendsto
        (fun J => (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J)) (nhdsWithin Jc (Set.Ioi Jc))
        (nhds 0) := by
      have h : ContinuousAt (fun J => (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J)) Jc :=
        continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by positivity))
      have h1 := h.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hJ₁c] with J hJ
    obtain ⟨C, hC, hl⟩ := hneg J hJ.1 hJ.2.le
    have h1 : landau Jc B ≤ landau Jc C := hmin hC
    have h2 : frobeniusSq C / (3 * Jc) - frobeniusSq C / (3 * J)
        ≤ (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J) := by
      have h3 : 1 / (3 * J) ≤ 1 / (3 * Jc) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hJ.1])
      have h4 := mul_le_mul_of_nonneg_right hC.2.2 (sub_nonneg.2 h3)
      simpa only [mul_sub, mul_one_div] using h4
    simp only [landau] at h1 hl ⊢
    linarith
  have hglob : ∀ C, IsOrderParameter C → landau Jc B ≤ landau Jc C := fun C hC =>
    hle.trans (landau_criticalCoupling_nonneg hC)
  obtain ⟨hρ, -, hself⟩ := isMinimizer_boltzmann hc hB.1 hglob
  refine ⟨_, hρ, fun h0 => ?_⟩
  rw [h0, smul_zero] at hself
  have h1 := hB.2.1
  rw [hself, (frobeniusSq_eq_zero).2 rfl] at h1
  exact (pow_pos hδ0 2).not_ge h1

/-- **The order parameter jumps**: there is `c > 0` such that for every `J ≥ J_c` every equilibrium
state other than the isotropic one has `tr M² ≥ c`. -/
theorem exists_order_gap :
    ∃ c > 0, ∀ J, criticalCoupling ≤ J → ∀ ρ, IsMinimizer J ρ →
      ¬ρ =ᵐ[sphereMeasure 3] isotropic → c ≤ frobeniusSq (orderMatrix ρ) := by
  set Jc := criticalCoupling with hJc
  have hc : 0 < Jc := criticalCoupling_pos
  have hc5 : Jc < 46 / 10 := criticalCoupling_lt
  set J₁ : ℝ := 48 / 10 with hJ₁
  have hJ₁c : Jc < J₁ := by rw [hJ₁]; linarith
  set δ := min 1 (1 / (3 * J₁) - 1 / 15) with hδ
  have hδ0 : 0 < δ := gap_pos (by norm_num [hJ₁]) (by norm_num [hJ₁])
  obtain ⟨ρ₀, hρ₀, hM₀⟩ := exists_ordered_isMinimizer_criticalCoupling
  rw [← hJc] at hρ₀
  have hM₀pos : 0 < frobeniusSq (orderMatrix ρ₀) :=
    (frobeniusSq_nonneg _).lt_of_ne' fun h => hM₀ ((frobeniusSq_eq_zero).1 h)
  set c₁ := 4 * δ ^ 2 / (9 * J₁ ^ 2) with hc₁
  set c₂ := (1 - Jc / J₁) * frobeniusSq (orderMatrix ρ₀) with hc₂
  have h₂ : 0 < c₂ := mul_pos (sub_pos.2 ((div_lt_one (by norm_num [hJ₁])).2 hJ₁c)) hM₀pos
  refine ⟨min c₁ c₂, lt_min (by positivity) h₂, fun J hJ ρ h hiso => ?_⟩
  have hJ0 : 0 < J := hc.trans_le hJ
  rcases le_total J J₁ with hJle | hJle
  · -- close to `J_c` a mean field with `Φ_J ≤ 0` cannot be small
    refine (min_le_left _ _).trans ?_
    set B := (3 * J / 2) • orderMatrix ρ with hBdef
    have hB : IsOrderParameter B := (isOrderParameter_orderMatrix h.isDensity).smul _
    have h0 : 0 < frobeniusSq B := by
      refine (frobeniusSq_nonneg B).lt_of_ne fun h0 => hiso ?_
      refine h.ae_eq_isotropic_of_orderMatrix_eq_zero hJ0 ?_
      exact (smul_eq_zero.1 ((frobeniusSq_eq_zero).1 h0.symm)).resolve_left (by positivity)
    have hl : landau J B ≤ 0 := by
      rw [← (h.ae_eq_boltzmann hJ0).2.2, ← maierSaupe_isotropic J]
      exact h.le _ isOrientationDensity_isotropic
    have h1 := pow_le_pow_left₀ hδ0.le (gap_le_sqrt hJ0 hJle hB h0 hl) 2
    rw [sq_sqrt h0.le, hBdef, frobeniusSq_smul] at h1
    have h2 : (3 * J / 2) ^ 2 ≤ (3 * J₁ / 2) ^ 2 := by gcongr
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (frobeniusSq_nonneg _))
    have h4 : (3 * J₁ / 2) ^ 2 * frobeniusSq (orderMatrix ρ)
        = frobeniusSq (orderMatrix ρ) * (9 * J₁ ^ 2) / 4 := by ring
    rw [h4, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm] at h3
    rw [hc₁, div_le_iff₀ (by norm_num [hJ₁] : (0 : ℝ) < 9 * J₁ ^ 2)]
    exact h3
  · -- far from `J_c` the energy of the ordered state at `J_c` is already too low
    refine (min_le_right _ _).trans ?_
    have h1 := h.le _ hρ₀.isDensity
    rw [maierSaupe_eq_orderMatrix J h.isDensity,
      maierSaupe_eq_orderMatrix J hρ₀.isDensity] at h1
    have h2 : alignmentCost ρ₀ - 3 * Jc / 4 * frobeniusSq (orderMatrix ρ₀) ≤ 0 := by
      rw [← maierSaupe_eq_orderMatrix Jc hρ₀.isDensity, ← maierSaupe_isotropic Jc]
      exact hρ₀.le _ isOrientationDensity_isotropic
    have h3 := alignmentCost_nonneg h.isDensity
    have h4 : (J - Jc) * frobeniusSq (orderMatrix ρ₀) ≤ J * frobeniusSq (orderMatrix ρ) := by
      linarith
    have h5 : J * c₂ ≤ (J - Jc) * frobeniusSq (orderMatrix ρ₀) := by
      have h6 : J * (1 - Jc / J₁) ≤ J - Jc := by
        have h7 : Jc ≤ J * (Jc / J₁) := by
          rw [mul_div_assoc', le_div_iff₀ (by norm_num [hJ₁]), mul_comm J]
          exact mul_le_mul_of_nonneg_left hJle hc.le
        linarith
      rw [hc₂, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 hM₀pos.le
    exact le_of_mul_le_mul_left (h5.trans h4) hJ0

/-! ### Local stability of the isotropic state -/

/-- **The isotropic state is a local minimum for `J < 5`**: every state with a small order
parameter has at least its free energy, with equality only for the isotropic state. -/
theorem nonneg_of_small_order (hJ : 0 < J) (h5 : J < 5) :
    ∃ δ > 0, ∀ ρ, IsOrientationDensity ρ → frobeniusSq (orderMatrix ρ) < δ →
      maierSaupe J isotropic ≤ maierSaupe J ρ ∧
        (maierSaupe J ρ = maierSaupe J isotropic → ρ =ᵐ[sphereMeasure 3] isotropic) := by
  have hg := gap_pos hJ h5
  set g := min 1 (1 / (3 * J) - 1 / 15) with hgdef
  refine ⟨(g / (3 * J / 2)) ^ 2, by positivity, fun ρ hρ hsmall => ?_⟩
  rw [maierSaupe_isotropic]
  rcases eq_or_ne (orderMatrix ρ) 0 with h0 | h0
  · rw [maierSaupe_eq_orderMatrix J hρ, h0, (frobeniusSq_eq_zero).2 rfl, mul_zero, sub_zero]
    exact ⟨alignmentCost_nonneg hρ, ae_eq_isotropic_of_alignmentCost_eq_zero hρ⟩
  set B := (3 * J / 2) • orderMatrix ρ with hBdef
  have hB : IsOrderParameter B := (isOrderParameter_orderMatrix hρ).smul _
  have hpos : 0 < frobeniusSq B := by
    refine (frobeniusSq_nonneg B).lt_of_ne fun h => h0 ?_
    exact (smul_eq_zero.1 ((frobeniusSq_eq_zero).1 h.symm)).resolve_left (by positivity)
  have hs : √(frobeniusSq B) < g := by
    rw [sqrt_lt' hg, hBdef, frobeniusSq_smul]
    rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hsmall
    exact hsmall
  have hs' := lt_min_iff.1 hs
  have h := (landau_pos_of_small hB hpos hs'.1.le hs'.2).trans_le
    (landau_le_maierSaupe hJ.ne' hρ)
  exact ⟨h.le, fun heq => absurd heq h.ne'⟩

/-- A small order parameter costs little entropy and conversely: `tr M² ≤ 72 ∫ ρ log (4πρ)`. -/
theorem frobeniusSq_orderMatrix_le (h : IsOrientationDensity ρ) :
    frobeniusSq (orderMatrix ρ) ≤ 72 * alignmentCost ρ := by
  set I := ∫ n, |ρ n - isotropic n| ∂sphereMeasure 3 with hI
  have hentry : ∀ i j, |orderMatrix ρ i j| ≤ 2 * I := by
    intro i j
    have hu := isOrientationDensity_isotropic
    have hc : Continuous fun n : Space3 => n i * n j - if i = j then (1 : ℝ) / 3 else 0 := by
      fun_prop
    have h0 : orderMatrix isotropic i j = 0 := by rw [orderMatrix_isotropic, Matrix.zero_apply]
    have hsub : orderMatrix ρ i j = ∫ n, (ρ n - isotropic n)
        * (n i * n j - if i = j then 1 / 3 else 0) ∂sphereMeasure 3 := by
      simp only [sub_mul]
      rw [integral_sub (h.integrable_mul hc) (hu.integrable_mul hc)]
      change _ = orderMatrix ρ i j - orderMatrix isotropic i j
      rw [h0, sub_zero]
    rw [hsub, hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.integrable.sub hu.integrable).abs.const_mul 2) ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hsq : ∀ k, |n k| ≤ 1 := by
      intro k
      have h1 : n k ^ 2 ≤ 1 := by
        have h2 : ∑ l, n l ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
        exact h2 ▸ Finset.single_le_sum (f := fun l => n l ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
      exact abs_le_of_sq_le_sq (by rwa [one_pow]) zero_le_one
    have h2 : |n i * n j - if i = j then 1 / 3 else 0| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have h3 : |n i * n j| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hsq i) (hsq j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h4 : |if i = j then (1 : ℝ) / 3 else 0| ≤ 1 := by split_ifs <;> norm_num
      linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hI2 := sq_integral_abs_sub_isotropic_le h
  rw [← hI] at hI2
  have h1 : ∀ i j, orderMatrix ρ i j ^ 2 ≤ 8 * alignmentCost ρ := by
    intro i j
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    rw [sq_abs, mul_pow] at h2
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The isotropic state is not a local minimum for `J ≥ 5`**: there are states with an
arbitrarily small order parameter and a lower free energy. -/
theorem exists_small_order_neg (h5 : 5 ≤ J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ, IsOrientationDensity ρ ∧ frobeniusSq (orderMatrix ρ) < δ ∧
      maierSaupe J ρ < maierSaupe J isotropic := by
  have hJ : 0 < J := by linarith
  -- a small uniaxial mean field
  set a := min (1 / 2) (δ / 200) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha2 : a ≤ 1 / 2 := min_le_left _ _
  have had : a ≤ δ / 200 := min_le_right _ _
  set B := uniaxial a ![0, 0, 1] with hBdef
  have hB : IsOrderParameter B := isOrderParameter_uniaxial dotProduct_axis_self a
  have hneg : landau J B < 0 := by
    refine (landau_anti (by norm_num : (0 : ℝ) < 5) h5 B).trans_lt ?_
    rw [hBdef, landau_uniaxial _ dotProduct_axis_self, sub_neg]
    set y := a ^ 2 / 10 + a ^ 3 / 105 with hy
    have hy0 : 0 < y := by positivity
    have h1 : 1 + y ≤ uniaxialMoment a := by
      rw [hy, ← add_assoc]
      exact cubic_le_uniaxialMoment a
    have h2 : a ^ 2 / (2 * 5) < 1 - (1 + y)⁻¹ := by
      have h3 : 1 - (1 + y)⁻¹ = y / (1 + y) := by
        have : (1 + y) ≠ 0 := by positivity
        field_simp
        ring
      rw [h3, lt_div_iff₀ (by positivity)]
      have h4 : y / 10 < a / 105 := by
        have h5 : a ^ 2 ≤ a / 2 := by nlinarith
        have h6 : a ^ 3 ≤ a / 4 := by nlinarith
        rw [hy]
        linarith
      have h7 := mul_lt_mul_of_pos_left h4 (pow_pos ha0 2)
      have h8 : a ^ 2 * (a / 105) = a ^ 3 / 105 := by ring
      rw [hy] at h7 ⊢
      linarith
    exact h2.trans_le ((one_sub_inv_le_log_of_pos (by positivity)).trans
      (log_le_log (by positivity) h1))
  have hρ := isOrientationDensity_boltzmann B
  refine ⟨_, hρ, ?_, ?_⟩
  swap
  · rw [maierSaupe_isotropic]
    exact (maierSaupe_boltzmann_le hJ hB.trace_eq_zero).trans_lt hneg
  -- its order parameter is small since it costs little entropy
  have hs : √(frobeniusSq B) ≤ 2 * a := by
    rw [sqrt_le_iff, hBdef, frobeniusSq_uniaxial dotProduct_axis_self]
    exact ⟨by positivity, by nlinarith⟩
  have hcost : alignmentCost (boltzmann B) ≤ √(frobeniusSq B) := by
    have hpt : ∀ᵐ n ∂sphereMeasure 3, boltzmann B n * log (4 * π * boltzmann B n)
        ≤ boltzmann B n * √(frobeniusSq B) := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (boltzmann_pos B n).le
      have h1 : log (4 * π * boltzmann B n) = quadraticForm B n - logMoment B := by
        have hZ := momentIntegral_pos B
        rw [boltzmann, logMoment, mul_div_assoc', log_div (by positivity) hZ.ne',
          log_mul (by positivity) (exp_ne_zero _), log_exp, log_div hZ.ne' (by positivity)]
        ring
      rw [h1]
      linarith [(le_abs_self _).trans (abs_quadraticForm_le B hn),
        logMoment_nonneg hB.trace_eq_zero]
    have h := integral_mono_ae hρ.integrable_alignmentCost (hρ.integrable.mul_const _) hpt
    rwa [integral_mul_const, hρ.integral_eq_one, one_mul] at h
  have h := frobeniusSq_orderMatrix_le hρ
  linarith

end PhysicsMath.SoftMatter.LiquidCrystals
