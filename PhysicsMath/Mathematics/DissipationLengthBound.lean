module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.FiniteExceptions

/-!
# The bound of Kohn and Otto

Let `E` and `L` be positive and continuous on `[0, T]`, differentiable except at finitely many
points, with `L'² ≤ κ (−E')` (the length `L` changes only as far as the energy `E` is dissipated)
and `E L ≥ 1` (an interpolation inequality). Then `∫₀^T E² ≥ κ^{-2/3} T^{1/3}/8`
for `T ≥ L(0)³/κ`: in the mean over time the energy does not fall faster than `T^{-1/3}`. Pure
analysis; no physical assumption is used.

## Main results
- `integral_sq_ge_of_dissipation`

## References
- R. V. Kohn, F. Otto, *Upper bounds on coarsening rates*, Commun. Math. Phys. 229, 375 (2002)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

private theorem hasDerivAt_integral_sq {E : ℝ → ℝ} {T t : ℝ} (hEc : ContinuousOn E (Icc 0 T))
    (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, E s ^ 2) (E t ^ 2) t := by
  have hat : ∀ s ∈ Ioo 0 T, ContinuousAt (fun s => E s ^ 2) s := fun s hs =>
    (hEc.pow 2).continuousAt (Icc_mem_nhds hs.1 hs.2)
  refine integral_hasDerivAt_right ?_
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hat t ht) (hat t ht)
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht.1.le]
  exact (hEc.pow 2).mono (Icc_subset_Icc_right ht.2.le)

private theorem continuousOn_integral_sq {E : ℝ → ℝ} {T : ℝ} (hT0 : 0 ≤ T)
    (hEc : ContinuousOn E (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, E s ^ 2) (Icc 0 T) := by
  have hint : IntegrableOn (fun s => E s ^ 2) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT0]
    exact (hEc.pow 2).integrableOn_Icc
  have := continuousOn_primitive_interval (a := 0) (b := T) hint
  rwa [uIcc_of_le hT0] at this

/-- The length has moved by at most `√(κ (∫₀^t E²)/E(t))`. -/
private theorem sq_length_sub_le {E L E' L' : ℝ → ℝ} {S : Set ℝ} {κ t : ℝ} (hS : S.Finite)
    (hκ : 0 < κ) (ht : 0 < t) (hEc : ContinuousOn E (Icc 0 t)) (hLc : ContinuousOn L (Icc 0 t))
    (hE : ∀ s ∈ Ioo 0 t, s ∉ S → HasDerivAt E (E' s) s)
    (hL : ∀ s ∈ Ioo 0 t, s ∉ S → HasDerivAt L (L' s) s)
    (hdiss : ∀ s ∈ Ioo 0 t, s ∉ S → L' s ^ 2 ≤ κ * -E' s)
    (hEpos : ∀ s ∈ Icc 0 t, 0 < E s) :
    (L t - L 0) ^ 2 ≤ κ * (∫ s in (0 : ℝ)..t, E s ^ 2) / E t := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hEt := hEpos t ⟨ht.le, le_rfl⟩
  have hE'0 : ∀ s ∈ Ioo 0 t, s ∉ S → E' s ≤ 0 := fun s hs hsS => by
    have h := (sq_nonneg (L' s)).trans (hdiss s hs hsS)
    exact neg_nonneg.1 (nonneg_of_mul_nonneg_right h hκ)
  set h : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, E s ^ 2 with hh
  have hhc : ContinuousOn h (Icc 0 t) := continuousOn_integral_sq ht.le hEc
  have hhd : ∀ s ∈ Ioo 0 t, HasDerivAt h (E s ^ 2) s := fun s hs => hasDerivAt_integral_sq hEc hs
  change (L t - L 0) ^ 2 ≤ κ * h t / E t
  have hht : 0 < h t := by
    refine intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) ht
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.le]
      exact hEc.pow 2
    · exact pow_pos (hEpos s (Ioo_subset_Icc_self hs)) 2
  have hbound : ∀ l : ℝ, 0 < l → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      σ * (L t - L 0) ≤ l * κ / 2 / E t + h t / (2 * l) := by
    intro l hl σ hσ
    have hmono : AntitoneOn (fun s => σ * L s - l * κ / 2 * (E s)⁻¹ - (2 * l)⁻¹ * h s)
        (Icc 0 t) := by
      refine antitoneOn_of_hasDerivAt_nonpos_off_finite hS
        (f' := fun s => σ * L' s - l * κ / 2 * (-E' s / E s ^ 2) - (2 * l)⁻¹ * E s ^ 2) ?_
        (fun s hs hsS => ?_) fun s hs hsS => ?_
      · exact ((continuousOn_const.mul hLc).sub
          (continuousOn_const.mul (hEc.inv₀ fun s hs => (hEpos s hs).ne'))).sub
          (continuousOn_const.mul hhc)
      · have hsT := hs
        have hEs := (hEpos s (Ioo_subset_Icc_self hsT)).ne'
        exact (((hL s hsT hsS).const_mul σ).sub (((hE s hsT hsS).inv hEs).const_mul _)).sub
          ((hhd s hsT).const_mul _)
      · have hsT := hs
        have hEs := hEpos s (Ioo_subset_Icc_self hsT)
        have hd := hdiss s hsT hsS
        have hE's := hE'0 s hsT hsS
        set a := l * κ * (-E' s / E s ^ 2) with ha
        set b := E s ^ 2 / l with hb
        have hab : L' s ^ 2 ≤ a * b := by
          refine hd.trans_eq ?_
          rw [ha, hb]
          have := hEs.ne'
          field_simp
        have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hl.le hκ.le)
          (div_nonneg (neg_nonneg.2 hE's) (sq_nonneg _))
        have hb0 : 0 ≤ b := div_nonneg (sq_nonneg _) hl.le
        have hsq : (σ * L' s) ^ 2 = L' s ^ 2 := by
          rcases hσ with rfl | rfl <;> ring
        have hmean : σ * L' s ≤ (a + b) / 2 := by
          refine (abs_le_of_sq_le_sq' ?_ (div_nonneg (add_nonneg ha0 hb0) two_pos.le)).2
          rw [hsq]
          nlinarith [sq_nonneg (a - b)]
        have e1 : l * κ / 2 * (-E' s / E s ^ 2) = a / 2 := by rw [ha]; ring
        have e2 : (2 * l)⁻¹ * E s ^ 2 = b / 2 := by rw [hb]; ring
        rw [e1, e2]
        linarith
    have := hmono h0 ⟨ht.le, le_rfl⟩ ht.le
    have hh0 : h 0 = 0 := integral_same
    simp only [hh0, mul_zero, sub_zero] at this
    have hσ0 : σ * L 0 - l * κ / 2 * (E 0)⁻¹ ≤ σ * L 0 :=
      sub_le_self _ (mul_nonneg (div_nonneg (mul_nonneg hl.le hκ.le) two_pos.le)
        (inv_nonneg.2 (hEpos 0 h0).le))
    have e1 : l * κ / 2 / E t = l * κ / 2 * (E t)⁻¹ := div_eq_mul_inv _ _
    have e2 : h t / (2 * l) = (2 * l)⁻¹ * h t := by rw [div_eq_inv_mul]
    rw [e1, e2, mul_sub]
    linarith
  set l := Real.sqrt (h t * E t / κ) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos (mul_pos hht hEt) hκ)
  have hl2 : l ^ 2 = h t * E t / κ := Real.sq_sqrt (div_pos (mul_pos hht hEt) hκ).le
  have hsum : l * κ / 2 / E t + h t / (2 * l) = l * κ / E t := by
    have hht' : h t = l ^ 2 * κ / E t := by
      rw [hl2]
      field_simp
    rw [hht']
    field_simp
    ring
  have habs : |L t - L 0| ≤ l * κ / E t := by
    rw [← hsum, abs_le']
    constructor
    · simpa using hbound l hl0 1 (Or.inl rfl)
    · simpa using hbound l hl0 (-1) (Or.inr rfl)
  have := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at this
  refine this.trans_eq ?_
  rw [div_pow, mul_pow, hl2]
  field_simp

/-- The lower bound of Kohn and Otto for the time average of the squared energy. -/
theorem integral_sq_ge_of_dissipation {E L E' L' : ℝ → ℝ} {S : Set ℝ} {κ T : ℝ} (hS : S.Finite)
    (hκ : 0 < κ) (hT0 : 0 ≤ T) (hEc : ContinuousOn E (Icc 0 T)) (hLc : ContinuousOn L (Icc 0 T))
    (hE : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt E (E' t) t)
    (hL : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt L (L' t) t)
    (hdiss : ∀ t ∈ Ioo 0 T, t ∉ S → L' t ^ 2 ≤ κ * -E' t)
    (hEpos : ∀ t ∈ Icc 0 T, 0 < E t) (hEL : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hT : L 0 ^ 3 / κ ≤ T) :
    κ ^ (-(2 / 3) : ℝ) * T ^ (1 / 3 : ℝ) / 8 ≤ ∫ t in (0 : ℝ)..T, E t ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hL0 : 0 < L 0 := pos_of_mul_pos_right (one_pos.trans_le (hEL 0 h0)) (hEpos 0 h0).le
  have hTpos : 0 < T := (div_pos (pow_pos hL0 3) hκ).trans_le hT
  have hTm : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have hE'0 : ∀ t ∈ Ioo 0 T, t ∉ S → E' t ≤ 0 := fun t ht htS => by
    have h := (sq_nonneg (L' t)).trans (hdiss t ht htS)
    exact neg_nonneg.1 (nonneg_of_mul_nonneg_right h hκ)
  have hanti : AntitoneOn E (Icc 0 T) :=
    antitoneOn_of_hasDerivAt_nonpos_off_finite hS hEc hE hE'0
  -- the integral of `E²` as a function of the time
  set h : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, E s ^ 2 with hh
  have hhc : ContinuousOn h (Icc 0 T) := continuousOn_integral_sq hT0 hEc
  have hhd : ∀ t ∈ Ioo 0 T, HasDerivAt h (E t ^ 2) t := fun t ht => hasDerivAt_integral_sq hEc ht
  have hhnonneg : ∀ t ∈ Icc 0 T, 0 ≤ h t := fun t ht =>
    integral_nonneg ht.1 fun s _ => sq_nonneg _
  -- the length has moved by at most `√(κ h/E)`
  have hlen : ∀ t ∈ Ioo 0 T, (L t - L 0) ^ 2 ≤ κ * h t / E t := fun t ht => by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    exact sq_length_sub_le hS hκ ht.1 (hEc.mono hsub) (hLc.mono hsub)
      (fun s hs => hE s (hsub' hs)) (fun s hs => hL s (hsub' hs))
      (fun s hs => hdiss s (hsub' hs)) fun s hs => hEpos s (hsub hs)
  -- two regimes of the energy
  set c := 1 / (2 * L 0) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / (4 * L 0 ^ 2) := by
    rw [hc]
    ring
  have hsmall : ∀ t ∈ Ioo 0 T, E t ≤ c → 3 / (16 * κ ^ 2) ≤ 3 * h t ^ 2 * E t ^ 2 := by
    intro t ht hEt
    have htI := Ioo_subset_Icc_self ht
    have hE0 := hEpos t htI
    have h1 : L 0 ≤ 1 / (2 * E t) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L 0)).1 hEt
      linarith
    have h2 : 1 / E t ≤ L t := by
      rw [div_le_iff₀ hE0, mul_comm]
      exact hEL t htI
    have h3 : 1 / (2 * E t) ≤ L t - L 0 := by
      have : 1 / E t = 1 / (2 * E t) + 1 / (2 * E t) := by
        field_simp
        ring
      linarith
    have h4 := (pow_le_pow_left₀ (by positivity) h3 2).trans (hlen t ht)
    have h5 : 1 ≤ 4 * κ * h t * E t := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * E t ^ 2)
      have e1 : 4 * E t ^ 2 * (1 / (2 * E t)) ^ 2 = 1 := by
        field_simp
        ring
      have e2 : 4 * E t ^ 2 * (κ * h t / E t) = 4 * κ * h t * E t := by
        field_simp
      rwa [e1, e2] at this
    have h6 := one_le_pow₀ h5 (n := 2)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hgoal : T / (512 * κ ^ 2) ≤ h T ^ 3 := by
    -- `τ`, the last time at which the energy is at least `c = 1/(2 L 0)`
    have hcE : c ≤ E 0 := by
      have h1 : 1 / L 0 ≤ E 0 := by
        rw [div_le_iff₀ hL0]
        exact hEL 0 h0
      exact (one_div_le_one_div_of_le hL0 (by linarith)).trans h1
    obtain ⟨τ, ⟨hτ, hcτ⟩, hmax⟩ : ∃ τ, IsGreatest (Icc 0 T ∩ E ⁻¹' Ici c) τ :=
      (isCompact_Icc.of_isClosed_subset (hEc.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici) inter_subset_left).exists_isGreatest ⟨0, h0, hcE⟩
    have hbefore : ∀ t ∈ Ioo 0 τ, c ≤ E t := fun t ht =>
      hcτ.trans (hanti ⟨ht.1.le, ht.2.le.trans hτ.2⟩ hτ ht.2.le)
    have hafter : ∀ t ∈ Ioo τ T, E t ≤ c := fun t ht => by
      by_contra hlt
      exact ht.1.not_ge (hmax ⟨⟨hτ.1.trans ht.1.le, ht.2.le⟩, (not_le.1 hlt).le⟩)
    have hτsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hTsub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ.1
    have h1 : τ * c ^ 2 ≤ h τ := by
      have hmono : MonotoneOn (fun t => h t - t * c ^ 2) (Icc 0 τ) := by
        refine monotoneOn_of_hasDerivAt_nonneg_off_finite (f' := fun t => E t ^ 2 - 1 * c ^ 2)
          finite_empty ((hhc.mono hτsub).sub (continuousOn_id.mul continuousOn_const))
          (fun t ht _ => (hhd t ⟨ht.1, ht.2.trans_le hτ.2⟩).sub ((hasDerivAt_id t).mul_const _))
          fun t ht _ => ?_
        have := pow_le_pow_left₀ hc0.le (hbefore t ht) 2
        linarith
      have := hmono ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
      have hh0 : h 0 = 0 := integral_same
      simp only [hh0, zero_mul, sub_zero] at this
      linarith
    have h2 : h τ ^ 3 + 3 / (16 * κ ^ 2) * (T - τ) ≤ h T ^ 3 := by
      have hmono : MonotoneOn (fun t => h t ^ 3 - 3 / (16 * κ ^ 2) * t) (Icc τ T) := by
        refine monotoneOn_of_hasDerivAt_nonneg_off_finite
          (f' := fun t => (3 : ℕ) * h t ^ (3 - 1) * E t ^ 2 - 3 / (16 * κ ^ 2) * 1)
          finite_empty (((hhc.mono hTsub).pow 3).sub (continuousOn_const.mul continuousOn_id))
          (fun t ht _ => ((hhd t ⟨hτ.1.trans_lt ht.1, ht.2⟩).pow 3).sub
            ((hasDerivAt_id t).const_mul _)) fun t ht _ => ?_
        have := hsmall t ⟨hτ.1.trans_lt ht.1, ht.2⟩ (hafter t ht)
        norm_num
        linarith
      have := hmono ⟨le_rfl, hτ.2⟩ ⟨hτ.2, le_rfl⟩ hτ.2
      simp only at this
      linarith
    have hττ : 0 ≤ h τ := hhnonneg τ hτ
    rcases le_or_gt (T / 2) τ with hhalf | hhalf
    · have hhT : h τ ≤ h T := by
        have := pow_nonneg hττ 3
        refine le_of_pow_le_pow_left₀ three_ne_zero (hhnonneg T hTm) (le_trans ?_ h2)
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 hτ.2))
      have h3 : T / (8 * L 0 ^ 2) ≤ h T := by
        refine le_trans ?_ (h1.trans hhT)
        have := mul_le_mul_of_nonneg_right hhalf (sq_nonneg c)
        refine le_trans (le_of_eq ?_) this
        rw [hc2]
        ring
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h3 3)
      have h4 : L 0 ^ 3 ≤ κ * T := by
        rw [mul_comm]
        exact (div_le_iff₀ hκ).1 hT
      have h5 := pow_le_pow_left₀ (pow_nonneg hL0.le 3) h4 2
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 512 * T)
      nlinarith
    · have h3 : T / (512 * κ ^ 2) ≤ 3 / (16 * κ ^ 2) * (T - τ) := by
        have h4 : 3 / (16 * κ ^ 2) * (T / 2) ≤ 3 / (16 * κ ^ 2) * (T - τ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        refine le_trans ?_ h4
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hTpos.le (sq_nonneg κ)]
      have := pow_nonneg hττ 3
      linarith
  have hT3 : (κ ^ (-(2 / 3) : ℝ) * T ^ (1 / 3 : ℝ) / 8) ^ 3 = T / (512 * κ ^ 2) := by
    have e1 : (κ ^ (-(2 / 3) : ℝ)) ^ 3 = (κ ^ 2)⁻¹ := by
      rw [← Real.rpow_mul_natCast hκ.le, ← Real.rpow_natCast κ 2, ← Real.rpow_neg hκ.le]
      norm_num
    have e2 : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
      rw [← Real.rpow_mul_natCast hT0]
      norm_num
    rw [div_pow, mul_pow, e1, e2]
    ring
  exact le_of_pow_le_pow_left₀ three_ne_zero (hhnonneg T hTm) (hT3.trans_le hgoal)

end PhysicsMath.Mathematics
