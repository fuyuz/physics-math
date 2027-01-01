module

public import PhysicsMath.SoftMatter.Polymers.Melting

/-!
# The order of the melting transition of DNA

In the model of Poland and Scheraga (`Melting.lean`) the fraction of bound pairs is
`θ = w G'(w)`. Above the critical weight it is `φ(x)/(x φ'(x))` with `x = e^{-G}`. If
`φ(1) < ∞`, so that `w_c > 0`, then as `w → w_c` it tends to a positive number exactly if
`∑ n q(n) < ∞`: the order of the transition is decided by the weights of long loops. For
`q n = σ (n-1)^{-c}` there is no transition for `c ≤ 1`, a continuous one for `1 < c ≤ 2` and one
of first order for `c > 2` (Kafri, Mukamel and Peliti).

## Physical assumptions
Those of `Melting.lean`.

## Main definitions
- `boundFraction`: `θ = w G'(w)`
- `powerLoopWeight`: `q 1 = 1`, `q n = σ (n-1)^{-c}`

## Main results
- `hasDerivAt_dnaFreeEnergy`, `boundFraction_eq`: `G` is differentiable above `w_c` and
  `θ = φ(x)/(x φ'(x))`
- `boundFraction_eq_zero`: `θ = 0` below `w_c`
- `tendsto_boundFraction_of_summable_mul`, `tendsto_boundFraction_of_not_summable_mul`: **the
  order of the transition**
- `powerLoopWeight_no_transition`, `powerLoopWeight_continuous`, `powerLoopWeight_first_order`

## Not covered
The value of the loop exponent of a real chain and the dynamics of melting.

## References
- D. Poland, H. A. Scheraga, *Phase transitions in one dimension and the helix–coil transition in
  polyamino acids*, J. Chem. Phys. **45**, 1456 (1966)
- M. E. Fisher, *Effect of excluded volume on phase transitions in biopolymers*, J. Chem. Phys.
  **45**, 1469 (1966)
- Y. Kafri, D. Mukamel, L. Peliti, *Why is the DNA denaturation transition first order?*, Phys.
  Rev. Lett. **85**, 4988 (2000)
-/

@[expose] public section

open Real Filter Set Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

/-- The fraction of bound pairs `θ = w G'(w) = ∂G/∂(log w)`. -/
noncomputable def boundFraction (q : ℕ → ℝ) (w : ℝ) : ℝ := w * deriv (dnaFreeEnergy q) w

variable {q : ℕ → ℝ} {w x : ℝ}

/-! ### The fraction of bound pairs -/

private theorem criticalWeight_nonneg (hq : IsLoopWeight q) : 0 ≤ criticalWeight q :=
  inv_nonneg.2 (tsum_nonneg fun _ => hq.nonneg _)

/-- The solution `x = e^{-G}` of `w φ(x) = 1`. -/
private theorem fugacity_spec (hq : IsLoopWeight q) (h : criticalWeight q < w) :
    exp (-dnaFreeEnergy q w) ∈ Ioo (0 : ℝ) 1
      ∧ w * loopSum q (exp (-dnaFreeEnergy q w)) = 1 := by
  have hw := (criticalWeight_nonneg hq).trans_lt h
  obtain ⟨h1, h2⟩ := dnaFreeEnergy_spec hq hw h
  exact ⟨⟨exp_pos _, exp_lt_one_iff.2 (neg_neg_of_pos h1)⟩, h2⟩

/-- `x(w) = e^{-G(w)}` is large where `w φ(y) < 1` and small where `w φ(y) > 1`. -/
private theorem lt_fugacity (hq : IsLoopWeight q) (h : criticalWeight q < w) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1) :
    (w * loopSum q y < 1 → y < exp (-dnaFreeEnergy q w))
      ∧ (1 < w * loopSum q y → exp (-dnaFreeEnergy q w) < y) := by
  have hw := (criticalWeight_nonneg hq).trans_lt h
  obtain ⟨hx, hxw⟩ := fugacity_spec hq h
  have hx' : exp (-dnaFreeEnergy q w) ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [← hxw] at h1
    exact ((strictMonoOn_loopSum hq).lt_iff_lt hy hx').1 (lt_of_mul_lt_mul_left h1 hw.le)
  · rw [← hxw] at h1
    exact ((strictMonoOn_loopSum hq).lt_iff_lt hx' hy).1 (lt_of_mul_lt_mul_left h1 hw.le)

private theorem continuousAt_fugacity (hq : IsLoopWeight q) (h : criticalWeight q < w) :
    ContinuousAt (fun v => exp (-dnaFreeEnergy q v)) w := by
  have hw := (criticalWeight_nonneg hq).trans_lt h
  obtain ⟨hx, hxw⟩ := fugacity_spec hq h
  set x := exp (-dnaFreeEnergy q w) with hxdef
  have hlt : ∀ a ∈ Ico (0 : ℝ) 1, a < x → w * loopSum q a < 1 := fun a ha hax =>
    hxw ▸ mul_lt_mul_of_pos_left (strictMonoOn_loopSum hq ha (Ioo_subset_Ico_self hx) hax) hw
  have hgt : ∀ b ∈ Ico (0 : ℝ) 1, x < b → 1 < w * loopSum q b := fun b hb hxb =>
    hxw ▸ mul_lt_mul_of_pos_left (strictMonoOn_loopSum hq (Ioo_subset_Ico_self hx) hb hxb) hw
  have hc : ∀ y : ℝ, Tendsto (fun v : ℝ => v * loopSum q y) (𝓝 w) (𝓝 (w * loopSum q y)) :=
    fun y => tendsto_id.mul_const _
  have hev : ∀ᶠ v in 𝓝 w, criticalWeight q < v := eventually_gt_nhds h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ha' : max a 0 ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _, max_lt (ha.trans hx.2) one_pos⟩
    filter_upwards [(hc (max a 0)).eventually_lt_const (hlt _ ha' (max_lt ha hx.1)), hev]
      with v hv hvc
    exact (le_max_left a 0).trans_lt ((lt_fugacity hq hvc ha').1 hv)
  · obtain ⟨b', hxb, hb'⟩ := exists_between (lt_min hb hx.2)
    have hb'' : b' ∈ Ico (0 : ℝ) 1 := ⟨(hx.1.trans hxb).le, hb'.trans_le (min_le_right _ _)⟩
    filter_upwards [(hc b').eventually_const_lt (hgt _ hb'' hxb), hev] with v hv hvc
    exact ((lt_fugacity hq hvc hb'').2 hv).trans (hb'.trans_le (min_le_left _ _))

/-- `x φ'(x) = ∑ n q(n) x^n`. -/
private noncomputable def loopMoment (q : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℕ) * q (n + 1) * x ^ (n + 1)

private theorem summable_loopMoment (hq : IsLoopWeight q) (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n : ℕ => (n + 1 : ℕ) * q (n + 1) * x ^ (n + 1) :=
  (summable_nat_add_iff 1).2 (summable_nat_mul_powerSeries hq.nonneg
    (fun _ => summable_loop hq) h0 h1)

private theorem loopMoment_pos (hq : IsLoopWeight q) (h0 : 0 < x) (h1 : x < 1) :
    0 < loopMoment q x :=
  (summable_loopMoment hq h0.le h1).tsum_pos
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq.nonneg _)) (pow_nonneg h0.le _)) 0
    (by simpa using mul_pos hq.one_pos h0)

/-- `φ'(x) = (∑ n q(n) x^n)/x`. -/
theorem hasDerivAt_loopSum (hq : IsLoopWeight q) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (loopSum q) ((∑' n : ℕ, (n + 1 : ℕ) * q (n + 1) * x ^ (n + 1)) / x) x := by
  have hs : ∀ y : ℝ, 0 ≤ y → y < 1 → Summable fun n => q n * y ^ n := fun y => summable_loop hq
  have h := hasDerivAt_powerSeries hq.nonneg hs h0 h1
  have h2 : loopSum q =ᶠ[𝓝 x] fun y => (∑' n, q n * y ^ n) - q 0 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    rw [(hs y hy.1.le hy.2).tsum_eq_zero_add, pow_zero, mul_one, loopSum, add_sub_cancel_left]
  refine ((h.sub_const (q 0)).congr_of_eventuallyEq h2).congr_deriv ?_
  congr 1
  have h3 := (summable_nat_mul_powerSeries hq.nonneg hs h0.le h1).tsum_eq_zero_add
  rw [h3, Nat.cast_zero, zero_mul, zero_mul, zero_add]

private theorem hasDerivAt_dnaFreeEnergy_aux (hq : IsLoopWeight q) (h : criticalWeight q < w) :
    HasDerivAt (dnaFreeEnergy q)
      (loopSum q (exp (-dnaFreeEnergy q w))
        / (w * loopMoment q (exp (-dnaFreeEnergy q w)))) w := by
  have hw := (criticalWeight_nonneg hq).trans_lt h
  obtain ⟨hx, hxw⟩ := fugacity_spec hq h
  set x := exp (-dnaFreeEnergy q w) with hxdef
  have hφ : loopSum q x ≠ 0 := right_ne_zero_of_mul (hxw ▸ one_ne_zero)
  have hM := (loopMoment_pos hq hx.1 hx.2).ne'
  -- `x(w)` is the inverse of `1/φ`
  have hg : HasDerivAt (fun y => (loopSum q y)⁻¹)
      (-(loopMoment q x / x) / loopSum q x ^ 2) x :=
    (hasDerivAt_loopSum hq hx.1 hx.2).inv hφ
  have hinv : ∀ᶠ v in 𝓝 w, (loopSum q (exp (-dnaFreeEnergy q v)))⁻¹ = v := by
    filter_upwards [eventually_gt_nhds h] with v hv
    exact inv_eq_of_mul_eq_one_left (fugacity_spec hq hv).2
  have hd : HasDerivAt (fun v => exp (-dnaFreeEnergy q v))
      (-(loopMoment q x / x) / loopSum q x ^ 2)⁻¹ w :=
    HasDerivAt.of_local_left_inverse (f := fun y => (loopSum q y)⁻¹)
      (continuousAt_fugacity hq h) hg
      (div_ne_zero (neg_ne_zero.2 (div_ne_zero hM hx.1.ne')) (pow_ne_zero 2 hφ)) hinv
  have hG : dnaFreeEnergy q = fun v => -log (exp (-dnaFreeEnergy q v)) := by
    funext v
    rw [log_exp, neg_neg]
  rw [hG]
  refine (hd.log hx.1.ne').neg.congr_deriv ?_
  rw [← hxdef]
  have h1 : w = (loopSum q x)⁻¹ := (inv_eq_of_mul_eq_one_left hxw).symm
  rw [h1]
  field_simp [hx.1.ne']

/-- **The free energy is differentiable above the critical weight.** -/
theorem hasDerivAt_dnaFreeEnergy (hq : IsLoopWeight q) (h : criticalWeight q < w) :
    HasDerivAt (dnaFreeEnergy q) (deriv (dnaFreeEnergy q) w) w :=
  (hasDerivAt_dnaFreeEnergy_aux hq h).differentiableAt.hasDerivAt

/-- **The fraction of bound pairs** is `θ = φ(x)/(x φ'(x))` with `x = e^{-G}`, where
`x φ'(x) = ∑ n q(n) x^n`. -/
theorem boundFraction_eq (hq : IsLoopWeight q) (h : criticalWeight q < w) :
    boundFraction q w = loopSum q (exp (-dnaFreeEnergy q w))
      / ∑' n : ℕ, (n + 1 : ℕ) * q (n + 1) * exp (-dnaFreeEnergy q w) ^ (n + 1) := by
  have hw := (criticalWeight_nonneg hq).trans_lt h
  rw [boundFraction, (hasDerivAt_dnaFreeEnergy_aux hq h).deriv, ← mul_div_assoc,
    mul_div_mul_left _ _ hw.ne', loopMoment]

/-- Below the critical weight no pair in a thermodynamic number is bound. -/
theorem boundFraction_eq_zero (hq : IsLoopWeight q) (hw : 0 < w) (h : w < criticalWeight q) :
    boundFraction q w = 0 := by
  have h0 : dnaFreeEnergy q =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hw h] with v hv
    exact dnaFreeEnergy_eq_zero hq hv.1 hv.2.le
  rw [boundFraction, h0.deriv_eq, deriv_const, mul_zero]

/-! ### The order of the transition -/

private theorem tendsto_fugacity (hq : IsLoopWeight q) (hs : Summable fun n => q (n + 1)) :
    Tendsto (fun w => exp (-dnaFreeEnergy q w)) (𝓝[>] criticalWeight q) (𝓝[<] 1) := by
  have hev : ∀ᶠ v in 𝓝[>] criticalWeight q, criticalWeight q < v := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun v hv => (fugacity_spec hq hv).1.2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  swap
  · exact hev.mono fun v hv => (fugacity_spec hq hv).1.2.trans hb
  have ha' : max a 0 ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _, max_lt ha one_pos⟩
  have hlt : criticalWeight q * loopSum q (max a 0) < 1 := by
    have h1 : loopSum q (max a 0) < ∑' n, q (n + 1) := by
      refine Summable.tsum_lt_tsum (i := 0) (fun n => ?_) ?_ (summable_loopSum hq ha'.1 ha'.2) hs
      · exact mul_le_of_le_one_right (hq.nonneg _) (pow_le_one₀ ha'.1 ha'.2.le)
      · simpa using mul_lt_of_lt_one_right hq.one_pos ha'.2
    rw [criticalWeight, inv_mul_lt_iff₀ (tsum_shift_pos hq hs), mul_one]
    exact h1
  have hc : Tendsto (fun v : ℝ => v * loopSum q (max a 0)) (𝓝[>] criticalWeight q)
      (𝓝 (criticalWeight q * loopSum q (max a 0))) :=
    (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually_lt_const hlt, hev] with v hv hvc
  exact (le_max_left a 0).trans_lt ((lt_fugacity hq hvc ha').1 hv)

private theorem tendsto_loopSum_one (hq : IsLoopWeight q) (hs : Summable fun n => q (n + 1)) :
    Tendsto (loopSum q) (𝓝[<] 1) (𝓝 (∑' n, q (n + 1))) := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hid.mul (tendsto_powerSeries_one (fun n => hq.nonneg (n + 1)) hs)
  rw [one_mul] at h
  exact h.congr fun y => (loopSum_eq_mul q y).symm

private theorem loopMoment_eq_mul (q : ℕ → ℝ) (x : ℝ) :
    loopMoment q x = x * ∑' n : ℕ, ((n + 1 : ℕ) * q (n + 1)) * x ^ n := by
  rw [loopMoment, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [pow_succ]; ring

/-- **A transition of first order**: if `∑ n q(n) < ∞`, the fraction of bound pairs tends to
`φ(1)/∑ n q(n) > 0` as `w → w_c⁺`, while it vanishes below `w_c`. -/
theorem tendsto_boundFraction_of_summable_mul (hq : IsLoopWeight q)
    (hs : Summable fun n : ℕ => (n + 1 : ℕ) * q (n + 1)) :
    Tendsto (boundFraction q) (𝓝[>] criticalWeight q)
        (𝓝 ((∑' n, q (n + 1)) / ∑' n : ℕ, (n + 1 : ℕ) * q (n + 1)))
      ∧ 0 < (∑' n, q (n + 1)) / ∑' n : ℕ, (n + 1 : ℕ) * q (n + 1) := by
  have h0 : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * q (n + 1) := fun n =>
    mul_nonneg (Nat.cast_nonneg _) (hq.nonneg _)
  have hs0 : Summable fun n => q (n + 1) :=
    Summable.of_nonneg_of_le (fun n => hq.nonneg _)
      (fun n => le_mul_of_one_le_left (hq.nonneg _) (by exact_mod_cast n.succ_pos)) hs
  have hM : 0 < ∑' n : ℕ, (n + 1 : ℕ) * q (n + 1) :=
    hs.tsum_pos h0 0 (by simpa using hq.one_pos)
  refine ⟨?_, div_pos (tsum_shift_pos hq hs0) hM⟩
  have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := hid.mul (tendsto_powerSeries_one h0 hs)
  rw [one_mul] at hm
  have hm' : Tendsto (loopMoment q) (𝓝[<] 1) (𝓝 (∑' n : ℕ, (n + 1 : ℕ) * q (n + 1))) :=
    hm.congr fun y => (loopMoment_eq_mul q y).symm
  have h := ((tendsto_loopSum_one hq hs0).div hm' hM.ne').comp (tendsto_fugacity hq hs0)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (boundFraction_eq hq hv).symm

/-- **A continuous transition**: if `φ(1) < ∞` but `∑ n q(n) = ∞`, the fraction of bound pairs
tends to zero as `w → w_c⁺`. -/
theorem tendsto_boundFraction_of_not_summable_mul (hq : IsLoopWeight q)
    (hs0 : Summable fun n => q (n + 1))
    (hs : ¬Summable fun n : ℕ => (n + 1 : ℕ) * q (n + 1)) :
    Tendsto (boundFraction q) (𝓝[>] criticalWeight q) (𝓝 0) := by
  have h0 : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * q (n + 1) := fun n =>
    mul_nonneg (Nat.cast_nonneg _) (hq.nonneg _)
  have hsum : ∀ y : ℝ, 0 ≤ y → y < 1 →
      Summable fun n : ℕ => ((n + 1 : ℕ) * q (n + 1)) * y ^ n := by
    intro y hy0 hy1
    rcases hy0.eq_or_lt with rfl | hy
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      rw [zero_pow (by simpa using hn), mul_zero]
    refine ((summable_loopMoment hq hy0 hy1).div_const y).congr fun n => ?_
    rw [pow_succ]
    field_simp
  have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (loopMoment q) (𝓝[<] 1) atTop :=
    (hid.pos_mul_atTop one_pos (tendsto_powerSeries_one_atTop h0 hsum hs)).congr
      fun y => (loopMoment_eq_mul q y).symm
  have h := ((tendsto_loopSum_one hq hs0).div_atTop hm).comp (tendsto_fugacity hq hs0)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (boundFraction_eq hq hv).symm

/-! ### Loops with a power law -/

/-- `q 1 = 1` for neighbouring pairs and `q n = σ (n-1)^{-c}` for a loop, with the cooperativity
`σ` and the loop exponent `c`. -/
noncomputable def powerLoopWeight (σ c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else σ * ((n - 1 : ℕ) : ℝ) ^ (-c)

private theorem powerLoopWeight_add_two (σ c : ℝ) (n : ℕ) :
    powerLoopWeight σ c (n + 2) = σ * ((n + 1 : ℕ) : ℝ) ^ (-c) := by
  simp [powerLoopWeight]

theorem isLoopWeight_powerLoopWeight {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsLoopWeight (powerLoopWeight σ c) := by
  have hev : ∀ᶠ n : ℕ in atTop, powerLoopWeight σ c n = σ * ((n : ℝ) - 1) ^ (-c)
      ∧ (1 : ℝ) < n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [powerLoopWeight_add_two]
    push_cast
    constructor
    · ring_nf
    · linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨fun n => ?_, by simp [powerLoopWeight], ?_, ?_⟩
  · unfold powerLoopWeight
    split_ifs
    exacts [le_rfl, zero_le_one, mul_nonneg hσ.le (rpow_nonneg (Nat.cast_nonneg _) _)]
  · filter_upwards [hev] with n hn
    rw [hn.1]
    exact mul_pos hσ (rpow_pos_of_pos (by linarith [hn.2]) _)
  -- `log (n - 1)/n → 0`
  have hlog : Tendsto (fun n : ℕ => log ((n : ℝ) - 1) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
      have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      exact h
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (log_nonneg (by linarith)) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have h := (tendsto_const_div_atTop_nhds_zero_nat (log σ)).add (hlog.const_mul (-c))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with n hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hn.2]
  rw [hn.1, log_mul hσ.ne' (rpow_pos_of_pos h1 _).ne', log_rpow h1]
  ring

private theorem summable_powerLoopWeight_iff {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (Summable fun n => powerLoopWeight σ c (n + 1)) ↔ 1 < c := by
  rw [← summable_nat_add_iff 1]
  simp only [add_assoc, Nat.reduceAdd, powerLoopWeight_add_two]
  rw [summable_mul_left_iff hσ.ne', summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-c)),
    Real.summable_nat_rpow, neg_lt_neg_iff]

private theorem summable_mul_powerLoopWeight_iff {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (Summable fun n : ℕ => (n + 1 : ℕ) * powerLoopWeight σ c (n + 1)) ↔ 2 < c := by
  rw [← summable_nat_add_iff 1]
  simp only [add_assoc, Nat.reduceAdd, powerLoopWeight_add_two]
  have hterm : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) * (σ * ((n + 1 : ℕ) : ℝ) ^ (-c))
      = σ * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-c)) := fun n => by ring
  simp only [hterm]
  rw [summable_mul_left_iff hσ.ne']
  have hr : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-c)
      = ((n + 1 : ℕ) : ℝ) ^ (-(c - 1)) := fun n => by
    have h : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 n.succ_pos
    rw [neg_sub, sub_eq_add_neg, rpow_add h, rpow_one]
  have hbase : (Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-c)) ↔ 2 < c := by
    simp only [hr]
    rw [summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-(c - 1))), Real.summable_nat_rpow,
      neg_lt_neg_iff, lt_sub_iff_add_lt, one_add_one_eq_two]
  rw [← hbase]
  have h1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := fun n => by
    exact_mod_cast Nat.le_succ _
  have h2 : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := fun n => by
    exact_mod_cast (by lia : n + 2 ≤ 2 * (n + 1))
  have hp : ∀ n : ℕ, (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-c) := fun n =>
    rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hp n))
      (fun n => mul_le_mul_of_nonneg_right (h1 n) (hp n)) h
  · intro h
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hp n))
      (fun n => ?_) (h.mul_left 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2 n) (hp n)

/-- **No transition for `c ≤ 1`**: the critical weight is zero, and the pairs are bound at every
positive weight. -/
theorem powerLoopWeight_no_transition {σ c : ℝ} (hσ : 0 < σ) (hc : c ≤ 1) :
    criticalWeight (powerLoopWeight σ c) = 0 ∧
      ∀ w, 0 < w → 0 < dnaFreeEnergy (powerLoopWeight σ c) w := by
  have h : criticalWeight (powerLoopWeight σ c) = 0 := by
    rw [criticalWeight, tsum_eq_zero_of_not_summable
      (mt (summable_powerLoopWeight_iff hσ c).1 hc.not_gt), inv_zero]
  exact ⟨h, fun w hw => (dnaFreeEnergy_spec (isLoopWeight_powerLoopWeight hσ c) hw
    (h ▸ hw)).1⟩

/-- **A continuous transition for `1 < c ≤ 2`** at a positive weight. -/
theorem powerLoopWeight_continuous {σ c : ℝ} (hσ : 0 < σ) (hc : 1 < c) (hc2 : c ≤ 2) :
    0 < criticalWeight (powerLoopWeight σ c) ∧
      Tendsto (boundFraction (powerLoopWeight σ c))
        (𝓝[>] criticalWeight (powerLoopWeight σ c)) (𝓝 0) := by
  have hq := isLoopWeight_powerLoopWeight hσ c
  have hs := (summable_powerLoopWeight_iff hσ c).2 hc
  exact ⟨inv_pos.2 (tsum_shift_pos hq hs), tendsto_boundFraction_of_not_summable_mul hq hs
    (mt (summable_mul_powerLoopWeight_iff hσ c).1 hc2.not_gt)⟩

/-- **A transition of first order for `c > 2`**: the fraction of bound pairs jumps. -/
theorem powerLoopWeight_first_order {σ c : ℝ} (hσ : 0 < σ) (hc : 2 < c) :
    0 < criticalWeight (powerLoopWeight σ c) ∧ ∃ θ > 0,
      Tendsto (boundFraction (powerLoopWeight σ c))
        (𝓝[>] criticalWeight (powerLoopWeight σ c)) (𝓝 θ) := by
  have hq := isLoopWeight_powerLoopWeight hσ c
  have hs := (summable_powerLoopWeight_iff hσ c).2 (by linarith)
  have h := tendsto_boundFraction_of_summable_mul hq
    ((summable_mul_powerLoopWeight_iff hσ c).2 hc)
  exact ⟨inv_pos.2 (tsum_shift_pos hq hs), _, h.2, h.1⟩

end PhysicsMath.SoftMatter.Polymers
