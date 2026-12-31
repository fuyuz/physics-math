module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.SoftMatter.IonTransport.ConstantField

/-!
# The resting potential of a membrane: Goldman, Hodgkin and Katz

A membrane lets through several kinds of ions, each with its permeability `P_i`, its charge number
`z_i` and its densities inside (`c₀`, at `x = 0`) and outside (`c₁`, at `x = L`). In a constant
field the total current `∑ z_i J_i(V)` increases strictly with the voltage `V`, and there is
exactly one voltage without current if, and only if, some ions can carry a positive current out of
the cell and some can carry one into it. For ions with `z = ±1` it is the formula of Goldman,
Hodgkin and Katz.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Nernst and Planck** with **Goldman's constant field** (an **approximation**) for each kind of
  ion separately, see `ConstantField.lean`; the ions move independently.
- **The resting potential** is the voltage at which the total current vanishes. Pumps are
  neglected.

## Main definitions
- `restingCurrent`, `CarriesOutward`, `CarriesInward`
- `ghkInward`, `ghkOutward`

## Main results
- `strictMono_restingCurrent`
- `existsUnique_restingCurrent_eq_zero_iff`: **existence and uniqueness** of the resting potential
- `restingCurrent_eq_zero_iff_ghk`: **the formula of Goldman, Hodgkin and Katz**
- `restingPotential_mem_Icc`: it lies between Nernst's potentials
- `squid_restingPotential`: between `-60 mV` and `-59 mV` for the squid axon

## References
- D. E. Goldman, *Potential, impedance, and rectification in membranes*, J. Gen. Physiol. **27**,
  37 (1943), doi 10.1085/jgp.27.1.37
- A. L. Hodgkin, B. Katz, *The effect of sodium ions on the electrical activity of the giant axon
  of the squid*, J. Physiol. **108**, 37 (1949), doi 10.1113/jphysiol.1949.sp004310
-/

@[expose] public section

open Real Set Filter Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.IonTransport

variable {ι : Type*} [Fintype ι] {P z c₀ c₁ : ι → ℝ} {V m M : ℝ}

/-- **The total current** `∑ z_i J_i` of Goldman's fluxes, in units of `e`. -/
noncomputable def restingCurrent (P z c₀ c₁ : ι → ℝ) (V : ℝ) : ℝ :=
  ∑ i, z i * goldmanFlux (P i) (z i) V (c₀ i) (c₁ i)

/-- Some ions can carry a positive current from the side `0` to the side `1`: positive ions on the
side `0` or negative ions on the side `1`. -/
def CarriesOutward (z c₀ c₁ : ι → ℝ) : Prop := ∃ i, (0 < z i ∧ 0 < c₀ i) ∨ (z i < 0 ∧ 0 < c₁ i)

/-- Some ions can carry a positive current from the side `1` to the side `0`. -/
def CarriesInward (z c₀ c₁ : ι → ℝ) : Prop := CarriesOutward z c₁ c₀

/-- Reversing the voltage and exchanging the two sides reverses the current. -/
theorem restingCurrent_neg_swap (P z c₀ c₁ : ι → ℝ) (V : ℝ) :
    restingCurrent P z c₁ c₀ (-V) = -restingCurrent P z c₀ c₁ V := by
  simp only [restingCurrent, goldmanFlux_neg_swap, mul_neg, sum_neg_distrib]

private theorem strictMono_mul_expQuotient {w : ℝ} (hw : w ≠ 0) :
    StrictMono fun V => w * expQuotient (w * V) := by
  rcases hw.lt_or_gt with hw | hw
  · exact fun a b h => mul_lt_mul_of_neg_left
      (strictMono_expQuotient (mul_lt_mul_of_neg_left h hw)) hw
  · exact fun a b h => mul_lt_mul_of_pos_left
      (strictMono_expQuotient (mul_lt_mul_of_pos_left h hw)) hw

private theorem monotone_mul_expQuotient (w : ℝ) :
    Monotone fun V => w * expQuotient (w * V) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using monotone_const
  exact (strictMono_mul_expQuotient hw).monotone

private theorem term_eq (P z c₀ c₁ V : ℝ) :
    z * goldmanFlux P z V c₀ c₁
      = P * c₀ * (z * expQuotient (z * V)) + P * c₁ * (-z * expQuotient (-z * V)) := by
  simp only [goldmanFlux, neg_mul]
  ring

private theorem monotone_term {P c₀ c₁ : ℝ} (hP : 0 ≤ P) (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁) (z : ℝ) :
    Monotone fun V => z * goldmanFlux P z V c₀ c₁ := by
  simp only [term_eq]
  exact ((monotone_mul_expQuotient z).const_mul (mul_nonneg hP h0)).add
    ((monotone_mul_expQuotient (-z)).const_mul (mul_nonneg hP h1))

private theorem strictMono_term {P c₀ c₁ z : ℝ} (hP : 0 < P) (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁)
    (hz : z ≠ 0) (h : 0 < c₀ ∨ 0 < c₁) : StrictMono fun V => z * goldmanFlux P z V c₀ c₁ := by
  simp only [term_eq]
  rcases h with h | h
  · exact ((strictMono_mul_expQuotient hz).const_mul (mul_pos hP h)).add_monotone
      ((monotone_mul_expQuotient (-z)).const_mul (mul_nonneg hP.le h1))
  · exact ((monotone_mul_expQuotient z).const_mul (mul_nonneg hP.le h0)).add_strictMono
      ((strictMono_mul_expQuotient (neg_ne_zero.2 hz)).const_mul (mul_pos hP h))

/-- **The current increases strictly with the voltage** as soon as one kind of charged ions is
present on one of the sides. -/
theorem strictMono_restingCurrent (hP : ∀ i, 0 < P i) (h0 : ∀ i, 0 ≤ c₀ i) (h1 : ∀ i, 0 ≤ c₁ i)
    (h : ∃ i, z i ≠ 0 ∧ (0 < c₀ i ∨ 0 < c₁ i)) : StrictMono (restingCurrent P z c₀ c₁) := by
  obtain ⟨j, hz, hc⟩ := h
  intro a b hab
  exact sum_lt_sum (fun i _ => monotone_term (hP i).le (h0 i) (h1 i) (z i) hab.le)
    ⟨j, mem_univ j, strictMono_term (hP j) (h0 j) (h1 j) hz hc hab⟩

private theorem continuous_restingCurrent (P z c₀ c₁ : ι → ℝ) :
    Continuous (restingCurrent P z c₀ c₁) := by
  have := continuous_expQuotient
  unfold restingCurrent goldmanFlux
  fun_prop

private theorem tendsto_mul_expQuotient_atTop {w : ℝ} (hw : 0 < w) :
    Tendsto (fun V => w * expQuotient (w * V)) atTop atTop := by
  have h : Tendsto expQuotient atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h1 := expQuotient_sub_neg u
    have h2 := expQuotient_pos (-u)
    rw [id_eq]
    linarith
  exact (h.comp (tendsto_id.const_mul_atTop hw)).const_mul_atTop hw

/-- For `V ≥ 0` each of the two parts of a term is bounded below. -/
private theorem le_mul_expQuotient {w V : ℝ} (hV : 0 ≤ V) :
    min w 0 ≤ w * expQuotient (w * V) := by
  rcases le_total 0 w with hw | hw
  · exact (min_le_right _ _).trans (mul_nonneg hw (expQuotient_pos _).le)
  · refine (min_le_left _ _).trans ?_
    have h := strictMono_expQuotient.monotone (mul_nonpos_of_nonpos_of_nonneg hw hV)
    rw [expQuotient_zero] at h
    simpa using mul_le_mul_of_nonpos_left h hw

private theorem tendsto_restingCurrent_atTop (hP : ∀ i, 0 < P i) (h0 : ∀ i, 0 ≤ c₀ i)
    (h1 : ∀ i, 0 ≤ c₁ i) (h : CarriesOutward z c₀ c₁) :
    Tendsto (restingCurrent P z c₀ c₁) atTop atTop := by
  classical
  obtain ⟨j, hj⟩ := h
  have low : ∀ i V, 0 ≤ V → P i * c₀ i * min (z i) 0 + P i * c₁ i * min (-z i) 0
      ≤ z i * goldmanFlux (P i) (z i) V (c₀ i) (c₁ i) := fun i V hV => by
    rw [term_eq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_mul_expQuotient hV) (mul_nonneg (hP i).le (h0 i)))
      (mul_le_mul_of_nonneg_left (le_mul_expQuotient hV) (mul_nonneg (hP i).le (h1 i)))
  have hjt : Tendsto (fun V => z j * goldmanFlux (P j) (z j) V (c₀ j) (c₁ j)) atTop atTop := by
    simp only [term_eq]
    rcases hj with ⟨hz, hc⟩ | ⟨hz, hc⟩
    · refine tendsto_atTop_add_right_of_le' atTop (P j * c₁ j * min (-z j) 0)
        ((tendsto_mul_expQuotient_atTop hz).const_mul_atTop (mul_pos (hP j) hc)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with V hV
      exact mul_le_mul_of_nonneg_left (le_mul_expQuotient hV) (mul_nonneg (hP j).le (h1 j))
    · refine tendsto_atTop_add_left_of_le' atTop (P j * c₀ j * min (z j) 0) ?_
        ((tendsto_mul_expQuotient_atTop (neg_pos.2 hz)).const_mul_atTop (mul_pos (hP j) hc))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with V hV
      exact mul_le_mul_of_nonneg_left (le_mul_expQuotient hV) (mul_nonneg (hP j).le (h0 j))
  have e : restingCurrent P z c₀ c₁ = fun V => z j * goldmanFlux (P j) (z j) V (c₀ j) (c₁ j)
      + ∑ i ∈ univ.erase j, z i * goldmanFlux (P i) (z i) V (c₀ i) (c₁ i) :=
    funext fun V => (add_sum_erase _ _ (mem_univ j)).symm
  rw [e]
  refine tendsto_atTop_add_right_of_le' atTop
    (∑ i ∈ univ.erase j, (P i * c₀ i * min (z i) 0 + P i * c₁ i * min (-z i) 0)) hjt ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with V hV
  exact sum_le_sum fun i _ => low i V hV

/-- A unique voltage without current needs ions that carry a current out of the side `0`. -/
private theorem carriesOutward_of_existsUnique (hP : ∀ i, 0 < P i) (h0 : ∀ i, 0 ≤ c₀ i)
    (h1 : ∀ i, 0 ≤ c₁ i) (h : ∃! V, restingCurrent P z c₀ c₁ V = 0) :
    CarriesOutward z c₀ c₁ := by
  obtain ⟨V, hV, huniq⟩ := h
  by_contra hno
  have hz0 : ∀ i, 0 < z i → c₀ i = 0 := fun i hz =>
    le_antisymm (not_lt.1 fun hc => hno ⟨i, Or.inl ⟨hz, hc⟩⟩) (h0 i)
  have hz1 : ∀ i, z i < 0 → c₁ i = 0 := fun i hz =>
    le_antisymm (not_lt.1 fun hc => hno ⟨i, Or.inr ⟨hz, hc⟩⟩) (h1 i)
  have hneg : ∀ i, z i * goldmanFlux (P i) (z i) V (c₀ i) (c₁ i) ≤ 0 := fun i => by
    rw [term_eq]
    have a := mul_nonneg (mul_nonneg (hP i).le (h1 i)) (expQuotient_pos (-z i * V)).le
    have b := mul_nonneg (mul_nonneg (hP i).le (h0 i)) (expQuotient_pos (z i * V)).le
    rcases lt_trichotomy (z i) 0 with hz | hz | hz
    · rw [hz1 i hz]
      nlinarith [mul_nonneg b (neg_nonneg.2 hz.le)]
    · simp [hz]
    · rw [hz0 i hz]
      nlinarith [mul_nonneg a hz.le]
  have hzero : ∀ i, z i ≠ 0 → c₀ i = 0 ∧ c₁ i = 0 := fun i hz => by
    have ht := (sum_eq_zero_iff_of_nonpos fun i _ => hneg i).1 hV i (mem_univ i)
    rw [term_eq] at ht
    rcases hz.lt_or_gt with hz | hz
    · refine ⟨?_, hz1 i hz⟩
      rw [hz1 i hz, mul_zero, zero_mul, add_zero] at ht
      have := (mul_eq_zero.1 ht).resolve_right
        (mul_ne_zero hz.ne (expQuotient_pos _).ne')
      exact (mul_eq_zero.1 this).resolve_left (hP i).ne'
    · refine ⟨hz0 i hz, ?_⟩
      rw [hz0 i hz, mul_zero, zero_mul, zero_add] at ht
      have := (mul_eq_zero.1 ht).resolve_right
        (mul_ne_zero (neg_ne_zero.2 hz.ne') (expQuotient_pos _).ne')
      exact (mul_eq_zero.1 this).resolve_left (hP i).ne'
  have : restingCurrent P z c₀ c₁ (V + 1) = 0 := sum_eq_zero fun i _ => by
    rcases eq_or_ne (z i) 0 with hz | hz
    · rw [hz, zero_mul]
    · rw [term_eq, (hzero i hz).1, (hzero i hz).2]
      ring
  exact (lt_add_one V).ne' (huniq _ this)

/-- **The resting potential**: there is exactly one voltage without current if, and only if, some
ions can carry a current in each of the two directions. -/
theorem existsUnique_restingCurrent_eq_zero_iff (hP : ∀ i, 0 < P i) (h0 : ∀ i, 0 ≤ c₀ i)
    (h1 : ∀ i, 0 ≤ c₁ i) :
    (∃! V, restingCurrent P z c₀ c₁ V = 0) ↔ CarriesOutward z c₀ c₁ ∧ CarriesInward z c₀ c₁ := by
  constructor
  · intro h
    refine ⟨carriesOutward_of_existsUnique hP h0 h1 h,
      carriesOutward_of_existsUnique hP h1 h0 ?_⟩
    obtain ⟨V, hV, huniq⟩ := h
    refine ⟨-V, by simp only [restingCurrent_neg_swap, hV, neg_zero], fun W hW => ?_⟩
    have := huniq (-W) (by simp only [restingCurrent_neg_swap, hW, neg_zero])
    rw [← this, neg_neg]
  · rintro ⟨ho, hi⟩
    have htop := tendsto_restingCurrent_atTop hP h0 h1 ho
    have hbot : Tendsto (restingCurrent P z c₀ c₁) atBot atBot := by
      refine (tendsto_neg_atTop_atBot.comp
        ((tendsto_restingCurrent_atTop hP h1 h0 hi).comp tendsto_neg_atBot_atTop)).congr
        fun V => ?_
      rw [Function.comp_apply, Function.comp_apply, restingCurrent_neg_swap, neg_neg]
    obtain ⟨V, hV⟩ := (continuous_restingCurrent P z c₀ c₁).surjective htop hbot 0
    have hmono : StrictMono (restingCurrent P z c₀ c₁) := by
      obtain ⟨i, hi⟩ := ho
      refine strictMono_restingCurrent hP h0 h1 ⟨i, ?_⟩
      rcases hi with ⟨hz, hc⟩ | ⟨hz, hc⟩
      · exact ⟨hz.ne', Or.inl hc⟩
      · exact ⟨hz.ne, Or.inr hc⟩
    exact ⟨V, hV, fun W hW => hmono.injective (hW.trans hV.symm)⟩

/-- **The resting potential lies between Nernst's potentials** of the kinds of ions. -/
theorem restingPotential_mem_Icc [Nonempty ι] (hP : ∀ i, 0 < P i) (hz : ∀ i, z i ≠ 0)
    (h0 : ∀ i, 0 < c₀ i) (h1 : ∀ i, 0 < c₁ i) (hE : ∀ i, log (c₁ i / c₀ i) / z i ∈ Icc m M)
    (hV : restingCurrent P z c₀ c₁ V = 0) : V ∈ Icc m M := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hmono : StrictMono (restingCurrent P z c₀ c₁) :=
    strictMono_restingCurrent hP (fun i => (h0 i).le) (fun i => (h1 i).le)
      ⟨j, hz j, Or.inl (h0 j)⟩
  have hNernst : ∀ i,
      z i * goldmanFlux (P i) (z i) (log (c₁ i / c₀ i) / z i) (c₀ i) (c₁ i) = 0 := fun i => by
    rw [(goldmanFlux_eq_zero_iff (hP i).ne' (hz i) (h0 i) (h1 i)).2 rfl, mul_zero]
  have mono := fun i => monotone_term (hP i).le (h0 i).le (h1 i).le (z i)
  constructor
  · refine hmono.le_iff_le.1 (hV ▸ sum_nonpos fun i _ => ?_)
    exact (mono i (hE i).1).trans_eq (hNernst i)
  · refine hmono.le_iff_le.1 (hV ▸ sum_nonneg fun i _ => ?_)
    exact (hNernst i).symm.trans_le (mono i (hE i).2)

/-! ### Monovalent ions -/

/-- `∑₊ P c₁ + ∑₋ P c₀`: permeability times density, positive ions outside and negative inside. -/
noncomputable def ghkInward (P z c₀ c₁ : ι → ℝ) : ℝ :=
  ∑ i, P i * if z i = 1 then c₁ i else c₀ i

/-- `∑₊ P c₀ + ∑₋ P c₁`: permeability times density, positive ions inside and negative outside. -/
noncomputable def ghkOutward (P z c₀ c₁ : ι → ℝ) : ℝ :=
  ∑ i, P i * if z i = 1 then c₀ i else c₁ i

/-- For ions with `z = ±1` the current is `g(V) B - g(-V) A`. -/
theorem restingCurrent_eq_ghk (hz : ∀ i, z i = 1 ∨ z i = -1) (V : ℝ) :
    restingCurrent P z c₀ c₁ V
      = expQuotient V * ghkOutward P z c₀ c₁ - expQuotient (-V) * ghkInward P z c₀ c₁ := by
  rw [restingCurrent, ghkOutward, ghkInward, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases hz i with h | h
  · rw [ite_eq_left h, ite_eq_left h, goldmanFlux, h, one_mul, one_mul]
    ring
  · have h' : z i ≠ 1 := by
      rw [h]
      norm_num
    rw [ite_eq_right h', ite_eq_right h', goldmanFlux, h]
    simp only [neg_mul, one_mul, neg_neg]
    ring

/-- **The formula of Goldman, Hodgkin and Katz**: for monovalent ions there is no current exactly
at `V = ln((∑₊ P c₁ + ∑₋ P c₀) / (∑₊ P c₀ + ∑₋ P c₁))`. -/
theorem restingCurrent_eq_zero_iff_ghk (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hin : 0 < ghkInward P z c₀ c₁) (hout : 0 < ghkOutward P z c₀ c₁) :
    restingCurrent P z c₀ c₁ V = 0 ↔
      V = log (ghkInward P z c₀ c₁ / ghkOutward P z c₀ c₁) := by
  have e : restingCurrent P z c₀ c₁ V = expQuotient V
      * (ghkOutward P z c₀ c₁ - exp (-V) * ghkInward P z c₀ c₁) := by
    rw [restingCurrent_eq_ghk hz, expQuotient_neg]
    ring
  rw [e, mul_eq_zero_iff_left (expQuotient_pos V).ne', sub_eq_zero, exp_neg, inv_mul_eq_div,
    eq_div_iff (exp_ne_zero _), mul_comm]
  constructor
  · intro h
    rw [← h, mul_div_cancel_right₀ _ hout.ne', log_exp]
  · intro h
    rw [h, exp_log (div_pos hin hout), div_mul_cancel₀ _ hout.ne']

/-! ### The squid -/

/-- **The axon of the squid** with the values of Hodgkin and Katz, `P_K : P_Na : P_Cl =
1 : 0.04 : 0.45`, inside `345, 72, 61` and outside `10, 455, 540` millimolar, at
`k_B T / e = 25.26 mV`: there is one resting potential, and it lies between `-60 mV` and
`-59 mV`. -/
theorem squid_restingPotential :
    (∃! V, restingCurrent ![1, 0.04, 0.45] ![1, 1, -1] ![345, 72, 61] ![10, 455, 540] V = 0)
      ∧ ∀ V, restingCurrent ![1, 0.04, 0.45] ![1, 1, -1] ![345, 72, 61] ![10, 455, 540] V = 0 →
        25.26 * V ∈ Ioo (-60 : ℝ) (-59) := by
  set P : Fin 3 → ℝ := ![1, 0.04, 0.45] with hP'
  set z : Fin 3 → ℝ := ![1, 1, -1] with hz'
  set c₀ : Fin 3 → ℝ := ![345, 72, 61] with h0'
  set c₁ : Fin 3 → ℝ := ![10, 455, 540] with h1'
  have hP : ∀ i, 0 < P i := fun i => by fin_cases i <;> norm_num [hP']
  have h0 : ∀ i, 0 ≤ c₀ i := fun i => by fin_cases i <;> norm_num [h0']
  have h1 : ∀ i, 0 ≤ c₁ i := fun i => by fin_cases i <;> norm_num [h1']
  have hz : ∀ i, z i = 1 ∨ z i = -1 := fun i => by fin_cases i <;> simp [hz']
  have hin : ghkInward P z c₀ c₁ = 55.65 := by
    norm_num [ghkInward, Fin.sum_univ_three, hP', hz', h0', h1']
  have hout : ghkOutward P z c₀ c₁ = 590.88 := by
    norm_num [ghkOutward, Fin.sum_univ_three, hP', hz', h0', h1']
  refine ⟨(existsUnique_restingCurrent_eq_zero_iff hP h0 h1).2
    ⟨⟨0, Or.inl (by norm_num [hz', h0'])⟩, ⟨0, Or.inl (by norm_num [hz', h1'])⟩⟩, fun V hV => ?_⟩
  rw [restingCurrent_eq_zero_iff_ghk hz (by rw [hin]; norm_num) (by rw [hout]; norm_num),
    hin, hout] at hV
  have e : log (55.65 / 590.88) = -(log 10 + log (59088 / 55650)) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_inv]
    congr 1
    norm_num
  have hlo := le_log_one_add_of_nonneg (x := 59088 / 55650 - 1) (by norm_num)
  have hhi := log_le_sub_one_of_pos (x := 59088 / 55650) (by norm_num)
  rw [add_sub_cancel] at hlo
  have hlo' : (0.0599 : ℝ) ≤ 2 * (59088 / 55650 - 1) / (59088 / 55650 - 1 + 2) := by norm_num
  have h10 : log 10 ∈ Ioo (2.30258 : ℝ) 2.30259 := by
    have h2 := log_two_gt_d9
    have h2' := log_two_lt_d9
    have h5 := log_five_gt_d9
    have h5' := log_five_lt_d9
    rw [log_ten_eq]
    constructor <;> linarith
  have h10a := h10.1
  have h10b := h10.2
  have hhi' : log (59088 / 55650) ≤ (0.0618 : ℝ) := hhi.trans (by norm_num)
  have hlo'' := hlo'.trans hlo
  rw [hV, e]
  constructor <;> linarith

end PhysicsMath.SoftMatter.IonTransport
