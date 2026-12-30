module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import PhysicsMath.Electromagnetism.Electrostatics.Energy
public import PhysicsMath.Electromagnetism.Magnetostatics.BiotSavart
public import PhysicsMath.Mathematics.DivergenceIntegral

/-!
# The energy of stationary currents and the inductances

The energy `½ ∫ |B|²` of the field of a stationary current is `½ ∫ j · A`. For currents
`∑ I_a j_a` of fixed forms `j_a` it is the quadratic form `½ ∑ L_ab I_a I_b` with the inductances
`L_ab = ∫∫ j_a(x) · j_b(y) / (4π |x - y|)`. The matrix `L` is symmetric, and positive definite
for linearly independent current distributions; hence `L₁₂² < L₁₁ L₂₂`.

## Physical assumptions
- **Stationary smooth currents** of bounded extent in vacuum, which are inputs, and their static
  fields (the law of Biot and Savart); Heaviside–Lorentz units with `c = 1`.
- That `½ ∫ |B|²` is the energy of the field is the energy theorem of Maxwell's theory.

## Main definitions
- `mutualInductance j k`

## Main results
- `mutualInductance_eq_integral_field`, `mutualInductance_comm`, `mutualInductance_eq_integral`
- `energy_field_eq_energy_current`, `energy_eq_sum_inductance`
- `mutualInductance_self_pos`, `sq_mutualInductance_lt`

## Not covered
Currents in magnetizable matter and time-dependent fields (radiation).

## References
- F. E. Neumann, *Allgemeine Gesetze der inducirten elektrischen Ströme*, Ann. Phys. **143**, 31
  (1846), doi 10.1002/andp.18461430103
- J. D. Jackson, *Classical Electrodynamics*, §5.16, §5.17
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Electromagnetism.Multipoles
open scoped Real

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {j k : Space → Space}

/-- The **mutual inductance** `∫ j · A_k` of two current distributions of unit strength; for
`k = j` the self-inductance. -/
noncomputable def mutualInductance (j k : Space → Space) : ℝ :=
  ∫ x, ∑ i, j x i * currentPotential k x i

/-- The potential falls off like `1/r` and the field like `1/r²`. -/
theorem exists_decay_current (h : SmoothCurrent j) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ x : Space, R ≤ ‖x‖ → ∀ i,
      |currentPotential j x i| ≤ C / ‖x‖ ∧ |biotSavart j x i| ≤ C / ‖x‖ ^ 2 := by
  choose C R hC hR hd using fun k =>
    exists_decay (h.contDiff_two k) (h.compact_component k)
  have hsum : ∀ k, C k ≤ ∑ m, C m := fun k =>
    Finset.single_le_sum (fun m _ => hC m) (Finset.mem_univ k)
  have h0 : 0 ≤ ∑ m, C m := Finset.sum_nonneg fun m _ => hC m
  have hRsum : ∀ k, R k ≤ ∑ m, R m := fun k =>
    Finset.single_le_sum (fun m _ => zero_le_one.trans (hR m)) (Finset.mem_univ k)
  refine ⟨2 * ∑ m, C m, ∑ m, R m, by positivity, (hR 0).trans (hRsum 0), fun x hx i => ?_⟩
  have hx' : ∀ k, R k ≤ ‖x‖ := fun k => (hRsum k).trans hx
  have hx0 : 0 < ‖x‖ := one_pos.trans_le ((hR 0).trans (hx' 0))
  have hle : ∑ m, C m ≤ 2 * ∑ m, C m := by linarith
  refine ⟨((hd i x (hx' i)).1.trans ?_), ?_⟩
  · exact div_le_div_of_nonneg_right ((hsum i).trans hle) hx0.le
  · have hp : ∀ m k : Fin 3, |partialDeriv m (fun z => currentPotential j z k) x|
        ≤ (∑ m, C m) / ‖x‖ ^ 2 := fun m k =>
      ((hd k x (hx' k)).2 m).trans (div_le_div_of_nonneg_right (hsum k) (sq_nonneg _))
    have key : ∀ a b c e : Fin 3, |partialDeriv a (fun z => currentPotential j z b) x
        - partialDeriv c (fun z => currentPotential j z e) x| ≤ 2 * (∑ m, C m) / ‖x‖ ^ 2 := by
      intro a b c e
      refine (abs_sub _ _).trans ((add_le_add (hp a b) (hp c e)).trans_eq ?_)
      ring
    rw [← curl_currentPotential h.toIsStationaryCurrent]
    fin_cases i <;> exact key _ _ _ _

private theorem continuous_biotSavart (h : SmoothCurrent j) (i : Fin 3) :
    Continuous fun x => biotSavart j x i :=
  (contDiff_biotSavart h i).continuous

/-- `B_j · B_k` is integrable. -/
theorem integrable_biotSavart_dot (hj : SmoothCurrent j) (hk : SmoothCurrent k) :
    Integrable fun x => ∑ i, biotSavart j x i * biotSavart k x i := by
  obtain ⟨C, R, hC, hR, hd⟩ := exists_decay_current hj
  obtain ⟨C', R', hC', hR', hd'⟩ := exists_decay_current hk
  refine integrable_of_norm_le_rpow_neg_four
    (continuous_finsetSum _ fun i _ => (continuous_biotSavart hj i).mul
      (continuous_biotSavart hk i)) (C := 48 * (C * C')) (R := max R R') fun x hx => ?_
  have hx1 : 1 ≤ ‖x‖ := hR.trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < ‖x‖ := one_pos.trans_le hx1
  have h1 : ∀ i, ‖biotSavart j x i * biotSavart k x i‖ ≤ C * C' / ‖x‖ ^ 4 := by
    intro i
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul (hd x ((le_max_left _ _).trans hx) i).2
      (hd' x ((le_max_right _ _).trans hx) i).2 (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h2 : C * C' / ‖x‖ ^ 4 ≤ 16 * (C * C') * (1 + ‖x‖) ^ (-4 : ℝ) := by
    have h3 : (1 + ‖x‖) ^ 4 ≤ 16 * ‖x‖ ^ 4 := by
      refine (pow_le_pow_left₀ (by positivity) (show 1 + ‖x‖ ≤ 2 * ‖x‖ by linarith) 4).trans_eq ?_
      ring
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hC')).trans_eq ?_
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (h1 i).trans h2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The inductance is the overlap of the fields**: `∫ j · A_k = ∫ B_j · B_k`. -/
theorem mutualInductance_eq_integral_field (hj : SmoothCurrent j) (hk : SmoothCurrent k) :
    mutualInductance j k = ∫ x, ∑ i, biotSavart j x i * biotSavart k x i := by
  set A := currentPotential k with hA
  set B := biotSavart j with hB
  have hAd : ∀ i, ContDiff ℝ 1 fun x => A x i := fun i =>
    (contDiff_pi.1 hk.contDiff_currentPotential i).of_le one_le_two
  have hBd : ∀ i, ContDiff ℝ 1 fun x => B x i := contDiff_biotSavart hj
  set F : Space → Space := fun x => A x ⨯₃ B x with hF
  have hFd : ∀ i, ContDiff ℝ 1 fun x => F x i := by
    intro i
    fin_cases i
    · exact ((hAd 1).mul (hBd 2)).sub ((hAd 2).mul (hBd 1))
    · exact ((hAd 2).mul (hBd 0)).sub ((hAd 0).mul (hBd 2))
    · exact ((hAd 0).mul (hBd 1)).sub ((hAd 1).mul (hBd 0))
  have hdiv : ∀ x, ∑ i, partialDeriv i (fun y => F y i) x
      = (∑ i, biotSavart j x i * biotSavart k x i) - ∑ i, j x i * currentPotential k x i := by
    intro x
    have da : ∀ i, DifferentiableAt ℝ (fun x => A x i) x := fun i =>
      (hAd i).differentiable one_ne_zero x
    have db : ∀ i, DifferentiableAt ℝ (fun x => B x i) x := fun i =>
      (hBd i).differentiable one_ne_zero x
    have hF0 : (fun y => F y 0) = fun y => A y 1 * B y 2 - A y 2 * B y 1 := rfl
    have hF1 : (fun y => F y 1) = fun y => A y 2 * B y 0 - A y 0 * B y 2 := rfl
    have hF2 : (fun y => F y 2) = fun y => A y 0 * B y 1 - A y 1 * B y 0 := rfl
    have hcA := congrFun (curl_currentPotential hk.toIsStationaryCurrent) x
    have hcB := curl_biotSavart hj x
    have a0 := congrFun hcA 0
    have a1 := congrFun hcA 1
    have a2 := congrFun hcA 2
    have b0 := congrFun hcB 0
    have b1 := congrFun hcB 1
    have b2 := congrFun hcB 2
    simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hA, ← hB]
      at a0 a1 a2 b0 b1 b2
    simp only [Fin.sum_univ_three, hF0, hF1, hF2, ← hA, ← hB]
    rw [partialDeriv_sub ((da 1).fun_mul (db 2)) ((da 2).fun_mul (db 1)),
      partialDeriv_sub ((da 2).fun_mul (db 0)) ((da 0).fun_mul (db 2)),
      partialDeriv_sub ((da 0).fun_mul (db 1)) ((da 1).fun_mul (db 0)),
      partialDeriv_mul (da 1) (db 2), partialDeriv_mul (da 2) (db 1),
      partialDeriv_mul (da 2) (db 0), partialDeriv_mul (da 0) (db 2),
      partialDeriv_mul (da 0) (db 1), partialDeriv_mul (da 1) (db 0),
      ← a0, ← a1, ← a2, ← b0, ← b1, ← b2]
    ring
  obtain ⟨C, R, hC, hR, hd⟩ := exists_decay_current hj
  obtain ⟨C', R', hC', hR', hd'⟩ := exists_decay_current hk
  have hb : ∀ x : Space, max R R' ≤ ‖x‖ → ∀ i, |F x i| ≤ 2 * (C * C') / ‖x‖ ^ 3 := by
    intro x hx i
    have hx0 : 0 < ‖x‖ := one_pos.trans_le (hR.trans ((le_max_left _ _).trans hx))
    have h1 : ∀ a b : Fin 3, |A x a * B x b| ≤ C * C' / ‖x‖ ^ 3 := by
      intro a b
      rw [abs_mul]
      refine (mul_le_mul (hd' x ((le_max_right _ _).trans hx) a).1
        (hd x ((le_max_left _ _).trans hx) b).2 (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have key : ∀ a b c e : Fin 3, |A x a * B x b - A x c * B x e| ≤ 2 * (C * C') / ‖x‖ ^ 3 := by
      intro a b c e
      refine (abs_sub _ _).trans ((add_le_add (h1 a b) (h1 c e)).trans_eq ?_)
      ring
    fin_cases i <;> exact key _ _ _ _
  have hi1 := integrable_biotSavart_dot hj hk
  have hi2 : Integrable fun x => ∑ i, j x i * currentPotential k x i :=
    integrable_finsetSum _ fun i _ =>
      ((hj.contDiff i).continuous.mul (hAd i).continuous).integrable_of_hasCompactSupport
        (hj.compact_component i).mul_right
  have h0 := integral_divergence_eq_zero hFd hb
    ((hi1.sub hi2).congr (ae_of_all _ fun x => (hdiv x).symm))
  simp only [hdiv] at h0
  rw [integral_sub hi1 hi2, sub_eq_zero] at h0
  exact h0.symm

/-- **Neumann's symmetry** `L_jk = L_kj`. -/
theorem mutualInductance_comm (hj : SmoothCurrent j) (hk : SmoothCurrent k) :
    mutualInductance j k = mutualInductance k j := by
  rw [mutualInductance_eq_integral_field hj hk, mutualInductance_eq_integral_field hk hj]
  simp only [mul_comm]

/-- `L_jk = ∫∫ j(x) · k(y) / (4π |x - y|)`. -/
theorem mutualInductance_eq_integral (hk : SmoothCurrent k) (j : Space → Space) :
    mutualInductance j k
      = ∫ x, ∫ y, (∑ i, j x i * k y i) / (4 * π * radius (x - y)) := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hi : ∀ i, Integrable fun y => k y i / (4 * π * radius (x - y)) := fun i => by
    refine (integrable_newtonKernel_sub_mul (hk.contDiff i).continuous
      (hk.compact_component i) x).congr (ae_of_all _ fun y => ?_)
    simp only [newtonKernel]
    ring
  simp only [currentPotential_eq_integral, ← integral_const_mul, Finset.sum_div, mul_div_assoc]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]

/-- **The energy of a stationary current**: `½ ∫ |B|² = ½ ∫ j · A`. -/
theorem energy_field_eq_energy_current (h : SmoothCurrent j) :
    1 / 2 * ∫ x, ∑ i, biotSavart j x i ^ 2
      = 1 / 2 * ∫ x, ∑ i, j x i * currentPotential j x i := by
  have := mutualInductance_eq_integral_field h h
  rw [mutualInductance] at this
  simp only [this, sq]

/-! ### Several currents -/

variable {ι : Type*} [Fintype ι] {J : ι → Space → Space} {I : ι → ℝ}

/-- Currents of fixed forms with the strengths `I` add up to a stationary current. -/
theorem smoothCurrent_sum (hJ : ∀ a, SmoothCurrent (J a)) (I : ι → ℝ) :
    SmoothCurrent fun x => ∑ a, I a • J a x := by
  have e : ∀ i, (fun y => (∑ a, I a • J a y) i) = fun y => ∑ a, I a * J a y i := fun i => by
    funext y
    rw [Finset.sum_apply]
    rfl
  have hc : ∀ i, ContDiff ℝ 2 fun y => (∑ a, I a • J a y) i := fun i => by
    rw [e]
    exact ContDiff.sum fun a _ => contDiff_const.mul ((hJ a).contDiff_two i)
  refine ⟨⟨fun i => (hc i).of_le one_le_two, ?_, fun y => ?_⟩, hc⟩
  · have key : ∀ s : Finset ι, HasCompactSupport fun x => ∑ a ∈ s, I a • J a x := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero (α := Space) (β := Space)
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hJ a).compact.comp_left (g := fun v : Space => I a • v) (smul_zero _)).add ih
    exact key _
  · have hd : ∀ i a, DifferentiableAt ℝ (fun z => J a z i) y := fun i a =>
      ((hJ a).contDiff i).differentiable one_ne_zero y
    have h1 : ∀ i, partialDeriv i (fun z => (∑ a, I a • J a z) i) y
        = ∑ a, I a * partialDeriv i (fun z => J a z i) y := fun i => by
      rw [e, partialDeriv_sum fun a _ => (hd i a).const_mul (I a)]
      exact Finset.sum_congr rfl fun a _ => partialDeriv_const_mul (I a) (hd i a)
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, (hJ a).divergence, mul_zero]

/-- The field depends linearly on the currents. -/
theorem biotSavart_sum (hJ : ∀ a, SmoothCurrent (J a)) (I : ι → ℝ) (x : Space) (i : Fin 3) :
    biotSavart (fun x => ∑ a, I a • J a x) x i = ∑ a, I a * biotSavart (J a) x i := by
  have hA : ∀ (z : Space) (m : Fin 3), currentPotential (fun x => ∑ a, I a • J a x) z m
      = ∑ a, I a * currentPotential (J a) z m := by
    intro z m
    have hi : ∀ a, Integrable fun y => I a * (newtonKernel (z - y) * J a y m) := fun a =>
      (integrable_newtonKernel_sub_mul ((hJ a).contDiff m).continuous
        ((hJ a).compact_component m) z).const_mul _
    have e : ∀ y, newtonKernel (z - y) * (∑ a, I a • J a y) m
        = ∑ a, I a * (newtonKernel (z - y) * J a y m) := fun y => by
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [currentPotential, newtonPotential, e]
    rw [integral_finsetSum _ fun a _ => hi a]
    simp only [integral_const_mul]
  have hd : ∀ (a : ι) (m : Fin 3), DifferentiableAt ℝ (fun z => currentPotential (J a) z m) x :=
    fun a m => (contDiff_pi.1 (hJ a).contDiff_currentPotential m).differentiable two_ne_zero x
  have hp : ∀ m n : Fin 3, partialDeriv m
        (fun z => currentPotential (fun x => ∑ a, I a • J a x) z n) x
      = ∑ a, I a * partialDeriv m (fun z => currentPotential (J a) z n) x := by
    intro m n
    simp only [hA]
    rw [partialDeriv_sum fun a _ => (hd a n).const_mul (I a)]
    exact Finset.sum_congr rfl fun a _ => partialDeriv_const_mul (I a) (hd a n)
  have key : ∀ b c e f : Fin 3,
      partialDeriv b (fun z => currentPotential (fun x => ∑ a, I a • J a x) z c) x
        - partialDeriv e (fun z => currentPotential (fun x => ∑ a, I a • J a x) z f) x
      = ∑ a, I a * (partialDeriv b (fun z => currentPotential (J a) z c) x
          - partialDeriv e (fun z => currentPotential (J a) z f) x) := by
    intro b c e f
    rw [hp, hp, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [← curl_currentPotential (smoothCurrent_sum hJ I).toIsStationaryCurrent]
  have ha : ∀ a, biotSavart (J a) = curl (currentPotential (J a)) := fun a =>
    (curl_currentPotential (hJ a).toIsStationaryCurrent).symm
  simp only [ha]
  fin_cases i <;> exact key _ _ _ _

/-- **The energy of `n` currents** is `½ ∑ L_ab I_a I_b`. -/
theorem energy_eq_sum_inductance (hJ : ∀ a, SmoothCurrent (J a)) (I : ι → ℝ) :
    1 / 2 * ∫ x, ∑ i, biotSavart (fun x => ∑ a, I a • J a x) x i ^ 2
      = 1 / 2 * ∑ a, ∑ b, mutualInductance (J a) (J b) * I a * I b := by
  congr 1
  have e : ∀ x, ∑ i, biotSavart (fun x => ∑ a, I a • J a x) x i ^ 2
      = ∑ a, ∑ b, I a * I b * ∑ i, biotSavart (J a) x i * biotSavart (J b) x i := by
    intro x
    simp only [biotSavart_sum hJ, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ a b, Integrable fun x =>
      I a * I b * ∑ i, biotSavart (J a) x i * biotSavart (J b) x i := fun a b =>
    (integrable_biotSavart_dot (hJ a) (hJ b)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, mutualInductance_eq_integral_field (hJ a) (hJ b)]
  ring

/-- **The self-inductance of a current that does not vanish is positive.** -/
theorem mutualInductance_self_pos (h : SmoothCurrent j) (h0 : j ≠ 0) :
    0 < mutualInductance j j := by
  rw [mutualInductance_eq_integral_field h h]
  have hnn : ∀ x, 0 ≤ ∑ i, biotSavart j x i * biotSavart j x i := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (integral_nonneg hnn).lt_of_ne' fun hz => h0 ?_
  have hc : Continuous fun x => ∑ i, biotSavart j x i * biotSavart j x i :=
    continuous_finsetSum _ fun i _ => (continuous_biotSavart h i).mul (continuous_biotSavart h i)
  have h1 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hnn (integrable_biotSavart_dot h h)).1 hz) hc
    continuous_const
  have h2 : biotSavart j = fun _ => 0 := by
    funext x i
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1
      (congrFun h1 x) i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 h3
  funext x
  rw [← curl_biotSavart h x, h2]
  funext i
  fin_cases i <;> simp [curl, partialDeriv_const]

/-- **The coupling is never perfect**: `L₁₂² < L₁₁ L₂₂` for linearly independent current
distributions. -/
theorem sq_mutualInductance_lt {j₁ j₂ : Space → Space} (h₁ : SmoothCurrent j₁)
    (h₂ : SmoothCurrent j₂) (hi : LinearIndependent ℝ ![j₁, j₂]) :
    mutualInductance j₁ j₂ ^ 2 < mutualInductance j₁ j₁ * mutualInductance j₂ j₂ := by
  set a := mutualInductance j₁ j₂ with ha
  set b := mutualInductance j₁ j₁ with hb
  have hb0 : 0 < b := mutualInductance_self_pos h₁ (hi.ne_zero 0)
  have hJ : ∀ m, SmoothCurrent (![j₁, j₂] m) := fun m => by
    fin_cases m
    exacts [h₁, h₂]
  set I : Fin 2 → ℝ := ![a, -b] with hI
  have hne : (fun x => ∑ m, I m • ![j₁, j₂] m x) ≠ 0 := by
    intro h0
    have h3 : ∑ m, I m • ![j₁, j₂] m = 0 := by
      funext x
      rw [Finset.sum_apply]
      exact congrFun h0 x
    have h4 := Fintype.linearIndependent_iff.1 hi I h3 1
    simp only [hI, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero] at h4
    exact hb0.ne' h4
  have hpos := mutualInductance_self_pos (smoothCurrent_sum hJ I) hne
  have he := energy_eq_sum_inductance hJ I
  rw [mutualInductance_eq_integral_field (smoothCurrent_sum hJ I) (smoothCurrent_sum hJ I)]
    at hpos
  simp only [← sq] at hpos
  have hs : ∑ m, ∑ n, mutualInductance (![j₁, j₂] m) (![j₁, j₂] n) * I m * I n
      = b * (b * mutualInductance j₂ j₂ - a ^ 2) := by
    simp only [Fin.sum_univ_two, hI, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← ha, ← hb, mutualInductance_comm h₂ h₁]
    ring
  rw [hs] at he
  have h5 : 0 < b * (b * mutualInductance j₂ j₂ - a ^ 2) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_right h5 hb0.le)

end PhysicsMath.Electromagnetism.Magnetostatics
