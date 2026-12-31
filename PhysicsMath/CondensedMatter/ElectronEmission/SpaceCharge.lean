module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The current limited by space charge: Child and Langmuir

Electrons start at rest from a cathode at `x = 0` and fly to an anode at `x = d` with the potential
`V_d`. Energy gives `½mv² = eV`, the current density `j = ρv` is the same everywhere (`ρ` is the
magnitude of the charge density), and Poisson's equation is `V'' = ρ/ε₀`. So

`V'' = K/√V`, `K = (j/ε₀) √(m/(2e))`.

The first integral is `V'² = V'(0)² + 4K√V`, and `V'(0) ≥ 0` because `V` is positive between the
electrodes. Hence `j ≤ (4ε₀/9) √(2e/m) V_d^{3/2}/d²` for **every** solution, with equality when the
field vanishes at the cathode, and then `V = V_d (x/d)^{4/3}`. `V^{3/2}` is written `V √V`.

## Physical assumptions
- Plane electrodes of infinite extent, a stationary flow, all electrons start at rest, only their
  own electrostatic field and that of the electrodes, no collisions: inputs that describe the
  system. SI units.
- The potential and the field are continuous up to the electrodes.

## Main definitions
- `IsSpaceChargeSolution`: the equation `V'' = K/√V` with `V(0) = 0`, `V(d) = V_d`
- `IsSpaceChargeFlow`: the flow of the electrons
- `childVoltage`

## Main results
- `IsSpaceChargeSolution.sq_deriv`: the first integral
- `IsSpaceChargeSolution.le_limit`: **no solution has a larger current**
- `IsSpaceChargeSolution.eq_childVoltage`: without field at the cathode
- `isSpaceChargeSolution_childVoltage`: the solution exists
- `exists_isSpaceChargeFlow`
- `IsSpaceChargeFlow.current_le`, `IsSpaceChargeFlow.current_eq`: **the law of Child and
  Langmuir**
- `childCoefficient_si`: the coefficient is `2.33` to `2.34 · 10⁻⁶ A/V^{3/2}`

## References
- C. D. Child, *Discharge From Hot CaO*, Phys. Rev. (Series I) **32**, 492 (1911),
  doi 10.1103/PhysRevSeriesI.32.492
- I. Langmuir, *The Effect of Space Charge and Residual Gases on Thermionic Currents in High
  Vacuum*, Phys. Rev. **2**, 450 (1913), doi 10.1103/PhysRev.2.450
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

open Real Set

/-- A potential `V` with the derivative `V'` solves `V'' = K/√V` between the electrodes, with
`V(0) = 0` and `V(d) = V_d`. -/
structure IsSpaceChargeSolution (K d Vd : ℝ) (V V' : ℝ → ℝ) : Prop where
  /-- The potential is continuous up to the electrodes. -/
  continuousOn : ContinuousOn V (Icc 0 d)
  /-- So is the field. -/
  continuousOn_deriv : ContinuousOn V' (Icc 0 d)
  /-- `V'` is the derivative of `V`. -/
  hasDerivAt : ∀ x ∈ Ioo 0 d, HasDerivAt V (V' x) x
  /-- Poisson's equation with the charge of the electrons that have fallen through `V`. -/
  hasDerivAt_deriv : ∀ x ∈ Ioo 0 d, HasDerivAt V' (K / √(V x)) x
  /-- The cathode. -/
  cathode : V 0 = 0
  /-- The anode. -/
  anode : V d = Vd
  /-- Between the electrodes the electrons move: the potential is positive. -/
  pos : ∀ x ∈ Ioo 0 d, 0 < V x

/-- The potential of Child and Langmuir, `V_d (x/d)^{4/3}`. -/
noncomputable def childVoltage (d Vd x : ℝ) : ℝ := Vd * (x / d) ^ (4 / 3 : ℝ)

variable {K d Vd : ℝ} {V V' : ℝ → ℝ}

/-- A function with a nonnegative derivative inside `[0, d]` does not decrease there. -/
private theorem monotoneOn_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 d))
    (hd : ∀ x ∈ Ioo 0 d, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo 0 d, 0 ≤ f' x) :
    MonotoneOn f (Icc 0 d) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 d) hc ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).hasDerivWithinAt
  · rw [interior_Icc]
    exact h0

/-- The field at the cathode does not point the wrong way. -/
theorem IsSpaceChargeSolution.deriv_cathode_nonneg (h : IsSpaceChargeSolution K d Vd V V')
    (hd : 0 < d) : 0 ≤ V' 0 := by
  by_contra neg
  have cont := h.continuousOn_deriv 0 (left_mem_Icc.2 hd.le)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 cont (-V' 0) (by linarith)
  set y := min δ d / 2 with hy
  have y0 : 0 < y := half_pos (lt_min δ0 hd)
  have yd : y < d := (half_lt_self (lt_min δ0 hd)).trans_le (min_le_right _ _)
  have yδ : y < δ := (half_lt_self (lt_min δ0 hd)).trans_le (min_le_left _ _)
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope V V' y0
    (h.continuousOn.mono (Icc_subset_Icc_right yd.le))
    fun x hx => h.hasDerivAt x ⟨hx.1, hx.2.trans yd⟩
  have close := hδ (x := c) ⟨hc.1.le, (hc.2.trans yd).le⟩ (by
    rw [dist_zero_right, norm_of_nonneg hc.1.le]
    exact hc.2.trans yδ)
  rw [dist_eq] at close
  have : V' c < 0 := by linarith [(abs_lt.1 close).2]
  rw [e, h.cathode, sub_zero, sub_zero] at this
  exact (div_pos (h.pos y ⟨y0, yd⟩) y0).not_gt this

/-- **The first integral**: `V'² = V'(0)² + 4K√V`. -/
theorem IsSpaceChargeSolution.sq_deriv (h : IsSpaceChargeSolution K d Vd V V') {x : ℝ}
    (hx : x ∈ Icc 0 d) : V' x ^ 2 = V' 0 ^ 2 + 4 * K * √(V x) := by
  set G := fun y => V' y ^ 2 - 4 * K * √(V y) with hG
  have cont : ContinuousOn G (Icc 0 d) :=
    (h.continuousOn_deriv.pow 2).sub (continuousOn_const.mul h.continuousOn.sqrt)
  have d0 : ∀ y ∈ Ioo 0 d, HasDerivAt G 0 y := by
    intro y hy
    have s := sqrt_pos.2 (h.pos y hy)
    refine (((h.hasDerivAt_deriv y hy).pow 2).sub
      (((h.hasDerivAt y hy).sqrt (h.pos y hy).ne').const_mul (4 * K))).congr_deriv ?_
    push_cast
    field_simp
    ring
  have const : G x = G 0 := by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]
    obtain ⟨c, -, e⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) h0
      (cont.mono (Icc_subset_Icc_right hx.2)) fun y hy => d0 y ⟨hy.1, hy.2.trans_le hx.2⟩
    rw [eq_comm, div_eq_zero_iff, sub_zero] at e
    exact sub_eq_zero.1 (e.resolve_right h0.ne')
  simp only [hG, h.cathode, sqrt_zero, mul_zero, sub_zero] at const
  linear_combination const

/-- The field is `√(V'(0)² + 4K√V)`. -/
theorem IsSpaceChargeSolution.deriv_eq (h : IsSpaceChargeSolution K d Vd V V') (hd : 0 < d)
    (hK : 0 ≤ K) {x : ℝ} (hx : x ∈ Icc 0 d) : V' x = √(V' 0 ^ 2 + 4 * K * √(V x)) := by
  have mono := monotoneOn_of_hasDerivAt_Ioo h.continuousOn_deriv h.hasDerivAt_deriv
    fun y _ => div_nonneg hK (sqrt_nonneg _)
  have nonneg : 0 ≤ V' x :=
    (h.deriv_cathode_nonneg hd).trans (mono (left_mem_Icc.2 hd.le) hx hx.1)
  rw [← h.sq_deriv hx, sqrt_sq nonneg]

/-- The derivative of `V^{3/4}`. -/
private theorem IsSpaceChargeSolution.hasDerivAt_rpow (h : IsSpaceChargeSolution K d Vd V V')
    {x : ℝ} (hx : x ∈ Ioo 0 d) :
    HasDerivAt (fun y => V y ^ (3 / 4 : ℝ) - 3 / 2 * √K * y)
      (V' x * (3 / 4) * V x ^ (-(1 / 4) : ℝ) - 3 / 2 * √K) x := by
  have a := (h.hasDerivAt x hx).rpow_const (p := 3 / 4) (Or.inl (h.pos x hx).ne')
  rw [show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num] at a
  have b := (hasDerivAt_id x).const_mul (3 / 2 * √K)
  rw [mul_one] at b
  exact a.sub b

/-- `2√K V^{1/4} ≤ V'` turned into a bound for the derivative of `V^{3/4}`. -/
private theorem rpow_slope (K : ℝ) (hK : 0 ≤ K) {v : ℝ} (hv : 0 < v) :
    √(4 * K * √v) * (3 / 4) * v ^ (-(1 / 4) : ℝ) = 3 / 2 * √K := by
  have q : √(√v) = v ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hv.le]
    norm_num
  have one : v ^ (1 / 4 : ℝ) * v ^ (-(1 / 4) : ℝ) = 1 := by
    rw [← rpow_add hv, add_neg_cancel, rpow_zero]
  have four : √4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [sqrt_mul (by positivity), sqrt_mul (by norm_num), four, q]
  linear_combination (3 / 2 * √K) * one

private theorem continuousOn_rpow_sub (h : IsSpaceChargeSolution K d Vd V V') (c : ℝ) :
    ContinuousOn (fun y => V y ^ (3 / 4 : ℝ) - c * y) (Icc 0 d) :=
  (h.continuousOn.rpow_const fun _ _ => Or.inr (by norm_num)).sub
    (continuousOn_const.mul continuousOn_id)

private theorem sq_rpow_three_quarters {v : ℝ} (hv : 0 ≤ v) : (v ^ (3 / 4 : ℝ)) ^ 2 = v * √v := by
  have e : v * √v = v ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      rpow_add_of_nonneg hv zero_le_one (by norm_num), rpow_one]
  rw [e, ← rpow_natCast, ← rpow_mul hv]
  norm_num

/-- `V_d^{3/4} ≥ (3/2)√K d`. -/
private theorem IsSpaceChargeSolution.le_rpow (h : IsSpaceChargeSolution K d Vd V V')
    (hd : 0 < d) (hK : 0 ≤ K) : 3 / 2 * √K * d ≤ Vd ^ (3 / 4 : ℝ) := by
  have mono := monotoneOn_of_hasDerivAt_Ioo (continuousOn_rpow_sub h _)
    (fun x hx => h.hasDerivAt_rpow hx) fun x hx => by
      have v := h.pos x hx
      rw [sub_nonneg, ← rpow_slope K hK v]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num))
        (rpow_nonneg v.le _)
      rw [h.deriv_eq hd hK (Ioo_subset_Icc_self hx)]
      exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have := mono (left_mem_Icc.2 hd.le) (right_mem_Icc.2 hd.le) hd.le
  simp only [h.cathode, h.anode, mul_zero, sub_zero] at this
  rw [zero_rpow (by norm_num)] at this
  linarith

private theorem mul_sqrt_self_nonneg (v : ℝ) : 0 ≤ v * √v := by
  rcases le_total 0 v with hv | hv
  · positivity
  · rw [sqrt_eq_zero_of_nonpos hv, mul_zero]

/-- **No solution carries more current**: `K ≤ 4 V_d^{3/2}/(9d²)`. -/
theorem IsSpaceChargeSolution.le_limit (h : IsSpaceChargeSolution K d Vd V V') (hd : 0 < d) :
    K ≤ 4 * (Vd * √Vd) / (9 * d ^ 2) := by
  rcases lt_or_ge K 0 with hK | hK
  · exact hK.le.trans (div_nonneg (mul_nonneg (by norm_num) (mul_sqrt_self_nonneg Vd))
      (by positivity))
  have le := h.le_rpow hd hK
  have l0 : 0 ≤ 3 / 2 * √K * d := by positivity
  have Vd0 : 0 ≤ Vd := by
    have half : d / 2 ∈ Ioo 0 d := ⟨half_pos hd, half_lt_self hd⟩
    have mono := monotoneOn_of_hasDerivAt_Ioo h.continuousOn h.hasDerivAt fun x hx => by
      rw [h.deriv_eq hd hK (Ioo_subset_Icc_self hx)]
      exact sqrt_nonneg _
    have := mono (Ioo_subset_Icc_self half) (right_mem_Icc.2 hd.le) half.2.le
    rw [h.anode] at this
    exact (h.pos _ half).le.trans this
  have sq := pow_le_pow_left₀ l0 le 2
  rw [sq_rpow_three_quarters Vd0, mul_pow, mul_pow, sq_sqrt hK] at sq
  rw [le_div_iff₀ (by positivity)]
  linear_combination 4 * sq

/-- **Without field at the cathode** the current has the limiting value and the potential is
`V_d (x/d)^{4/3}`. -/
theorem IsSpaceChargeSolution.eq_childVoltage (h : IsSpaceChargeSolution K d Vd V V') (hd : 0 < d)
    (field : V' 0 = 0) :
    K = 4 * (Vd * √Vd) / (9 * d ^ 2) ∧ ∀ x ∈ Icc 0 d, V x = childVoltage d Vd x := by
  -- without field at the cathode the first integral requires `K ≥ 0`
  have hK : 0 ≤ K := by
    have half : d / 2 ∈ Ioo 0 d := ⟨half_pos hd, half_lt_self hd⟩
    have sq := h.sq_deriv (Ioo_subset_Icc_self half)
    rw [field, zero_pow two_ne_zero, zero_add] at sq
    have := nonneg_of_mul_nonneg_left (sq ▸ sq_nonneg _) (sqrt_pos.2 (h.pos _ half))
    linarith
  have nonneg : ∀ x ∈ Icc 0 d, 0 ≤ V x := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, h.cathode]
    rcases hx.2.eq_or_lt with h1 | h1
    · have mono := monotoneOn_of_hasDerivAt_Ioo h.continuousOn h.hasDerivAt fun y hy => by
        rw [h.deriv_eq hd hK (Ioo_subset_Icc_self hy)]
        exact sqrt_nonneg _
      have := mono (left_mem_Icc.2 hd.le) hx hx.1
      rwa [h.cathode] at this
    · exact (h.pos x ⟨h0, h1⟩).le
  -- `V^{3/4}` grows linearly
  have linear : ∀ x ∈ Icc 0 d, V x ^ (3 / 4 : ℝ) = 3 / 2 * √K * x := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, h.cathode, zero_rpow (by norm_num), mul_zero]
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope
      (fun y => V y ^ (3 / 4 : ℝ) - 3 / 2 * √K * y) (fun _ => 0) h0
      ((continuousOn_rpow_sub h _).mono (Icc_subset_Icc_right hx.2)) fun y hy => by
        have hy' : y ∈ Ioo 0 d := ⟨hy.1, hy.2.trans_le hx.2⟩
        refine (h.hasDerivAt_rpow hy').congr_deriv ?_
        rw [h.deriv_eq hd hK (Ioo_subset_Icc_self hy'), field, zero_pow two_ne_zero, zero_add,
          rpow_slope K hK (h.pos y hy'), sub_self]
    rw [eq_comm, div_eq_zero_iff, sub_zero] at e
    have := e.resolve_right h0.ne'
    rw [h.cathode, zero_rpow (by norm_num), mul_zero, sub_zero] at this
    linarith
  have Vd0 : 0 ≤ Vd := h.anode ▸ nonneg d (right_mem_Icc.2 hd.le)
  have top := linear d (right_mem_Icc.2 hd.le)
  rw [h.anode] at top
  refine ⟨?_, fun x hx => ?_⟩
  · have sq := congrArg (· ^ 2) top
    simp only [sq_rpow_three_quarters Vd0, mul_pow, sq_sqrt hK] at sq
    rw [eq_div_iff (by positivity)]
    linear_combination -4 * sq
  · have v := nonneg x hx
    have ratio : V x ^ (3 / 4 : ℝ) = Vd ^ (3 / 4 : ℝ) * (x / d) := by
      rw [linear x hx, top]
      field_simp
    have back : ∀ y : ℝ, 0 ≤ y → (y ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = y := fun y hy => by
      rw [← rpow_mul hy, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, rpow_one]
    have := congrArg (· ^ (4 / 3 : ℝ)) ratio
    rwa [mul_rpow (rpow_nonneg Vd0 _) (div_nonneg hx.1 hd.le), back _ v, back _ Vd0] at this

/-- **The solution exists**: `V_d (x/d)^{4/3}` solves the equation with the limiting `K`, without
field at the cathode. -/
theorem isSpaceChargeSolution_childVoltage (hd : 0 < d) (hVd : 0 < Vd) :
    IsSpaceChargeSolution (4 * (Vd * √Vd) / (9 * d ^ 2)) d Vd (childVoltage d Vd)
      (fun x => 4 / 3 * (Vd / d) * (x / d) ^ (1 / 3 : ℝ)) := by
  have d1 : ∀ x, HasDerivAt (childVoltage d Vd) (4 / 3 * (Vd / d) * (x / d) ^ (1 / 3 : ℝ)) x := by
    intro x
    have a := (((hasDerivAt_id x).div_const d).rpow_const (p := 4 / 3)
      (Or.inr (by norm_num))).const_mul Vd
    refine a.congr_deriv ?_
    rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num, id_eq]
    ring
  have pos : ∀ x ∈ Ioo 0 d, 0 < childVoltage d Vd x := fun x hx =>
    mul_pos hVd (rpow_pos_of_pos (div_pos hx.1 hd) _)
  refine
    { continuousOn := (continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt).continuousOn
      continuousOn_deriv := (continuous_const.mul
        ((continuous_id.div_const d).rpow_const fun _ => Or.inr (by norm_num))).continuousOn
      hasDerivAt := fun x _ => d1 x
      hasDerivAt_deriv := fun x hx => ?_
      cathode := by rw [childVoltage, zero_div, zero_rpow (by norm_num), mul_zero]
      anode := by rw [childVoltage, div_self hd.ne', one_rpow, mul_one]
      pos := pos }
  have r : 0 < x / d := div_pos hx.1 hd
  have a := (((hasDerivAt_id x).div_const d).rpow_const (p := 1 / 3)
    (Or.inl r.ne')).const_mul (4 / 3 * (Vd / d))
  refine a.congr_deriv ?_
  have root : √(childVoltage d Vd x) = √Vd * (x / d) ^ (2 / 3 : ℝ) := by
    rw [childVoltage, sqrt_mul hVd.le, sqrt_eq_rpow ((x / d) ^ (4 / 3 : ℝ)), ← rpow_mul r.le]
    norm_num
  have e : (x / d) ^ (1 / 3 - 1 : ℝ) = ((x / d) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← rpow_neg r.le]
    norm_num
  have s := sqrt_pos.2 hVd
  have p := rpow_pos_of_pos r (2 / 3)
  rw [root, id_eq, e]
  field_simp
  ring

/-! ### The electrons -/

/-- **The stationary flow of electrons** of the mass `m` and the charge `-e` from the cathode to
the anode: the potential `V`, the field `V'`, the velocity `v` and the magnitude `ρ` of the charge
density, with the current density `j`. -/
structure IsSpaceChargeFlow (e m ε0 j d Vd : ℝ) (V V' v ρ : ℝ → ℝ) : Prop where
  /-- The potential is continuous up to the electrodes. -/
  continuousOn : ContinuousOn V (Icc 0 d)
  /-- So is the field. -/
  continuousOn_deriv : ContinuousOn V' (Icc 0 d)
  /-- `V'` is the derivative of `V`. -/
  hasDerivAt : ∀ x ∈ Ioo 0 d, HasDerivAt V (V' x) x
  /-- Poisson's equation `V'' = ρ/ε₀`. -/
  poisson : ∀ x ∈ Ioo 0 d, HasDerivAt V' (ρ x / ε0) x
  /-- The electrons move towards the anode. -/
  velocity_pos : ∀ x ∈ Ioo 0 d, 0 < v x
  /-- They started at rest: `½mv² = eV`. -/
  energy : ∀ x ∈ Ioo 0 d, m * v x ^ 2 / 2 = e * V x
  /-- The same current crosses every plane: `ρv = j`. -/
  current : ∀ x ∈ Ioo 0 d, ρ x * v x = j
  /-- The cathode. -/
  cathode : V 0 = 0
  /-- The anode. -/
  anode : V d = Vd

/-- The coefficient `(4ε₀/9) √(2e/m)` of the law of Child and Langmuir. -/
noncomputable def childCoefficient (e m ε0 : ℝ) : ℝ := 4 * ε0 / 9 * √(2 * e / m)

variable {e m ε0 j : ℝ} {v ρ : ℝ → ℝ}

/-- The flow solves `V'' = K/√V` with `K = (j/ε₀) √(m/(2e))`. -/
theorem IsSpaceChargeFlow.isSpaceChargeSolution (h : IsSpaceChargeFlow e m ε0 j d Vd V V' v ρ)
    (he : 0 < e) (hm : 0 < m) :
    IsSpaceChargeSolution (j / ε0 * √(m / (2 * e))) d Vd V V' := by
  have pos : ∀ x ∈ Ioo 0 d, 0 < V x := fun x hx => by
    refine pos_of_mul_pos_right ?_ he.le
    rw [← h.energy x hx]
    have := h.velocity_pos x hx
    positivity
  refine { h with pos := pos, hasDerivAt_deriv := fun x hx => ?_ }
  refine (h.poisson x hx).congr_deriv ?_
  have v0 := h.velocity_pos x hx
  have V0 := pos x hx
  have speed : v x = √(V x) / √(m / (2 * e)) := by
    rw [← sqrt_div V0.le, eq_comm, sqrt_eq_iff_eq_sq (by positivity) v0.le]
    have en := h.energy x hx
    field_simp
    linear_combination -2 * en
  have s : 0 < √(m / (2 * e)) := sqrt_pos.2 (by positivity)
  have sV := sqrt_pos.2 V0
  rw [← h.current x hx, speed]
  field_simp

private theorem current_eq_coefficient (he : 0 < e) (hm : 0 < m) (hε : ε0 ≠ 0) (j : ℝ) :
    j = ε0 * √(2 * e / m) * (j / ε0 * √(m / (2 * e))) := by
  have one : √(2 * e / m) * √(m / (2 * e)) = 1 := by
    rw [← sqrt_mul (by positivity), show 2 * e / m * (m / (2 * e)) = 1 by field_simp, sqrt_one]
  rw [show ε0 * √(2 * e / m) * (j / ε0 * √(m / (2 * e)))
      = ε0 * (j / ε0) * (√(2 * e / m) * √(m / (2 * e))) by ring, one, mul_one,
    mul_div_cancel₀ _ hε]

/-- **The law of Child and Langmuir**: no stationary flow between the electrodes carries more than
`(4ε₀/9) √(2e/m) V_d^{3/2}/d²`. -/
theorem IsSpaceChargeFlow.current_le (h : IsSpaceChargeFlow e m ε0 j d Vd V V' v ρ) (he : 0 < e)
    (hm : 0 < m) (hε : 0 < ε0) (hd : 0 < d) :
    j ≤ childCoefficient e m ε0 * (Vd * √Vd) / d ^ 2 := by
  have le := (h.isSpaceChargeSolution he hm).le_limit hd
  refine (current_eq_coefficient he hm hε.ne' j).trans_le
    ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq ?_)
  unfold childCoefficient
  ring

/-- **Without field at the cathode** the current is exactly this, and `V = V_d (x/d)^{4/3}`. -/
theorem IsSpaceChargeFlow.current_eq (h : IsSpaceChargeFlow e m ε0 j d Vd V V' v ρ) (he : 0 < e)
    (hm : 0 < m) (hε : 0 < ε0) (hd : 0 < d) (field : V' 0 = 0) :
    j = childCoefficient e m ε0 * (Vd * √Vd) / d ^ 2
      ∧ ∀ x ∈ Icc 0 d, V x = childVoltage d Vd x := by
  obtain ⟨value, shape⟩ := (h.isSpaceChargeSolution he hm).eq_childVoltage hd field
  refine ⟨?_, shape⟩
  refine (current_eq_coefficient he hm hε.ne' j).trans ?_
  rw [value, childCoefficient]
  ring

/-- **The flow exists**: with the potential of Child and Langmuir and the limiting current. -/
theorem exists_isSpaceChargeFlow (he : 0 < e) (hm : 0 < m) (hε : 0 < ε0) (hd : 0 < d)
    (hVd : 0 < Vd) :
    ∃ V V' v ρ, IsSpaceChargeFlow e m ε0 (childCoefficient e m ε0 * (Vd * √Vd) / d ^ 2) d Vd
      V V' v ρ := by
  set j := childCoefficient e m ε0 * (Vd * √Vd) / d ^ 2 with hj
  have sol := isSpaceChargeSolution_childVoltage hd hVd
  have K : j / ε0 * √(m / (2 * e)) = 4 * (Vd * √Vd) / (9 * d ^ 2) := by
    have one : √(2 * e / m) * √(m / (2 * e)) = 1 := by
      rw [← sqrt_mul (by positivity), show 2 * e / m * (m / (2 * e)) = 1 by field_simp,
        sqrt_one]
    rw [hj, childCoefficient]
    field_simp
    linear_combination one
  set v := fun x => √(2 * e * childVoltage d Vd x / m) with hv
  have v0 : ∀ x ∈ Ioo 0 d, 0 < v x := fun x hx => by
    have := sol.pos x hx
    exact sqrt_pos.2 (by positivity)
  refine ⟨_, _, v, fun x => j / v x,
    { continuousOn := sol.continuousOn
      continuousOn_deriv := sol.continuousOn_deriv
      hasDerivAt := sol.hasDerivAt
      poisson := fun x hx => ?_
      velocity_pos := v0
      energy := fun x hx => ?_
      current := fun x hx => div_mul_cancel₀ _ (v0 x hx).ne'
      cathode := sol.cathode
      anode := sol.anode }⟩
  · refine (sol.hasDerivAt_deriv x hx).congr_deriv ?_
    have V0 := sol.pos x hx
    have speed : v x = √(childVoltage d Vd x) / √(m / (2 * e)) := by
      rw [← sqrt_div V0.le, hv]
      dsimp only
      congr 1
      field_simp
    have s : 0 < √(m / (2 * e)) := sqrt_pos.2 (by positivity)
    have sV := sqrt_pos.2 V0
    rw [← K, speed]
    field_simp
  · have V0 := sol.pos x hx
    simp only [hv]
    rw [sq_sqrt (by positivity)]
    field_simp

/-- **The coefficient for electrons in SI units** is `2.33` to `2.34 · 10⁻⁶ A/V^{3/2}`. -/
theorem childCoefficient_si :
    childCoefficient 1.602176634e-19 9.1093837e-31 8.8541878128e-12
      ∈ Ioo (2.33e-6 : ℝ) 2.34e-6 := by
  have lo : (593000 : ℝ) < √(2 * 1.602176634e-19 / 9.1093837e-31) := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hi : √(2 * 1.602176634e-19 / 9.1093837e-31) < (593200 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  unfold childCoefficient
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left lo (by norm_num))
    norm_num
  · refine (mul_lt_mul_of_pos_left hi (by norm_num)).trans ?_
    norm_num

end PhysicsMath.CondensedMatter.ElectronEmission
