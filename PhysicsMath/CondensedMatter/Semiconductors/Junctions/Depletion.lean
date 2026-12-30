module

public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Abrupt

/-!
# The depletion approximation and its error

Schottky's approximation of an abrupt junction: there are no carriers in a layer
`-x_p < x < x_n` around the junction, and the crystal is neutral outside. Then the field vanishes at
both edges, `N_a x_p = N_d x_n`, and for the voltage `V` across the layer its width and the field at
the junction are

`W² = 2ϵ V (N_a + N_d)/(e N_a N_d)`, `E_m² = 2 e V N_a N_d/(ϵ (N_a + N_d))`.

The charge `e N_d x_n` per area gives the capacitance `ϵ/W`, so `1/C²` is linear in `V`. Without
an external voltage `V` is the built-in voltage `V_bi`, with a reverse voltage `V_bi - V`.

**The error**, for the symmetric junction, where Poisson's equation can be solved at `x = 0`:
the exact field satisfies `E² = E_m²(V_bi - (2T/e) tanh(u_b/2))`, that is
`E²/E_m² = 1 - tanh(u_b/2)/u_b`: the well-known correction `V_bi → V_bi - 2T/e`, up to an
exponentially small term.

## Physical assumptions
- Poisson's equation; the doping is abrupt and all dopants are ionized.
- **The depletion approximation** (Schottky): an approximation, whose error at the junction is
  given below for the symmetric case.
- With a voltage `V`, the layer holds the voltage `V_bi - V`: the quasi-equilibrium of the two
  sides, an input.

## Main definitions
- `depletionCharge`, `IsDepletionSolution`, `depletionWidth`

## Main results
- `IsDepletionSolution.width_sq`, `IsDepletionSolution.field_sq`
- `exists_isDepletionSolution`
- `hasDerivAt_depletionCharge`: the capacitance is `ϵ/W`
- `inverse_capacitance_sq`
- `symmetric_junction_field_sq`: **the error of the depletion approximation**

## References
- W. Schottky, *Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter*, Z. Phys.
  **113**, 367 (1939)
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter
open scoped Topology

/-- The charge density in the depletion approximation: `-e N_a` on `(-x_p, 0]`, `e N_d` on
`(0, x_n]`, zero elsewhere. -/
noncomputable def depletionCharge (e Na Nd xp xn : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then (if -xp < x then -(e * Na) else 0) else (if x ≤ xn then e * Nd else 0)

/-- A potential `φ` of the depletion layer `[-x_p, x_n]` with the voltage `V` across it: Gauss's
law, no field in the neutral regions, and the potential difference `V`. -/
structure IsDepletionSolution (e ϵ Na Nd xp xn V : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The layer has a nonnegative width on the p side. -/
  xp_nonneg : 0 ≤ xp
  /-- The layer has a nonnegative width on the n side. -/
  xn_nonneg : 0 ≤ xn
  /-- The potential has a field everywhere. -/
  differentiable : Differentiable ℝ φ
  /-- Gauss's law: the field `-φ'` grows by the charge divided by `ϵ`. -/
  gauss : ∀ x y, -deriv φ y - -deriv φ x = ∫ t in x..y, depletionCharge e Na Nd xp xn t / ϵ
  /-- No field at the edge of the neutral p region. -/
  left : deriv φ (-xp) = 0
  /-- No field at the edge of the neutral n region. -/
  right : deriv φ xn = 0
  /-- The voltage across the layer. -/
  voltage : φ xn - φ (-xp) = V

/-- The width `W = √(2ϵ V (N_a + N_d)/(e N_a N_d))` of the depletion layer. -/
noncomputable def depletionWidth (e ϵ Na Nd V : ℝ) : ℝ :=
  √(2 * ϵ * V * (Na + Nd) / (e * Na * Nd))

variable {e ϵ Na Nd xp xn V : ℝ} {φ : ℝ → ℝ}

private theorem intervalIntegrable_depletionCharge (e ϵ Na Nd xp xn x y : ℝ) :
    IntervalIntegrable (fun t => depletionCharge e Na Nd xp xn t / ϵ) volume x y := by
  have m : Measurable fun t => depletionCharge e Na Nd xp xn t := by
    unfold depletionCharge
    exact Measurable.ite measurableSet_Iic
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  refine (intervalIntegrable_const (c := (|e * Na| + |e * Nd|) / |ϵ|)).mono_fun'
    (m.div_const ϵ).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  dsimp only
  rw [norm_div, norm_eq_abs, norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := abs_nonneg (e * Na)
  have h2 := abs_nonneg (e * Nd)
  unfold depletionCharge
  split_ifs <;> (try rw [abs_neg]) <;> (try rw [abs_zero]) <;> linarith

private theorem integral_left {x : ℝ} (hx : x ∈ Icc (-xp) 0) :
    ∫ t in (-xp)..x, depletionCharge e Na Nd xp xn t / ϵ = -(e * Na) / ϵ * (x + xp) := by
  have h : ∫ t in (-xp)..x, depletionCharge e Na Nd xp xn t / ϵ
      = ∫ _ in (-xp)..x, -(e * Na) / ϵ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hx.1] at ht
    rw [depletionCharge, ite_eq_left (ht.2.trans hx.2), ite_eq_left ht.1]
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, mul_comm]

private theorem integral_right {x : ℝ} (hx : x ∈ Icc 0 xn) :
    ∫ t in (0 : ℝ)..x, depletionCharge e Na Nd xp xn t / ϵ = e * Nd / ϵ * x := by
  have h : ∫ t in (0 : ℝ)..x, depletionCharge e Na Nd xp xn t / ϵ
      = ∫ _ in (0 : ℝ)..x, e * Nd / ϵ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hx.1] at ht
    rw [depletionCharge, ite_eq_right (not_le.2 ht.1), ite_eq_left (ht.2.trans hx.2)]
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- The field in the two halves of the layer. -/
private theorem IsDepletionSolution.deriv_left (h : IsDepletionSolution e ϵ Na Nd xp xn V φ)
    {x : ℝ} (hx : x ∈ Icc (-xp) 0) : deriv φ x = e * Na / ϵ * (x + xp) := by
  have := h.gauss (-xp) x
  rw [h.left, integral_left hx] at this
  linear_combination -this

private theorem IsDepletionSolution.deriv_right (h : IsDepletionSolution e ϵ Na Nd xp xn V φ)
    {x : ℝ} (hx : x ∈ Icc 0 xn) : deriv φ x = e * Na / ϵ * xp - e * Nd / ϵ * x := by
  have h0 := h.deriv_left (right_mem_Icc.2 (neg_nonpos.2 h.xp_nonneg))
  have := h.gauss 0 x
  rw [integral_right hx, h0, zero_add] at this
  linear_combination -this

/-- **Neutrality of the layer**: `N_a x_p = N_d x_n`. -/
theorem IsDepletionSolution.neutral (h : IsDepletionSolution e ϵ Na Nd xp xn V φ) (he : e ≠ 0)
    (hϵ : ϵ ≠ 0) : Na * xp = Nd * xn := by
  have := h.deriv_right (right_mem_Icc.2 h.xn_nonneg)
  rw [h.right] at this
  have zero : e / ϵ * (Na * xp - Nd * xn) = 0 := by linear_combination -this
  exact sub_eq_zero.1 ((mul_eq_zero.1 zero).resolve_left (div_ne_zero he hϵ))

private theorem IsDepletionSolution.voltage_eq (h : IsDepletionSolution e ϵ Na Nd xp xn V φ)
    (he : e ≠ 0) (hϵ : ϵ ≠ 0) : V = e * (Na * xp ^ 2 + Nd * xn ^ 2) / (2 * ϵ) := by
  have n := h.neutral he hϵ
  have left : φ 0 - φ (-xp) = e * Na / ϵ * (xp ^ 2 / 2) := by
    have d : ∀ x ∈ uIcc (-xp) 0, HasDerivAt φ (e * Na / ϵ * (x + xp)) x := by
      intro x hx
      rw [uIcc_of_le (neg_nonpos.2 h.xp_nonneg)] at hx
      exact h.deriv_left hx ▸ (h.differentiable x).hasDerivAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x), integral_id, neg_add_cancel,
      zero_add]
    ring
  have right : φ xn - φ 0 = e * Na / ϵ * xp * xn - e * Nd / ϵ * (xn ^ 2 / 2) := by
    have d : ∀ x ∈ uIcc 0 xn, HasDerivAt φ (e * Na / ϵ * xp - e * Nd / ϵ * x) x := by
      intro x hx
      rw [uIcc_of_le h.xn_nonneg] at hx
      exact h.deriv_right hx ▸ (h.differentiable x).hasDerivAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  have v : V = (φ xn - φ 0) + (φ 0 - φ (-xp)) := by
    rw [← h.voltage]
    ring
  have m : e * Na / ϵ * xp * xn = e * Nd / ϵ * xn ^ 2 := by
    rw [show e * Na / ϵ * xp * xn = e / ϵ * (Na * xp) * xn by ring, n]
    ring
  rw [v, left, right, m]
  ring

/-- **The width of the depletion layer**: `W² = 2ϵ V (N_a + N_d)/(e N_a N_d)`. -/
theorem IsDepletionSolution.width_sq (h : IsDepletionSolution e ϵ Na Nd xp xn V φ) (he : e ≠ 0)
    (hϵ : ϵ ≠ 0) (hNa : Na ≠ 0) (hNd : Nd ≠ 0) :
    (xp + xn) ^ 2 = 2 * ϵ * V * (Na + Nd) / (e * Na * Nd) := by
  have n := h.neutral he hϵ
  have v := h.voltage_eq he hϵ
  have e1 : (Na + Nd) * (Na * xp ^ 2 + Nd * xn ^ 2) = Na * Nd * (xp + xn) ^ 2 := by
    linear_combination (Na * xp - Nd * xn) * n
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero he hNa) hNd), v]
  field_simp
  linear_combination -e1

/-- **The field at the junction**: `E_m² = 2 e V N_a N_d/(ϵ (N_a + N_d))`. -/
theorem IsDepletionSolution.field_sq (h : IsDepletionSolution e ϵ Na Nd xp xn V φ) (he : e ≠ 0)
    (hϵ : ϵ ≠ 0) (hNa : Na ≠ 0) (hNd : Nd ≠ 0) (hN : Na + Nd ≠ 0) :
    deriv φ 0 ^ 2 = 2 * e * V * Na * Nd / (ϵ * (Na + Nd)) := by
  have n := h.neutral he hϵ
  have w := h.width_sq he hϵ hNa hNd
  have d := h.deriv_left (right_mem_Icc.2 (neg_nonpos.2 h.xp_nonneg))
  rw [zero_add] at d
  have e1 : (Na + Nd) * xp = Nd * (xp + xn) := by linear_combination n
  have e2 : xp = Nd * (xp + xn) / (Na + Nd) := by
    rw [← e1, mul_div_cancel_left₀ _ hN]
  rw [d, e2, mul_pow, div_pow (Nd * (xp + xn)), mul_pow Nd, w]
  field_simp

/-- **The depletion layer exists** for every voltage `V ≥ 0`, with `x_p = N_d W/(N_a + N_d)` and
`x_n = N_a W/(N_a + N_d)`. -/
theorem exists_isDepletionSolution (he : 0 < e) (hϵ : 0 < ϵ) (hNa : 0 < Na) (hNd : 0 < Nd)
    (hV : 0 ≤ V) :
    ∃ φ, IsDepletionSolution e ϵ Na Nd (Nd * depletionWidth e ϵ Na Nd V / (Na + Nd))
      (Na * depletionWidth e ϵ Na Nd V / (Na + Nd)) V φ := by
  set W := depletionWidth e ϵ Na Nd V with hW
  have W0 : 0 ≤ W := sqrt_nonneg _
  have W2 : W ^ 2 = 2 * ϵ * V * (Na + Nd) / (e * Na * Nd) := by
    refine sq_sqrt (div_nonneg ?_ (by positivity))
    exact mul_nonneg (mul_nonneg (by positivity) hV) (by positivity)
  set xp := Nd * W / (Na + Nd) with hxp'
  set xn := Na * W / (Na + Nd) with hxn
  have xp0 : 0 ≤ xp := by positivity
  have xn0 : 0 ≤ xn := by positivity
  have neutral : Na * xp = Nd * xn := by
    rw [hxp', hxn]
    ring
  -- the derivative of the potential
  set F : ℝ → ℝ := fun x => if x ≤ 0 then e * Na / ϵ * max 0 (x + xp)
    else e * Nd / ϵ * max 0 (xn - x) with hF
  have join : e * Na / ϵ * max 0 (0 + xp) = e * Nd / ϵ * max 0 (xn - 0) := by
    rw [zero_add, sub_zero, max_eq_right xp0, max_eq_right xn0]
    linear_combination e / ϵ * neutral
  have cont : Continuous F := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun x hx => ?_
    rw [hx]
    exact join
  set φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, F t with hφ
  have dφ : ∀ x, HasDerivAt φ (F x) x := fun x => (cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have deriv_φ : deriv φ = F := funext fun x => (dφ x).deriv
  have dF : ∀ x, x ∉ ({-xp, 0, xn} : Set ℝ) →
      HasDerivAt (fun y => -F y) (depletionCharge e Na Nd xp xn x / ϵ) x := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have linear : ∀ (c d : ℝ) (G : ℝ → ℝ), (∀ᶠ y in 𝓝 x, -G y = c * y + d) →
        HasDerivAt (fun y => -G y) c x := by
      intro c d G hG
      have := ((hasDerivAt_id x).const_mul c).add_const d
      rw [mul_one] at this
      exact this.congr_of_eventuallyEq hG
    rcases Ne.lt_or_gt h2 with h2 | h2
    · rw [depletionCharge, ite_eq_left h2.le]
      rcases Ne.lt_or_gt h1 with h1 | h1
      · rw [ite_eq_right (not_lt.2 h1.le), zero_div]
        refine linear 0 0 F ?_
        filter_upwards [Iio_mem_nhds h1, Iio_mem_nhds h2] with y hy hy0
        have : y + xp ≤ 0 := by linarith [show y < -xp from hy]
        simp only [hF, ite_eq_left (le_of_lt (show y < 0 from hy0)), max_eq_left this]
        ring
      · rw [ite_eq_left h1, neg_div]
        rw [show -(e * Na / ϵ) = -(e * Na / ϵ) from rfl]
        refine linear _ (-(e * Na / ϵ) * xp) F ?_
        filter_upwards [Ioi_mem_nhds h1, Iio_mem_nhds h2] with y hy hy0
        have : 0 ≤ y + xp := by linarith [show -xp < y from hy]
        simp only [hF, ite_eq_left (le_of_lt (show y < 0 from hy0)), max_eq_right this]
        ring
    · rw [depletionCharge, ite_eq_right (not_le.2 h2)]
      rcases Ne.lt_or_gt h3 with h3 | h3
      · rw [ite_eq_left h3.le]
        refine linear _ (-(e * Nd / ϵ) * xn) F ?_
        filter_upwards [Ioi_mem_nhds h2, Iio_mem_nhds h3] with y hy hyn
        have : 0 ≤ xn - y := by linarith [show y < xn from hyn]
        simp only [hF, ite_eq_right (not_le.2 (show 0 < y from hy)), max_eq_right this]
        ring
      · rw [ite_eq_right (not_le.2 h3), zero_div]
        refine linear 0 0 F ?_
        filter_upwards [Ioi_mem_nhds h2, Ioi_mem_nhds h3] with y hy hyn
        have : xn - y ≤ 0 := by linarith [show xn < y from hyn]
        simp only [hF, ite_eq_right (not_le.2 (show 0 < y from hy)), max_eq_left this]
        ring
  refine ⟨φ, xp0, xn0, fun x => (dφ x).differentiableAt, fun x y => ?_, ?_, ?_, ?_⟩
  · rw [deriv_φ]
    exact (integral_eq_of_hasDerivAt_off_countable (fun y => -F y) _
      (s := {-xp, 0, xn}) (by simp) cont.neg.continuousOn (fun t ht => dF t ht.2)
      (intervalIntegrable_depletionCharge _ _ _ _ _ _ _ _)).symm
  · rw [deriv_φ]
    simp only [hF, ite_eq_left (neg_nonpos.2 xp0), neg_add_cancel, max_self, mul_zero]
  · rw [deriv_φ]
    rcases xn0.lt_or_eq with h | h
    · simp only [hF, ite_eq_right (not_le.2 h), sub_self, max_self, mul_zero]
    · have : xp = 0 := by
        have := neutral
        rw [← h, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hNa.ne'
      simp only [hF, ← h, ite_eq_left (le_refl (0 : ℝ)), this, add_zero, max_self, mul_zero]
  · have left : φ 0 - φ (-xp) = e * Na / ϵ * (xp ^ 2 / 2) := by
      have d : ∀ x ∈ uIcc (-xp) 0, HasDerivAt φ (e * Na / ϵ * (x + xp)) x := by
        intro x hx
        rw [uIcc_of_le (neg_nonpos.2 xp0)] at hx
        have : F x = e * Na / ϵ * (x + xp) := by
          simp only [hF, ite_eq_left hx.2, max_eq_right (show 0 ≤ x + xp by linarith [hx.1])]
        exact this ▸ dφ x
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt d
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (fun x => x), integral_id, neg_add_cancel,
        zero_add]
      ring
    have right : φ xn - φ 0 = e * Nd / ϵ * (xn ^ 2 / 2) := by
      have d : ∀ x ∈ uIcc 0 xn, HasDerivAt φ (e * Nd / ϵ * (xn - x)) x := by
        intro x hx
        rw [uIcc_of_le xn0] at hx
        have : F x = e * Nd / ϵ * (xn - x) := by
          rcases hx.1.lt_or_eq with h | h
          · simp only [hF, ite_eq_right (not_le.2 h),
              max_eq_right (show 0 ≤ xn - x by linarith [hx.2])]
          · rw [← h]
            simp only [hF, ite_eq_left (le_refl (0 : ℝ))]
            rw [join, sub_zero, max_eq_right xn0]
        exact this ▸ dφ x
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt d
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x), integral_id, sub_self, sub_zero]
      ring
    rw [show φ xn - φ (-xp) = (φ xn - φ 0) + (φ 0 - φ (-xp)) by ring, left, right]
    have sum : e * Nd / ϵ * (xn ^ 2 / 2) + e * Na / ϵ * (xp ^ 2 / 2)
        = e * Na * Nd * W ^ 2 / (2 * ϵ * (Na + Nd)) := by
      have : Na + Nd ≠ 0 := by positivity
      rw [hxp', hxn]
      field_simp
    rw [sum, W2]
    have : Na + Nd ≠ 0 := by positivity
    have := he.ne'
    have := hNa.ne'
    have := hNd.ne'
    field_simp

/-- **The capacitance of a junction is `ϵ/W`**: the charge `e N_d x_n` per area grows with the
voltage across the layer by `ϵ/W` per volt. -/
theorem hasDerivAt_depletionCharge (he : 0 < e) (hϵ : 0 < ϵ) (hNa : 0 < Na) (hNd : 0 < Nd)
    (hV : 0 < V) :
    HasDerivAt (fun V => e * Nd * (Na * depletionWidth e ϵ Na Nd V / (Na + Nd)))
      (ϵ / depletionWidth e ϵ Na Nd V) V := by
  set k := 2 * ϵ * (Na + Nd) / (e * Na * Nd) with hk
  have k0 : 0 < k := by positivity
  have width : ∀ V, depletionWidth e ϵ Na Nd V = √(k * V) := fun V => by
    rw [depletionWidth, hk]
    ring_nf
  simp only [width]
  have pos : 0 < k * V := mul_pos k0 hV
  have d := ((((hasDerivAt_id V).const_mul k).sqrt pos.ne').const_mul Na).div_const (Na + Nd)
    |>.const_mul (e * Nd)
  refine d.congr_deriv ?_
  have s := (sqrt_pos.2 pos).ne'
  have s2 := sq_sqrt pos.le
  simp only [id_eq, mul_one]
  have := he.ne'
  have := hNa.ne'
  have := hNd.ne'
  field_simp
  rw [hk]
  field_simp

/-- **`1/C²` is linear in the voltage**: with `C = ϵ/W` and the voltage `V_bi - V` across the
layer, `1/C² = 2 (V_bi - V)(N_a + N_d)/(e ϵ N_a N_d)`. -/
theorem inverse_capacitance_sq (he : 0 < e) (hϵ : 0 < ϵ) (hNa : 0 < Na) (hNd : 0 < Nd) {Vbi : ℝ}
    (hV : V ≤ Vbi) :
    (ϵ / depletionWidth e ϵ Na Nd (Vbi - V))⁻¹ ^ 2
      = 2 * (Vbi - V) * (Na + Nd) / (e * ϵ * Na * Nd) := by
  have h0 : 0 ≤ 2 * ϵ * (Vbi - V) * (Na + Nd) / (e * Na * Nd) :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hV)) (by positivity))
      (by positivity)
  rw [inv_div, div_pow, depletionWidth, sq_sqrt h0]
  have := he.ne'
  have := hϵ.ne'
  field_simp

/-- **The error of the depletion approximation** for the symmetric junction, `u_n = -u_p = u_b`,
with `N_a = N_d = N = 2 n_i sinh u_b` and `e V_bi = 2 T u_b`: the exact field at the junction
satisfies `E² = E_m²(V_bi - (2T/e) tanh(u_b/2))`, where `E_m²(V) = e V N/ϵ` is the value of the
depletion approximation. -/
theorem symmetric_junction_field_sq {ni T ub : ℝ} (he : 0 < e) (hϵ : 0 < ϵ) (hni : 0 < ni)
    (hT : 0 < T) (hub : 0 < ub) {u : ℝ → ℝ}
    (hu : IsPoissonSolution (2 * ni * e ^ 2 / (ϵ * T)) (abruptDoping ub (-ub)) u)
    (hb : ∃ M, ∀ x, |u x| ≤ M) :
    (T / e * deriv u 0) ^ 2
      = e * (2 * T * ub / e - 2 * T / e * tanh (ub / 2)) * (2 * ni * sinh ub) / ϵ := by
  set a := 2 * ni * e ^ 2 / (ϵ * T) with ha
  have a0 : 0 < a := by positivity
  obtain ⟨v, -, -, -, v0, -, -, vR, -, unique⟩ :=
    existsUnique_abruptJunction (un := ub) (up := -ub) a0 (by linarith)
  have zero : junctionValue ub (-ub) = 0 := by
    rw [junctionValue, cosh_neg, sinh_neg]
    ring_nf
  rw [unique u hu hb, vR 0 le_rfl, v0, zero]
  have G : junctionEnergy ub 0 = 1 - cosh ub + ub * sinh ub := by
    rw [junctionEnergy, cosh_zero]
    ring
  have Gpos := junctionEnergy_pos (ub := ub) hub.ne
  have half : tanh (ub / 2) * sinh ub = cosh ub - 1 := by
    have c := (cosh_pos (ub / 2)).ne'
    have h1 := cosh_two_mul (ub / 2)
    have h2 := sinh_two_mul (ub / 2)
    have h3 := cosh_sq_sub_sinh_sq (ub / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1 h2
    rw [tanh_eq_sinh_div_cosh, h1, h2]
    field_simp
    linear_combination -h3
  rw [mul_pow, sq_sqrt (mul_nonneg (by positivity) Gpos.le), G, ha]
  have h0 := he.ne'
  have h1 := hT.ne'
  have h2 := hϵ.ne'
  field_simp
  linear_combination half

/-- The correction `tanh(u_b/2)` is `1` up to an exponentially small term. -/
theorem abs_one_sub_tanh_half_le (ub : ℝ) : |1 - tanh (ub / 2)| ≤ 2 * exp (-ub) := by
  have c := cosh_pos (ub / 2)
  have e : 1 - tanh (ub / 2) = exp (-(ub / 2)) / cosh (ub / 2) := by
    rw [tanh_eq_sinh_div_cosh, one_sub_div c.ne', cosh_sub_sinh]
  have le : exp (ub / 2) / 2 ≤ cosh (ub / 2) := by
    rw [cosh_eq]
    linarith [exp_pos (-(ub / 2))]
  have e2 : exp (-(ub / 2)) = exp (-ub) * exp (ub / 2) := by
    rw [← exp_add]
    ring_nf
  rw [e, abs_of_pos (div_pos (exp_pos _) c), div_le_iff₀ c, e2]
  have := mul_le_mul_of_nonneg_left le (show 0 ≤ 2 * exp (-ub) by positivity)
  linarith

end PhysicsMath.CondensedMatter.Semiconductors
