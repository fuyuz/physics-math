module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A ferroelectric transition of first order

With a negative quartic term the free energy per volume is `F = α P²/2 - b P⁴/4 + c P⁶/6` with
`b, c > 0`. The global minimum is `P = 0` exactly for `α ≥ α_c = 3 b²/(16 c)`; at `α_c` three
states have the same energy and the polarization jumps from `0` to `P² = 3 b/(4 c)`. A polarized
state is a local minimum exactly for `α < b²/(4 c)` and the unpolarized one exactly for `α > 0`:
between these values each can persist where the other is the stable one (superheating and
supercooling). With `α = a (T - T₀)` the latent heat is `a T_c · 3 b/(8 c)`. For `b = 0` (the
tricritical point) the polarization is `(-α/c)^{1/4}`.

## Physical assumptions
The free energy is an input that describes the material. It is an approximation: the expansion in
`P` is cut off after the sixth order, the polarization is uniform with one component, and
fluctuations are neglected (mean-field theory). The entropy is `-∂F/∂T`, and only `α` depends on
the temperature, linearly.

## Main definitions
- `sexticEnergy`, `sexticMinimum`, `orderedSquare`

## Main results
- `isMinOn_sexticEnergy_zero_iff`, `isMinOn_sexticEnergy_critical_iff`
- `isLocalMin_sexticEnergy_zero_iff`, `isLocalMin_sexticEnergy_iff`,
  `exists_isLocalMin_sexticEnergy_iff`
- `hasDerivWithinAt_sexticMinimum_Iic`, `hasDerivWithinAt_sexticMinimum_Ici`, `latentHeat`
- `isMinOn_tricritical_iff`

## References
- W. Cochran, *Crystal Stability and the Theory of Ferroelectricity*,
  Phys. Rev. Lett. **3**, 412 (1959), doi 10.1103/PhysRevLett.3.412
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

/-- Landau's free energy `α P²/2 - b P⁴/4 + c P⁶/6` of sixth order. -/
noncomputable def sexticEnergy (α b c P : ℝ) : ℝ :=
  α * P ^ 2 / 2 - b * P ^ 4 / 4 + c * P ^ 6 / 6

/-- The equilibrium free energy, the minimum over the polarization. -/
noncomputable def sexticMinimum (α b c : ℝ) : ℝ := ⨅ P, sexticEnergy α b c P

/-- The square `P² = (b + √(b² - 4 α c))/(2 c)` of the polarization of the polarized state. -/
noncomputable def orderedSquare (α b c : ℝ) : ℝ := (b + √(b ^ 2 - 4 * α * c)) / (2 * c)

variable {α b c P : ℝ}

theorem sexticEnergy_zero (α b c : ℝ) : sexticEnergy α b c 0 = 0 := by
  rw [sexticEnergy]
  ring

theorem hasDerivAt_sexticEnergy (α b c P : ℝ) :
    HasDerivAt (sexticEnergy α b c) (P * (α - b * P ^ 2 + c * P ^ 4)) P := by
  refine ((((hasDerivAt_pow 2 P).const_mul α).div_const 2).sub
    (((hasDerivAt_pow 4 P).const_mul b).div_const 4) |>.add
    (((hasDerivAt_pow 6 P).const_mul c).div_const 6)).congr_deriv ?_
  push_cast
  ring

/-- The energy as a perfect square plus the distance from the transition. -/
private theorem sexticEnergy_eq (hc : c ≠ 0) (α b P : ℝ) :
    sexticEnergy α b c P = c / 6 * P ^ 2 * (P ^ 2 - 3 * b / (4 * c)) ^ 2
      + (α - 3 * b ^ 2 / (16 * c)) / 2 * P ^ 2 := by
  rw [sexticEnergy]
  field_simp
  ring

private theorem le_of_min_zero (hb : 0 < b) (hc : 0 < c)
    (h : ∀ Q, 0 ≤ sexticEnergy α b c Q) : 3 * b ^ 2 / (16 * c) ≤ α := by
  have hx : 0 < 3 * b / (4 * c) := by positivity
  have h1 := h (√(3 * b / (4 * c)))
  rw [sexticEnergy_eq hc.ne', Real.sq_sqrt hx.le, sub_self, zero_pow two_ne_zero, mul_zero,
    zero_add] at h1
  have h2 := nonneg_of_mul_nonneg_left h1 hx
  linarith

/-- **The unpolarized state is the global minimum exactly for `α ≥ α_c = 3 b²/(16 c)`.** -/
theorem isMinOn_sexticEnergy_zero_iff (hb : 0 < b) (hc : 0 < c) :
    IsMinOn (sexticEnergy α b c) univ 0 ↔ 3 * b ^ 2 / (16 * c) ≤ α := by
  rw [isMinOn_univ_iff, sexticEnergy_zero]
  refine ⟨le_of_min_zero hb hc, fun h Q => ?_⟩
  rw [sexticEnergy_eq hc.ne']
  have h1 : 0 ≤ α - 3 * b ^ 2 / (16 * c) := sub_nonneg.mpr h
  positivity

/-- **At the transition there are three minima** of the same energy: `P = 0` and
`P² = 3 b/(4 c)`. -/
theorem isMinOn_sexticEnergy_critical_iff (hc : 0 < c) :
    IsMinOn (sexticEnergy (3 * b ^ 2 / (16 * c)) b c) univ P ↔
      P = 0 ∨ P ^ 2 = 3 * b / (4 * c) := by
  have h : ∀ Q, sexticEnergy (3 * b ^ 2 / (16 * c)) b c Q
      = c / 6 * Q ^ 2 * (Q ^ 2 - 3 * b / (4 * c)) ^ 2 := fun Q => by
    rw [sexticEnergy_eq hc.ne', sub_self, zero_div, zero_mul, add_zero]
  have hnn : ∀ Q, 0 ≤ sexticEnergy (3 * b ^ 2 / (16 * c)) b c Q := fun Q => by
    rw [h]
    positivity
  have hmin : IsMinOn (sexticEnergy (3 * b ^ 2 / (16 * c)) b c) univ P ↔
      sexticEnergy (3 * b ^ 2 / (16 * c)) b c P = 0 := by
    rw [isMinOn_univ_iff]
    refine ⟨fun hm => le_antisymm ?_ (hnn P), fun hP Q => hP ▸ hnn Q⟩
    have h0 := hm 0
    rwa [sexticEnergy_zero] at h0
  rw [hmin, h, mul_eq_zero, mul_eq_zero, or_iff_right (by positivity : c / 6 ≠ 0),
    pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- **The unpolarized state is a local minimum exactly for `α > 0`.** -/
theorem isLocalMin_sexticEnergy_zero_iff (hb : 0 < b) (hc : 0 < c) :
    IsLocalMin (sexticEnergy α b c) 0 ↔ 0 < α := by
  have e : ∀ P, sexticEnergy α b c P = P ^ 2 * (α / 2 - b * P ^ 2 / 4 + c * P ^ 4 / 6) :=
    fun P => by rw [sexticEnergy]; ring
  have hcont : Continuous fun P : ℝ => α / 2 - b * P ^ 2 / 4 + c * P ^ 4 / 6 := by fun_prop
  have h0 : α / 2 - b * (0 : ℝ) ^ 2 / 4 + c * (0 : ℝ) ^ 4 / 6 = α / 2 := by ring
  constructor
  · intro h
    refine not_le.mp fun hα => ?_
    -- with `α ≤ 0` small polarizations have a lower energy
    have h1 : ∀ᶠ P in 𝓝[>] (0 : ℝ), P ^ 2 < b / c :=
      nhdsWithin_le_nhds (((continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)
        ).eventually_lt_const (div_pos hb hc))
    obtain ⟨P, ⟨hmin, hsm⟩, hP⟩ := (((h.filter_mono nhdsWithin_le_nhds).and h1).and
      self_mem_nhdsWithin).exists
    have hP' : (0 : ℝ) < P := hP
    rw [sexticEnergy_zero, e] at hmin
    have h2 : c * P ^ 2 < b := by rwa [lt_div_iff₀ hc, mul_comm] at hsm
    have h3 : α / 2 - b * P ^ 2 / 4 + c * P ^ 4 / 6 < 0 := by
      have h4 := mul_lt_mul_of_pos_left h2 (pow_pos hP' 2)
      have h5 : 0 < b * P ^ 2 := mul_pos hb (pow_pos hP' 2)
      linarith
    exact (mul_neg_of_pos_of_neg (pow_pos hP' 2) h3).not_ge hmin
  · intro hα
    filter_upwards [(hcont.tendsto 0).eventually_const_lt
      (show 0 < α / 2 - b * (0 : ℝ) ^ 2 / 4 + c * (0 : ℝ) ^ 4 / 6 by rw [h0]; exact half_pos hα)]
      with P hP
    rw [sexticEnergy_zero, e]
    exact mul_nonneg (sq_nonneg _) hP.le

/-- The change of the energy from a polarized equilibrium, as a function of `P²`. -/
private theorem sexticEnergy_sub {x : ℝ} (hx : α = b * x - c * x ^ 2) (P : ℝ) :
    sexticEnergy α b c P - (α * x / 2 - b * x ^ 2 / 4 + c * x ^ 3 / 6)
      = (P ^ 2 - x) ^ 2 * (c * (P ^ 2 + 2 * x) / 6 - b / 4) := by
  rw [sexticEnergy, hx]
  ring

private theorem sq_eq_of_value (P : ℝ) :
    α * P ^ 2 / 2 - b * (P ^ 2) ^ 2 / 4 + c * (P ^ 2) ^ 3 / 6 = sexticEnergy α b c P := by
  rw [sexticEnergy]
  ring

private theorem orderedSquare_spec (hc : 0 < c) (hα : α ≤ b ^ 2 / (4 * c)) :
    α = b * orderedSquare α b c - c * orderedSquare α b c ^ 2 ∧
      2 * c * orderedSquare α b c - b = √(b ^ 2 - 4 * α * c) := by
  have hd : 0 ≤ b ^ 2 - 4 * α * c := by
    rw [le_div_iff₀ (by positivity)] at hα
    linarith
  have hs := Real.sq_sqrt hd
  unfold orderedSquare
  generalize √(b ^ 2 - 4 * α * c) = s at hs ⊢
  refine ⟨?_, by field_simp; ring⟩
  field_simp
  linear_combination hs

/-- **The polarized local minima**: `P ≠ 0` is a local minimum exactly for `α < b²/(4 c)` with
`P² = (b + √(b² - 4 α c))/(2 c)`. -/
theorem isLocalMin_sexticEnergy_iff (hc : 0 < c) (hP : P ≠ 0) :
    IsLocalMin (sexticEnergy α b c) P ↔
      α < b ^ 2 / (4 * c) ∧ P ^ 2 = orderedSquare α b c := by
  have hP2 : 0 < P ^ 2 := sq_pos_of_ne_zero hP
  constructor
  · intro h
    have h1 := h.hasDerivAt_eq_zero (hasDerivAt_sexticEnergy α b c P)
    have heq : α = b * P ^ 2 - c * (P ^ 2) ^ 2 := by
      have := (mul_eq_zero.mp h1).resolve_left hP
      linear_combination this
    -- curvature: `2 c P² > b`
    have hcurv : b < 2 * c * P ^ 2 := by
      refine not_le.mp fun hle => ?_
      set d : ℝ := P with hd
      -- states with a slightly smaller `P²` are lower
      have ht : Tendsto (fun t : ℝ => (1 - t) * P) (𝓝[>] 0) (𝓝 P) := by
        have h : Continuous fun t : ℝ => (1 - t) * P := by fun_prop
        have h0 := h.tendsto 0
        rw [sub_zero, one_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      obtain ⟨t, hmin, ht0, ht1⟩ := ((ht.eventually h).and h01).exists
      have hx : ((1 - t) * P) ^ 2 < P ^ 2 := by
        rw [mul_pow]
        refine mul_lt_of_lt_one_left hP2 ?_
        exact pow_lt_one₀ (by linarith) (by linarith) two_ne_zero
      have hdiff := sexticEnergy_sub heq ((1 - t) * P)
      rw [sq_eq_of_value] at hdiff
      have h2 : c * (((1 - t) * P) ^ 2 + 2 * P ^ 2) / 6 - b / 4 < 0 := by
        have := mul_lt_mul_of_pos_left hx hc
        linarith
      have h3 := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hx)) h2
      rw [← hdiff] at h3
      exact hmin.not_gt (sub_neg.mp h3)
    have hdisc : b ^ 2 - 4 * α * c = (2 * c * P ^ 2 - b) ^ 2 := by
      rw [heq]
      ring
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      have := pow_pos (sub_pos.mpr hcurv) 2
      linarith
    · rw [orderedSquare, hdisc, Real.sqrt_sq (sub_pos.mpr hcurv).le, add_sub_cancel,
        mul_div_cancel_left₀ _ (by positivity)]
  · rintro ⟨hα, hx⟩
    obtain ⟨h1, h2⟩ := orderedSquare_spec hc hα.le
    rw [← hx] at h1 h2
    have hcurv : 0 < 2 * c * P ^ 2 - b := by
      rw [h2]
      refine Real.sqrt_pos.mpr ?_
      rw [lt_div_iff₀ (by positivity)] at hα
      linarith
    have hcont : Continuous fun Q : ℝ => c * (Q ^ 2 + 2 * P ^ 2) / 6 - b / 4 := by fun_prop
    have h0 : 0 < c * (P ^ 2 + 2 * P ^ 2) / 6 - b / 4 := by linarith
    filter_upwards [(hcont.tendsto P).eventually_const_lt h0] with Q hQ
    have h3 := sexticEnergy_sub h1 Q
    rw [sq_eq_of_value] at h3
    rw [← sub_nonneg, h3]
    exact mul_nonneg (sq_nonneg _) hQ.le

/-- **A polarized state can persist exactly for `α < b²/(4 c)`.** -/
theorem exists_isLocalMin_sexticEnergy_iff (hb : 0 < b) (hc : 0 < c) :
    (∃ P ≠ 0, IsLocalMin (sexticEnergy α b c) P) ↔ α < b ^ 2 / (4 * c) := by
  constructor
  · rintro ⟨P, hP, h⟩
    exact ((isLocalMin_sexticEnergy_iff hc hP).mp h).1
  · intro h
    have hx : 0 < orderedSquare α b c :=
      div_pos (add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _)) (by positivity)
    have hP := (Real.sqrt_pos.mpr hx).ne'
    exact ⟨_, hP, (isLocalMin_sexticEnergy_iff hc hP).mpr ⟨h, Real.sq_sqrt hx.le⟩⟩

/-! ### The latent heat -/

private theorem orderedSquare_critical (hb : 0 < b) (hc : 0 < c) :
    orderedSquare (3 * b ^ 2 / (16 * c)) b c = 3 * b / (4 * c) := by
  have h : b ^ 2 - 4 * (3 * b ^ 2 / (16 * c)) * c = (b / 2) ^ 2 := by
    field_simp
    ring
  rw [orderedSquare, h, Real.sqrt_sq (half_pos hb).le]
  field_simp
  ring

/-- The polarized state is the global minimum up to the transition. -/
private theorem sexticMinimum_eq_of_le (hb : 0 < b) (hc : 0 < c)
    (hα : α ≤ 3 * b ^ 2 / (16 * c)) :
    sexticMinimum α b c = sexticEnergy α b c √(orderedSquare α b c) := by
  have hα' : α ≤ b ^ 2 / (4 * c) := by
    refine hα.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ b ^ 2 * c := by positivity
    linarith
  obtain ⟨h1, h2⟩ := orderedSquare_spec hc hα'
  set x := orderedSquare α b c with hx
  -- at and below the transition `x ≥ 3 b/(4 c)`
  have hxge : 3 * b ≤ 4 * c * x := by
    have h3 : b / 2 ≤ √(b ^ 2 - 4 * α * c) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)] at hα
      linarith
    linarith
  have hx0 : 0 ≤ x := by
    refine nonneg_of_mul_nonneg_right (le_trans ?_ hxge) (by positivity : (0 : ℝ) < 4 * c)
    positivity
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  have hval : sexticEnergy α b c √x = α * x / 2 - b * x ^ 2 / 4 + c * x ^ 3 / 6 := by
    rw [← sq_eq_of_value, hsq]
  have hle : ∀ Q, sexticEnergy α b c √x ≤ sexticEnergy α b c Q := fun Q => by
    rw [← sub_nonneg, hval]
    -- compare with the value at `0` when `Q²` is small
    by_cases h : 0 ≤ c * (Q ^ 2 + 2 * x) / 6 - b / 4
    · rw [sexticEnergy_sub h1]
      exact mul_nonneg (sq_nonneg _) h
    · have hv : α * x / 2 - b * x ^ 2 / 4 + c * x ^ 3 / 6 ≤ 0 := by
        have e : α * x / 2 - b * x ^ 2 / 4 + c * x ^ 3 / 6 = x ^ 2 * (3 * b - 4 * c * x) / 12 := by
          rw [h1]
          ring
        rw [e]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hxge)) (by norm_num)
      have hQ : c * Q ^ 2 < 3 * b / 2 - 2 * c * x := by linarith [not_le.mp h]
      have hα3 : 3 * b ^ 2 / 16 ≥ α * c := by
        rw [ge_iff_le]
        rw [le_div_iff₀ (by positivity)] at hα
        linarith
      have hQ0 : 0 ≤ sexticEnergy α b c Q := by
        have e : sexticEnergy α b c Q = Q ^ 2 * (α / 2 - b * Q ^ 2 / 4 + c * Q ^ 4 / 6) := by
          rw [sexticEnergy]
          ring
        rw [e]
        refine mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right (a := c) ?_ hc)
        have hy : c * Q ^ 2 ≤ 0 := by linarith
        have hy0 : c * Q ^ 2 = 0 := le_antisymm hy (mul_nonneg hc.le (sq_nonneg _))
        have hQz : Q ^ 2 = 0 := (mul_eq_zero.mp hy0).resolve_left hc.ne'
        have hα0 : 0 ≤ α := by
          have h4 : c * x ≤ 3 * b / 4 := by linarith
          have h5 : c * x = 3 * b / 4 := le_antisymm h4 (by linarith)
          have h6 : α = x * (b - c * x) := by rw [h1]; ring
          rw [h6, h5]
          exact mul_nonneg hx0 (by linarith)
        rw [show Q ^ 4 = (Q ^ 2) ^ 2 by ring, hQz]
        have : 0 ≤ c * α := mul_nonneg hc.le hα0
        linarith
      linarith
  exact le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr hle⟩ _) (le_ciInf hle)

private theorem sexticMinimum_eq_zero (hb : 0 < b) (hc : 0 < c)
    (hα : 3 * b ^ 2 / (16 * c) ≤ α) : sexticMinimum α b c = 0 := by
  have h := isMinOn_univ_iff.mp ((isMinOn_sexticEnergy_zero_iff hb hc).mpr hα)
  rw [sexticEnergy_zero] at h
  refine le_antisymm ?_ (le_ciInf h)
  exact (ciInf_le ⟨0, forall_mem_range.mpr h⟩ 0).trans_eq (sexticEnergy_zero _ _ _)

/-- **On the unpolarized side** of the transition the equilibrium free energy does not depend on
`α`. -/
theorem hasDerivWithinAt_sexticMinimum_Ici (hb : 0 < b) (hc : 0 < c) :
    HasDerivWithinAt (fun α => sexticMinimum α b c) 0 (Ici (3 * b ^ 2 / (16 * c)))
      (3 * b ^ 2 / (16 * c)) :=
  (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun _ h => sexticMinimum_eq_zero hb hc h)
    (sexticMinimum_eq_zero hb hc le_rfl)

/-- **On the polarized side** its derivative with respect to `α` is `P²/2 = 3 b/(8 c)`. -/
theorem hasDerivWithinAt_sexticMinimum_Iic (hb : 0 < b) (hc : 0 < c) :
    HasDerivWithinAt (fun α => sexticMinimum α b c) (3 * b / (8 * c))
      (Iic (3 * b ^ 2 / (16 * c))) (3 * b ^ 2 / (16 * c)) := by
  set αc := 3 * b ^ 2 / (16 * c) with hαc
  -- the value of the polarized state, a smooth function near `α_c`
  set x : ℝ → ℝ := fun α => orderedSquare α b c with hx
  have hd : b ^ 2 - 4 * αc * c ≠ 0 := by
    have e : b ^ 2 - 4 * αc * c = b ^ 2 / 4 := by
      rw [hαc]
      field_simp
      ring
    rw [e]
    positivity
  have hxd : DifferentiableAt ℝ x αc := by
    have h : DifferentiableAt ℝ (fun α => b ^ 2 - 4 * α * c) αc := by fun_prop
    exact ((h.sqrt hd).const_add b).div_const (2 * c)
  have hx0 : x αc = 3 * b / (4 * c) := orderedSquare_critical hb hc
  set g : ℝ → ℝ := fun α => α * x α / 2 - b * x α ^ 2 / 4 + c * x α ^ 3 / 6 with hg
  have hgd : HasDerivAt g (3 * b / (8 * c)) αc := by
    have h := hxd.hasDerivAt
    refine ((((hasDerivAt_id αc).mul h).div_const 2).sub (((h.fun_pow 2).const_mul b).div_const 4)
      |>.add (((h.fun_pow 3).const_mul c).div_const 6)).congr_deriv ?_
    have e : αc + c * x αc ^ 2 - b * x αc = 0 := by
      rw [hx0, hαc]
      field_simp
      ring
    have e2 : x αc / 2 = 3 * b / (8 * c) := by
      rw [hx0]
      ring
    push_cast
    simp only [id_eq]
    linear_combination e2 + (deriv x αc / 2) * e
  have heq : ∀ α, α ≤ αc → sexticMinimum α b c = g α := fun α hα => by
    rw [sexticMinimum_eq_of_le hb hc hα, ← sq_eq_of_value, Real.sq_sqrt]
    exact div_nonneg (add_nonneg hb.le (Real.sqrt_nonneg _)) (by positivity)
  exact hgd.hasDerivWithinAt.congr heq (heq _ le_rfl)

/-- **The latent heat**: with `α = a (T - T₀)` the entropy `-∂F/∂T` jumps at the transition
temperature `T_c = T₀ + α_c/a`, and `T_c ΔS = a T_c · 3 b/(8 c)`. -/
theorem latentHeat {a T₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let Tc := T₀ + 3 * b ^ 2 / (16 * c) / a
    let F := fun T => sexticMinimum (a * (T - T₀)) b c
    ∃ Sbelow Sabove : ℝ, HasDerivWithinAt F (-Sbelow) (Iic Tc) Tc ∧
      HasDerivWithinAt F (-Sabove) (Ici Tc) Tc ∧
      Tc * (Sabove - Sbelow) = a * Tc * (3 * b / (8 * c)) := by
  intro Tc F
  have hα : a * (Tc - T₀) = 3 * b ^ 2 / (16 * c) := by
    simp only [Tc, add_sub_cancel_left]
    rw [mul_div_cancel₀ _ ha.ne']
  have hd : ∀ s : Set ℝ, HasDerivWithinAt (fun T => a * (T - T₀)) a s Tc := fun s => by
    simpa using (((hasDerivAt_id Tc).sub_const T₀).const_mul a).hasDerivWithinAt
  refine ⟨-(3 * b / (8 * c) * a), 0, ?_, ?_, by ring⟩
  · rw [neg_neg]
    have h := hasDerivWithinAt_sexticMinimum_Iic hb hc
    rw [← hα] at h
    exact HasDerivWithinAt.comp (h₂ := fun α => sexticMinimum α b c) Tc h (hd (Iic Tc))
      fun T (hT : T ≤ Tc) => mul_le_mul_of_nonneg_left (sub_le_sub_right hT _) ha.le
  · rw [neg_zero]
    have h := hasDerivWithinAt_sexticMinimum_Ici hb hc
    rw [← hα] at h
    have h' := HasDerivWithinAt.comp (h₂ := fun α => sexticMinimum α b c) Tc h (hd (Ici Tc))
      fun T (hT : Tc ≤ T) => mul_le_mul_of_nonneg_left (sub_le_sub_right hT _) ha.le
    rw [zero_mul] at h'
    exact h'

/-! ### The tricritical point -/

/-- **At the tricritical point** `b = 0` the polarization for `α < 0` is `(-α/c)^{1/4}`. -/
theorem isMinOn_tricritical_iff (hα : α < 0) (hc : 0 < c) :
    IsMinOn (sexticEnergy α 0 c) univ P ↔ |P| = (-α / c) ^ (1 / 4 : ℝ) := by
  have h0 : 0 ≤ -α / c := div_nonneg (neg_nonneg.mpr hα.le) hc.le
  set s := (-α / c) ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 ≤ s := rpow_nonneg h0 _
  have hs4 : s ^ 4 = -α / c := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hα' : α = -(c * s ^ 4) := by
    rw [hs4]
    field_simp
  have h : ∀ Q, sexticEnergy α 0 c Q - sexticEnergy α 0 c s
      = c / 6 * (Q ^ 2 - s ^ 2) ^ 2 * (Q ^ 2 + 2 * s ^ 2) := fun Q => by
    rw [sexticEnergy, sexticEnergy, hα']
    ring
  have hle : ∀ Q, sexticEnergy α 0 c s ≤ sexticEnergy α 0 c Q := fun Q => by
    rw [← sub_nonneg, h]
    positivity
  have hsq : |P| = s ↔ P ^ 2 = s ^ 2 := by
    rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hs0]
  have hspos : 0 < s := rpow_pos_of_pos (div_pos (neg_pos.mpr hα) hc) _
  rw [hsq, isMinOn_univ_iff]
  constructor
  · intro hm
    have h1 : sexticEnergy α 0 c P - sexticEnergy α 0 c s = 0 :=
      sub_eq_zero.mpr (le_antisymm (hm s) (hle P))
    rw [h] at h1
    have h2 : 0 < P ^ 2 + 2 * s ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos two_pos (pow_pos hspos 2))
    have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2.ne')).resolve_left
      (by positivity)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
  · intro hP Q
    have h1 := h P
    rw [hP, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, sub_eq_zero] at h1
    exact h1 ▸ hle Q

end PhysicsMath.CondensedMatter.Ferroelectrics
