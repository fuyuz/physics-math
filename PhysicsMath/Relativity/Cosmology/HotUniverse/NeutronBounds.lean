module

public import PhysicsMath.Relativity.Cosmology.HotUniverse.NeutronFraction

/-!
# Bounds for the neutrons that are left over

`X_∞ = ∫₀^∞ w e^{-b κ}` with `w = -X_eq'`. Since `w ≥ 0` and `κ` decreases, on every piece
`[s, t]` the integral lies between `(X_eq(s) - X_eq(t)) e^{-b κ(s)}` and
`(X_eq(s) - X_eq(t)) e^{-b κ(t)}`. Adding the pieces between finitely many points, with the two
ends, gives bounds that only need the values at these points.

## Inputs
Those of `NeutronFraction.lean`.

## Main definitions
- `neutronTail`: the part of the integral beyond `s`

## Main results
- `add_neutronTail_le`, `neutronTail_le_add`: one piece
- `le_neutronTail`, `neutronTail_le`: the upper end
- `neutronTail_le_neutronFreezeOut`, `neutronFreezeOut_le_add_neutronTail`: the lower end

## References
- J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, Rev. Mod.
  Phys. 61, 25 (1989)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {b s t : ℝ}

/-- The part `∫_s^∞ e^{-y}(1 + e^{-y})⁻² e^{-b κ(y)} dy` of `neutronFreezeOut`. -/
noncomputable def neutronTail (b s : ℝ) : ℝ :=
  ∫ y in Ioi s, exp (-y) / (1 + exp (-y)) ^ 2 * exp (-(b * freezeOutExponent y))

private theorem continuous_weight' : Continuous fun y : ℝ => exp (-y) / (1 + exp (-y)) ^ 2 :=
  (continuous_neg.rexp).div ((continuous_const.add continuous_neg.rexp).pow 2)
    fun y => by positivity

private theorem integral_Ioc_weight (hst : s ≤ t) :
    ∫ y in Ioc s t, exp (-y) / (1 + exp (-y)) ^ 2
      = equilibriumNeutronFraction s - equilibriumNeutronFraction t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (f := fun y => -equilibriumNeutronFraction y)
    (fun y _ => (hasDerivAt_equilibriumNeutronFraction y).neg.congr_deriv (neg_neg _))
    (continuous_weight'.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_of_le hst, h]
  ring

private theorem integral_Ioi_weight (t : ℝ) :
    IntegrableOn (fun y => exp (-y) / (1 + exp (-y)) ^ 2) (Ioi t) ∧
      ∫ y in Ioi t, exp (-y) / (1 + exp (-y)) ^ 2 = equilibriumNeutronFraction t := by
  have hd : ∀ y ∈ Ici t, HasDerivAt (fun y => -equilibriumNeutronFraction y)
      (exp (-y) / (1 + exp (-y)) ^ 2) y := fun y _ =>
    (hasDerivAt_equilibriumNeutronFraction y).neg.congr_deriv (neg_neg _)
  have hl : Tendsto (fun y => -equilibriumNeutronFraction y) atTop (𝓝 0) := by
    simpa using tendsto_equilibriumNeutronFraction_atTop.neg
  have hp : ∀ y ∈ Ioi t, 0 ≤ exp (-y) / (1 + exp (-y)) ^ 2 := fun y _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl, zero_sub, neg_neg]

private theorem integrableOn_neutronTail (hb : 0 ≤ b) (hs : 0 ≤ s) :
    IntegrableOn (fun y => exp (-y) / (1 + exp (-y)) ^ 2 * exp (-(b * freezeOutExponent y)))
      (Ioi s) :=
  (integrableOn_neutronFreezeOut hb).mono_set (Ioi_subset_Ioi hs)

private theorem neutronTail_split (hb : 0 ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    neutronTail b s
      = (∫ y in Ioc s t, exp (-y) / (1 + exp (-y)) ^ 2 * exp (-(b * freezeOutExponent y)))
        + neutronTail b t := by
  have h := integrableOn_neutronTail hb hs
  rw [neutronTail, neutronTail, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi hst)),
    Ioc_union_Ioi_eq_Ioi hst]

private theorem neutronFreezeOut_eq_neutronTail : neutronFreezeOut b = neutronTail b 0 := by
  simp only [neutronFreezeOut, neutronTail]

/-- The lower bound for the piece between `s` and `t`. -/
theorem add_neutronTail_le (hb : 0 ≤ b) (hs : 0 < s) (hst : s ≤ t) :
    (equilibriumNeutronFraction s - equilibriumNeutronFraction t)
        * exp (-(b * freezeOutExponent s)) + neutronTail b t ≤ neutronTail b s := by
  rw [neutronTail_split hb hs.le hst, ← integral_Ioc_weight hst, ← integral_mul_const]
  refine add_le_add (setIntegral_mono_on
    ((continuous_weight'.integrableOn_Ioc).mul_const _)
    ((integrableOn_neutronTail hb hs.le).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun y hy => ?_) le_rfl
  have hy0 : 0 < y := hs.trans hy.1
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left (antitoneOn_freezeOutExponent hs hy0 hy.1.le) hb

/-- The upper bound for the piece between `s` and `t`. -/
theorem neutronTail_le_add (hb : 0 ≤ b) (hs : 0 < s) (hst : s ≤ t) :
    neutronTail b s ≤ (equilibriumNeutronFraction s - equilibriumNeutronFraction t)
        * exp (-(b * freezeOutExponent t)) + neutronTail b t := by
  rw [neutronTail_split hb hs.le hst, ← integral_Ioc_weight hst, ← integral_mul_const]
  refine add_le_add (setIntegral_mono_on
    ((integrableOn_neutronTail hb hs.le).mono_set Ioc_subset_Ioi_self)
    ((continuous_weight'.integrableOn_Ioc).mul_const _) measurableSet_Ioc
    fun y hy => ?_) le_rfl
  have hy0 : 0 < y := hs.trans hy.1
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_freezeOutExponent hy0 (hy0.trans_le hy.2) hy.2) hb

/-- The lower bound for the last piece, from `t` to infinity. -/
theorem le_neutronTail (hb : 0 ≤ b) (ht : 0 < t) :
    equilibriumNeutronFraction t * exp (-(b * freezeOutExponent t)) ≤ neutronTail b t := by
  rw [← (integral_Ioi_weight t).2, ← integral_mul_const]
  refine setIntegral_mono_on ((integral_Ioi_weight t).1.mul_const _)
    (integrableOn_neutronTail hb ht.le) measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := ht.trans hy
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left (antitoneOn_freezeOutExponent ht hy0 (le_of_lt hy)) hb

/-- The upper bound for the last piece: `e^{-b κ} ≤ 1`. -/
theorem neutronTail_le (hb : 0 ≤ b) (ht : 0 ≤ t) :
    neutronTail b t ≤ equilibriumNeutronFraction t := by
  rw [← (integral_Ioi_weight t).2]
  refine setIntegral_mono_on (integrableOn_neutronTail hb ht) (integral_Ioi_weight t).1
    measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := ht.trans_lt hy
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hb ?_)))
  unfold freezeOutExponent
  positivity

/-- What lies beyond `s` is at most the whole. -/
theorem neutronTail_le_neutronFreezeOut (hb : 0 ≤ b) (hs : 0 ≤ s) :
    neutronTail b s ≤ neutronFreezeOut b := by
  rw [neutronFreezeOut_eq_neutronTail, neutronTail_split hb le_rfl hs]
  exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_Ioc fun y _ => by positivity)

/-- The upper bound for the first piece, from `0` to `s`. -/
theorem neutronFreezeOut_le_add_neutronTail (hb : 0 ≤ b) (hs : 0 < s) :
    neutronFreezeOut b ≤ (1 / 2 - equilibriumNeutronFraction s)
        * exp (-(b * freezeOutExponent s)) + neutronTail b s := by
  have h0 : equilibriumNeutronFraction 0 = 1 / 2 := by norm_num [equilibriumNeutronFraction]
  rw [neutronFreezeOut_eq_neutronTail, neutronTail_split hb le_rfl hs.le, ← h0,
    ← integral_Ioc_weight hs.le, ← integral_mul_const]
  refine add_le_add (setIntegral_mono_on
    ((integrableOn_neutronTail hb le_rfl).mono_set Ioc_subset_Ioi_self)
    ((continuous_weight'.integrableOn_Ioc).mul_const _) measurableSet_Ioc
    fun y hy => ?_) le_rfl
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left (antitoneOn_freezeOutExponent hy.1 hs hy.2) hb

end PhysicsMath.Relativity.Cosmology
