module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import PhysicsMath.Mathematics.ConvolutionEquation
public import PhysicsMath.Mathematics.VolterraLimit

/-!
# The mode-coupling equation has a unique solution, which is positive and decreasing

The normalized correlation `φ` of the density at one wave number obeys, in the schematic form of
mode-coupling theory,

  `φ'(t) + φ(t) + ∫₀ᵗ m(t - s) φ'(s) ds = 0`, `φ(0) = 1`, `m(t) = F(φ(t))`,

with a kernel function `F ∈ C¹` that is nondecreasing and nonnegative on `[0, 1]`. There is exactly
one solution of class `C¹` on `[0, ∞)`, and it satisfies `0 < φ ≤ 1`, `-φ ≤ φ' < 0`.

The equation is an **input**. For liquids it is an uncontrolled approximation (Bengtzelius, Götze
and Sjölander; Leutheusser); it is exact for some mean-field models with couplings of infinite
range, such as the spherical `p`-spin glass in equilibrium, up to the form of the inertial term
(Kirkpatrick and Thirumalai). Nothing here says that it describes a real liquid.

## Physical assumptions (inputs that describe the system)
The equation above with the initial value `φ(0) = 1`.

## Main definitions
- `IsMemoryKernel F`, `IsModeCouplingSolution F φ φ'`

## Main results
- `IsModeCouplingSolution.pos`, `IsModeCouplingSolution.deriv_neg`
- `exists_isModeCouplingSolution`, `IsModeCouplingSolution.eqOn`

## Not covered
Wave-number dependent theory; the inertial term `φ''`; the two power laws of the relaxation near
the plateau.

## References
- E. Leutheusser, *Dynamical model of the liquid-glass transition*, Phys. Rev. A **29**, 2765 (1984)
- U. Bengtzelius, W. Götze, A. Sjölander, *Dynamics of supercooled liquids and the glass
  transition*, J. Phys. C **17**, 5915 (1984)
- W. Götze, L. Sjögren, *General Properties of Certain Non-linear Integro-Differential Equations*,
  J. Math. Anal. Appl. **195**, 230 (1995)
- T. R. Kirkpatrick, D. Thirumalai, *p-spin-interaction spin-glass models: Connections with the
  structural glass problem*, Phys. Rev. B **36**, 5388 (1987)
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {F φ φ' χ χ' : ℝ → ℝ} {t T : ℝ}

/-- **A memory kernel** `m = F(φ)`: `F` is of class `C¹`, nondecreasing on `[0, 1]` and
nonnegative there. -/
structure IsMemoryKernel (F : ℝ → ℝ) : Prop where
  /-- `F` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 F
  /-- More correlation gives more memory. -/
  monotoneOn : MonotoneOn F (Icc 0 1)
  /-- The memory is not negative. -/
  nonneg_zero : 0 ≤ F 0

theorem IsMemoryKernel.nonneg (hF : IsMemoryKernel F) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ F x :=
  hF.nonneg_zero.trans (hF.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1)

theorem IsMemoryKernel.deriv_nonneg (hF : IsMemoryKernel F) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv F x := by
  have h := hF.monotoneOn.derivWithin_nonneg (x := x)
  rwa [((hF.contDiff.differentiable one_ne_zero) x).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)] at h

/-- **The mode-coupling equation**: `φ` is of class `C¹` on `[0, ∞)` with the derivative `φ'`,
`φ 0 = 1`, and `φ' + φ + ∫₀ᵗ F(φ(t - s)) φ'(s) ds = 0`. -/
structure IsModeCouplingSolution (F φ φ' : ℝ → ℝ) : Prop where
  /-- The correlation is normalized. -/
  initial : φ 0 = 1
  /-- `φ'` is the derivative of `φ`. -/
  hasDerivWithinAt : ∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici 0) t
  /-- The derivative is continuous. -/
  continuousOn : ContinuousOn φ' (Ici 0)
  /-- The equation of motion. -/
  equation : ∀ t, 0 ≤ t → φ' t + φ t + ∫ s in 0..t, F (φ (t - s)) * φ' s = 0

/-! ### Positivity and monotonicity -/

/-- The derivative of the memory term. -/
private theorem hasDerivAt_memory (hF : ContDiff ℝ 1 F) {Φ Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hΦ : ∀ x, HasDerivAt Φ (Ψ x) x) (h0 : Φ 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => ∫ s in 0..t, F (Φ (t - s)) * Ψ s)
      (F 1 * Ψ t + ∫ s in 0..t, deriv F (Φ (t - s)) * Ψ (t - s) * Ψ s) (Ici 0) t := by
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  set m' : ℝ → ℝ := fun x => deriv F (Φ x) * Ψ x with hm'
  have hm'c : Continuous m' := by fun_prop
  have hm : ∀ x, F (Φ x) = F 1 + ∫ u in 0..x, m' u := fun x => by
    have h : ∫ u in 0..x, m' u = F (Φ x) - F (Φ 0) :=
      integral_eq_sub_of_hasDerivAt (f := fun u => F (Φ u))
        (fun u _ => ((hF.differentiable one_ne_zero) (Φ u)).hasDerivAt.comp u (hΦ u))
        (hm'c.intervalIntegrable _ _)
    rw [h, h0]
    ring
  set g : ℝ → ℝ := fun r => ∫ q in 0..r, m' (r - q) * Ψ q with hg
  have hgc : Continuous g :=
    continuous_parametric_intervalIntegral_of_continuous
      (f := fun r q => m' (r - q) * Ψ q) (by fun_prop) continuous_id
  have hconv : ∀ x, 0 ≤ x → ∫ s in 0..x, F (Φ (x - s)) * Ψ s
      = F 1 * (Φ x - 1) + ∫ r in 0..x, g r := by
    intro x hx
    have h1 : ∫ s in 0..x, Ψ s = Φ x - 1 := by
      rw [integral_eq_sub_of_hasDerivAt (fun u _ => hΦ u) (hΨ.intervalIntegrable _ _), h0]
    have h2 := integral_integral_memory (F := ℝ) (K := fun u => m' u • ContinuousLinearMap.id ℝ ℝ)
      (b := Ψ) (by fun_prop) hΨ hx
    have h3 : ∀ s, (∫ u in 0..x - s, m' u • ContinuousLinearMap.id ℝ ℝ) (Ψ s)
        = (∫ u in 0..x - s, m' u) * Ψ s := fun s => by
      rw [intervalIntegral.integral_smul_const]
      simp
    simp only [h3, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h2
    have h4 : Continuous fun s => (∫ u in 0..x - s, m' u) * Ψ s := by
      have : Continuous fun y => ∫ u in 0..y, m' u :=
        continuous_primitive (fun a b => hm'c.intervalIntegrable a b) 0
      exact (this.comp (continuous_const.sub continuous_id)).mul hΨ
    simp only [hg]
    rw [h2, ← h1, ← intervalIntegral.integral_const_mul,
      ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (h4.intervalIntegrable _ _)]
    refine integral_congr fun s _ => ?_
    rw [hm]
    ring
  have h : HasDerivWithinAt (fun x => F 1 * (Φ x - 1) + ∫ r in 0..x, g r)
      (F 1 * Ψ t + g t) (Ici 0) t :=
    (((hΦ t).sub_const 1).const_mul (F 1)).hasDerivWithinAt.add
      (integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
        (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).hasDerivWithinAt
  exact h.congr_of_mem (fun x hx => hconv x hx) (mem_Ici.2 ht)

/-- The step behind the positivity: a solution on `[0, T]` that is positive and decreasing before
`T` is so at `T` too. -/
private theorem pos_and_neg_at (hF : IsMemoryKernel F) {Φ Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hΦ : ∀ x, HasDerivAt Φ (Ψ x) x) (h0 : Φ 0 = 1) (hT : 0 < T)
    (heq : ∀ t ∈ Icc 0 T, Ψ t + Φ t + ∫ s in 0..t, F (Φ (t - s)) * Ψ s = 0)
    (hbefore : ∀ t ∈ Ico 0 T, 0 < Φ t ∧ Ψ t < 0) : 0 < Φ T ∧ Ψ T < 0 := by
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hcl : Icc 0 T = closure (Ico 0 T) := (closure_Ico hT.ne).symm
  have hΨT : ∀ t ∈ Icc 0 T, Ψ t ≤ 0 := fun t ht =>
    le_on_closure (fun x hx => (hbefore x hx).2.le) hΨ.continuousOn continuousOn_const (hcl ▸ ht)
  have hΦT : ∀ t ∈ Icc 0 T, 0 ≤ Φ t := fun t ht =>
    le_on_closure (fun x hx => (hbefore x hx).1.le) continuousOn_const hΦc.continuousOn (hcl ▸ ht)
  have hanti : AntitoneOn Φ (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦc.continuousOn
      (fun x _ => (hΦ x).hasDerivWithinAt) fun x hx => hΨT x (interior_subset hx)
  have hrange : ∀ t ∈ Icc 0 T, Φ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hΦT t ht, h0 ▸ hanti (left_mem_Icc.2 hT.le) ht ht.1⟩
  have hF1 : 0 ≤ F 1 := hF.nonneg (right_mem_Icc.2 zero_le_one)
  -- `ψ e^{(1 + F 1) t}` does not increase
  set c : ℝ := 1 + F 1 with hc
  set g : ℝ → ℝ := fun t => ∫ s in 0..t, deriv F (Φ (t - s)) * Ψ (t - s) * Ψ s with hg
  have hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t := fun t ht => by
    refine intervalIntegral.integral_nonneg ht.1 fun s hs => ?_
    have h1 : t - s ∈ Icc 0 T := ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩
    have h2 : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hF.deriv_nonneg (hrange _ h1)) (hΨT _ h1)) (hΨT _ h2)
  have hΨd : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (-c * Ψ t - g t) (Icc 0 T) t := fun t ht => by
    have h := ((hΦ t).hasDerivWithinAt (s := Ici 0)).neg.sub
      (hasDerivAt_memory hF.contDiff hΨ hΦ h0 t ht.1)
    refine ((h.mono Icc_subset_Ici_self).congr_of_mem (fun x hx => ?_) ht).congr_deriv ?_
    · rw [Pi.sub_apply, Pi.neg_apply]
      linarith [heq x hx]
    · rw [hg, hc]
      ring
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Real.exp (c * t) * Ψ t)
      (-(Real.exp (c * t) * g t)) (Icc 0 T) t := fun t ht => by
    have he : HasDerivWithinAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) (Icc 0 T) t := by
      simpa using (((hasDerivAt_id t).const_mul c).exp).hasDerivWithinAt
    exact (he.mul (hΨd t ht)).congr_deriv (by ring)
  have hdecr : AntitoneOn (fun t => Real.exp (c * t) * Ψ t) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      fun t ht => neg_nonpos.2
        (mul_nonneg (Real.exp_pos _).le (hg0 t (interior_subset ht)))
  have hΨ0 : Ψ 0 = -1 := by
    have h := heq 0 (left_mem_Icc.2 hT.le)
    rw [integral_same, h0] at h
    linarith
  have hΨneg : Ψ T < 0 := by
    have h := hdecr (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.le
    simp only [mul_zero, Real.exp_zero, one_mul, hΨ0] at h
    exact neg_of_mul_neg_right (h.trans_lt neg_one_lt_zero) (Real.exp_pos _).le
  refine ⟨(hΦT T (right_mem_Icc.2 hT.le)).lt_of_ne fun hzero => ?_, hΨneg⟩
  have h := heq T (right_mem_Icc.2 hT.le)
  have hle : ∫ s in 0..T, F (Φ (T - s)) * Ψ s ≤ 0 := by
    have h' : 0 ≤ ∫ s in 0..T, -(F (Φ (T - s)) * Ψ s) := by
      refine intervalIntegral.integral_nonneg hT.le fun s hs => neg_nonneg.2 ?_
      refine mul_nonpos_of_nonneg_of_nonpos (hF.nonneg (hrange _ ?_)) (hΨT s hs)
      exact ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    rw [intervalIntegral.integral_neg] at h'
    linarith
  linarith

/-- Positivity for all times, given the step `pos_and_neg_at`. -/
private theorem pos_and_neg_of_step {Φ Ψ : ℝ → ℝ} (hΦc : Continuous Φ) (hΨ : Continuous Ψ)
    (h0 : 0 < Φ 0 ∧ Ψ 0 < 0)
    (hstep : ∀ T, 0 < T → (∀ t ∈ Ico 0 T, 0 < Φ t ∧ Ψ t < 0) → 0 < Φ T ∧ Ψ T < 0)
    (t : ℝ) (ht : 0 ≤ t) : 0 < Φ t ∧ Ψ t < 0 := by
  by_contra hbad
  set S : Set ℝ := Ici 0 ∩ ({x | Φ x ≤ 0} ∪ {x | 0 ≤ Ψ x}) with hS
  have hSc : IsClosed S := isClosed_Ici.inter
    ((isClosed_le hΦc continuous_const).union (isClosed_le continuous_const hΨ))
  have hmem : ∀ x, 0 ≤ x → ¬(0 < Φ x ∧ Ψ x < 0) → x ∈ S := fun x hx h => by
    refine ⟨hx, ?_⟩
    rcases le_or_gt (Φ x) 0 with h1 | h1
    · exact .inl h1
    · exact .inr (not_lt.1 fun h2 => h ⟨h1, h2⟩)
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hT := hSc.csInf_mem ⟨t, hmem t ht hbad⟩ hbdd
  have hnot : ∀ x, 0 < Φ x ∧ Ψ x < 0 → x ∉ S := fun x hx hxS =>
    hxS.2.elim (fun h => not_le.2 hx.1 h) fun h => not_le.2 hx.2 h
  have hpos : 0 < sInf S := lt_of_le_of_ne hT.1 fun h => hnot _ (h ▸ h0) hT
  refine hnot _ (hstep _ hpos fun x hx => ?_) hT
  by_contra h
  exact not_le.2 hx.2 (csInf_le hbdd (hmem x hx.1 h))

/-! ### Solutions -/

namespace IsModeCouplingSolution

theorem continuousOn_fun (h : IsModeCouplingSolution F φ φ') : ContinuousOn φ (Ici 0) :=
  fun t ht => (h.hasDerivWithinAt t ht).continuousWithinAt

theorem intervalIntegrable_deriv (h : IsModeCouplingSolution F φ φ') (ht : 0 ≤ t) :
    IntervalIntegrable φ' volume 0 t :=
  (h.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

theorem integral_deriv (h : IsModeCouplingSolution F φ φ') (ht : 0 ≤ t) :
    ∫ s in 0..t, φ' s = φ t - 1 := by
  rw [← h.initial]
  refine integral_eq_sub_of_hasDeriv_right_of_le ht
    (h.continuousOn_fun.mono Icc_subset_Ici_self) (fun s hs => ?_) (h.intervalIntegrable_deriv ht)
  exact ((h.hasDerivWithinAt s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt

private theorem pos_and_neg (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F)
    (ht : 0 ≤ t) : 0 < φ t ∧ φ' t < 0 := by
  -- continuations to the whole line
  set Ψ : ℝ → ℝ := fun x => φ' (max x 0) with hΨdef
  have hΨ : Continuous Ψ := h.continuousOn.comp_continuous (continuous_id.max continuous_const)
    fun x => le_max_right x 0
  set Φ : ℝ → ℝ := fun x => 1 + ∫ s in 0..x, Ψ s with hΦdef
  have hΦ : ∀ x, HasDerivAt Φ (Ψ x) x := fun x =>
    (integral_hasDerivAt_right (hΨ.intervalIntegrable _ _)
      (hΨ.stronglyMeasurableAtFilter _ _) hΨ.continuousAt).const_add 1
  have hΨφ : ∀ x, 0 ≤ x → Ψ x = φ' x := fun x hx => by simp only [hΨdef, max_eq_left hx]
  have hΦφ : ∀ x, 0 ≤ x → Φ x = φ x := fun x hx => by
    have h1 : ∫ s in 0..x, Ψ s = φ x - 1 := by
      rw [← h.integral_deriv hx]
      refine integral_congr fun s hs => hΨφ s ?_
      rw [uIcc_of_le hx] at hs
      exact hs.1
    simp only [hΦdef, h1]
    ring
  have h0 : Φ 0 = 1 := by rw [hΦφ 0 le_rfl, h.initial]
  have heq : ∀ x, 0 ≤ x → Ψ x + Φ x + ∫ s in 0..x, F (Φ (x - s)) * Ψ s = 0 := fun x hx => by
    have e : ∫ s in 0..x, F (Φ (x - s)) * Ψ s = ∫ s in 0..x, F (φ (x - s)) * φ' s := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le hx] at hs
      simp only [hΦφ (x - s) (sub_nonneg.2 hs.2), hΨφ s hs.1]
    rw [e, hΨφ x hx, hΦφ x hx]
    exact h.equation x hx
  have hΨ0 : Ψ 0 = -1 := by
    have h1 := heq 0 le_rfl
    rw [integral_same, h0] at h1
    linarith
  rw [← hΦφ t ht, ← hΨφ t ht]
  refine pos_and_neg_of_step
    (continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt) hΨ
    ⟨by rw [h0]; exact one_pos, by rw [hΨ0]; exact neg_one_lt_zero⟩
    (fun T hT hbefore => ?_) t ht
  exact pos_and_neg_at hF hΨ hΦ h0 hT (fun x hx => heq x hx.1) hbefore

/-- **The correlation stays positive.** -/
theorem pos (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) (ht : 0 ≤ t) : 0 < φ t :=
  (h.pos_and_neg hF ht).1

/-- **The correlation decreases all the time.** -/
theorem deriv_neg (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) (ht : 0 ≤ t) :
    φ' t < 0 :=
  (h.pos_and_neg hF ht).2

theorem strictAntiOn (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) :
    StrictAntiOn φ (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (convex_Ici 0) h.continuousOn_fun
    (fun x hx => ?_) fun x hx => h.deriv_neg hF (interior_subset (s := Ici (0 : ℝ)) hx)
  exact (h.hasDerivWithinAt x (interior_subset (s := Ici (0 : ℝ)) hx)).mono interior_subset

theorem le_one (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) (ht : 0 ≤ t) :
    φ t ≤ 1 :=
  h.initial ▸ (h.strictAntiOn hF).antitoneOn self_mem_Ici ht ht

theorem mem_Icc (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) (ht : 0 ≤ t) :
    φ t ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.pos hF ht).le, h.le_one hF ht⟩

theorem intervalIntegrable_memory (h : IsModeCouplingSolution F φ φ') (hF : Continuous F)
    (ht : 0 ≤ t) : IntervalIntegrable (fun s => F (φ (t - s)) * φ' s) volume 0 t := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht (ContinuousOn.mul ?_
    (h.continuousOn.mono Icc_subset_Ici_self))
  refine hF.comp_continuousOn (h.continuousOn_fun.comp
    (continuousOn_const.sub continuousOn_id) fun s hs => ?_)
  exact mem_Ici.2 (sub_nonneg.2 hs.2)

/-- `-φ ≤ φ'`: the memory only slows the decay down. -/
theorem neg_le_deriv (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F) (ht : 0 ≤ t) :
    -φ t ≤ φ' t := by
  have hle : ∫ s in 0..t, F (φ (t - s)) * φ' s ≤ 0 := by
    have h' : 0 ≤ ∫ s in 0..t, -(F (φ (t - s)) * φ' s) := by
      refine intervalIntegral.integral_nonneg ht fun s hs => neg_nonneg.2 ?_
      exact mul_nonpos_of_nonneg_of_nonpos
        (hF.nonneg (h.mem_Icc hF (sub_nonneg.2 hs.2))) (h.deriv_neg hF hs.1).le
    rw [intervalIntegral.integral_neg] at h'
    linarith
  linarith [h.equation t ht]

end IsModeCouplingSolution

/-! ### Existence and uniqueness -/

/-- The clamped form of the equation, for the pair `(φ, φ')`: Lipschitz, and equal to the equation
where `0 ≤ φ ≤ 1` and `-1 ≤ φ' ≤ 0`. -/
private noncomputable def clampedKernel (F : ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  let c : ℝ → ℝ := fun x => projIcc 0 1 zero_le_one x
  let d : ℝ → ℝ := fun y => projIcc (-1) 0 (neg_nonpos.2 zero_le_one) y
  (d z.1.2, -d z.1.2 - F (c z.2.1) * d z.1.2)

private theorem exists_lipschitzWith_clampedKernel (hF : IsMemoryKernel F) :
    ∃ K, LipschitzWith K (clampedKernel F) := by
  set c : ℝ → ℝ := fun x => projIcc 0 1 zero_le_one x with hc
  set d : ℝ → ℝ := fun y => projIcc (-1) 0 (neg_nonpos.2 zero_le_one) y with hd
  have hcl : LipschitzWith 1 c := LipschitzWith.subtypeVal (Icc (0 : ℝ) 1)
    |>.comp (LipschitzWith.projIcc zero_le_one) |>.weaken (by simp)
  have hdl : LipschitzWith 1 d := LipschitzWith.subtypeVal (Icc (-1 : ℝ) 0)
    |>.comp (LipschitzWith.projIcc (neg_nonpos.2 zero_le_one)) |>.weaken (by simp)
  obtain ⟨L, hL⟩ := hF.contDiff.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  set M : ℝ≥0 := (F 1).toNNReal with hM
  have hF1 : (M : ℝ) = F 1 := Real.coe_toNNReal _ (hF.nonneg (right_mem_Icc.2 zero_le_one))
  refine ⟨1 + M + L, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  have hcm : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc 0 1 zero_le_one x).2
  have h1 : |d z.1.2 - d w.1.2| ≤ dist z w := by
    have h := hdl.dist_le_mul z.1.2 w.1.2
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    exact h.trans ((le_max_right (dist z.1.1 w.1.1) _).trans (le_max_left _ (dist z.2 w.2)))
  have h2 : |F (c z.2.1) - F (c w.2.1)| ≤ L * dist z w := by
    have h := hL.dist_le_mul _ (hcm z.2.1) _ (hcm w.2.1)
    rw [Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    have h' := hcl.dist_le_mul z.2.1 w.2.1
    rw [NNReal.coe_one, one_mul] at h'
    exact h'.trans ((le_max_left _ (dist z.2.2 w.2.2)).trans (le_max_right (dist z.1 w.1) _))
  have h3 : |d w.1.2| ≤ 1 := by
    have h := (projIcc (-1 : ℝ) 0 (neg_nonpos.2 zero_le_one) w.1.2).2
    exact abs_le.2 ⟨h.1, h.2.trans zero_le_one⟩
  have h4 : |F (c z.2.1)| ≤ M := by
    rw [hF1, abs_of_nonneg (hF.nonneg (hcm _))]
    exact hF.monotoneOn (hcm _) (right_mem_Icc.2 zero_le_one) (hcm _).2
  have hML : (0 : ℝ) ≤ (M + L) * dist z w := mul_nonneg (add_nonneg M.2 L.2) dist_nonneg
  have e : ((1 + M + L : ℝ≥0) : ℝ) = 1 + M + L := by push_cast; ring
  rw [e, Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    change |d z.1.2 - d w.1.2| ≤ _
    nlinarith [hML, h1]
  · rw [Real.dist_eq]
    change |(-d z.1.2 - F (c z.2.1) * d z.1.2) - (-d w.1.2 - F (c w.2.1) * d w.1.2)| ≤ _
    have e' : (-d z.1.2 - F (c z.2.1) * d z.1.2) - (-d w.1.2 - F (c w.2.1) * d w.1.2)
        = -(d z.1.2 - d w.1.2) - F (c z.2.1) * (d z.1.2 - d w.1.2)
          - (F (c z.2.1) - F (c w.2.1)) * d w.1.2 := by ring
    rw [e']
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_mul, abs_mul]
    have h5 := mul_le_mul h4 h1 (abs_nonneg _) M.2
    have h6 := mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg L.2 dist_nonneg)
    nlinarith [h1]

/-- **The mode-coupling equation has a solution** for all times. -/
theorem exists_isModeCouplingSolution (hF : IsMemoryKernel F) :
    ∃ φ φ' : ℝ → ℝ, IsModeCouplingSolution F φ φ' := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedKernel hF
  obtain ⟨u, huc, hu⟩ := exists_eq_add_integral_convolution hK ((1, -1) : ℝ × ℝ)
  set c : ℝ → ℝ := fun x => projIcc 0 1 zero_le_one x with hc
  set d : ℝ → ℝ := fun y => projIcc (-1) 0 (neg_nonpos.2 zero_le_one) y with hd
  have hcc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have hdc : Continuous d := continuous_subtypeVal.comp continuous_projIcc
  have hFc : Continuous F := hF.contDiff.continuous
  have hGc : ∀ t, Continuous fun s => clampedKernel F (u s, u (t - s)) := fun t =>
    hK.continuous.comp (huc.prodMk (huc.comp (continuous_const.sub continuous_id)))
  set Ψ : ℝ → ℝ := fun x => d (u x).2 with hΨdef
  have hΨ : Continuous Ψ := hdc.comp (continuous_snd.comp huc)
  set Φ : ℝ → ℝ := fun x => 1 + ∫ s in 0..x, Ψ s with hΦdef
  have hΦ : ∀ x, HasDerivAt Φ (Ψ x) x := fun x =>
    (integral_hasDerivAt_right (hΨ.intervalIntegrable _ _)
      (hΨ.stronglyMeasurableAtFilter _ _) hΨ.continuousAt).const_add 1
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have h1 : ∀ t, 0 ≤ t → (u t).1 = Φ t := fun t ht => by
    have h := congrArg (ContinuousLinearMap.fst ℝ ℝ ℝ) (hu t ht)
    rw [map_add, ← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
      ((hGc t).intervalIntegrable _ _)] at h
    exact h
  have h2 : ∀ t, 0 ≤ t → (u t).2
      = -1 + ∫ s in 0..t, (-Ψ s - F (c (u (t - s)).1) * Ψ s) := fun t ht => by
    have h := congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ) (hu t ht)
    rw [map_add, ← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
      ((hGc t).intervalIntegrable _ _)] at h
    exact h
  have hΨ1 : ∀ x, -1 ≤ Ψ x ∧ Ψ x ≤ 0 := fun x =>
    (projIcc (-1 : ℝ) 0 (neg_nonpos.2 zero_le_one) (u x).2).2
  -- the second component never falls below `-1`
  have hlow : ∀ t, 0 ≤ t → -1 ≤ (u t).2 := fun t ht => by
    rw [h2 t ht]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun s _ => ?_)
    have h3 : 0 ≤ F (c (u (t - s)).1) := hF.nonneg (projIcc 0 1 zero_le_one _).2
    nlinarith [(hΨ1 s).2]
  have hΦ0 : Φ 0 = 1 := by simp [hΦdef]
  have hΨ0 : Ψ 0 = -1 := by
    have h : (u 0).2 = -1 := by rw [h2 0 le_rfl, integral_same, add_zero]
    simp only [hΨdef, hd, h]
    rw [projIcc_left]
  -- where `φ' < 0` the clamps do nothing
  have hraw : ∀ t, 0 ≤ t → Ψ t < 0 → Ψ t = (u t).2 := fun t ht hneg => by
    rcases le_or_gt (u t).2 0 with h | h
    · simp only [hΨdef, hd, projIcc_of_mem (neg_nonpos.2 zero_le_one) ⟨hlow t ht, h⟩]
    · have : Ψ t = 0 := by
        simp only [hΨdef, hd, projIcc_of_right_le (neg_nonpos.2 zero_le_one) h.le]
      linarith
  have heq : ∀ T, 0 < T → (∀ t ∈ Ico 0 T, 0 < Φ t ∧ Ψ t < 0)
      → ∀ t ∈ Icc 0 T, Ψ t + Φ t + ∫ s in 0..t, F (Φ (t - s)) * Ψ s = 0 := by
    intro T hT hbefore
    have hcl : Icc 0 T = closure (Ico 0 T) := (closure_Ico hT.ne).symm
    have hΦT : ∀ t ∈ Icc 0 T, 0 ≤ Φ t := fun t ht =>
      le_on_closure (fun x hx => (hbefore x hx).1.le) continuousOn_const hΦc.continuousOn
        (hcl ▸ ht)
    have hΦ1 : ∀ t, 0 ≤ t → Φ t ≤ 1 := fun t ht => by
      have h : 0 ≤ ∫ s in 0..t, -Ψ s :=
        intervalIntegral.integral_nonneg ht fun s _ => neg_nonneg.2 (hΨ1 s).2
      rw [intervalIntegral.integral_neg] at h
      simp only [hΦdef]
      linarith
    -- the equation up to times before `T`
    have hon : ∀ t ∈ Ico 0 T, Ψ t + Φ t + ∫ s in 0..t, F (Φ (t - s)) * Ψ s = 0 := by
      intro t ht
      have hcu : ∀ s ∈ Icc 0 t, c (u (t - s)).1 = Φ (t - s) := fun s hs => by
        have h0 : 0 ≤ t - s := sub_nonneg.2 hs.2
        have hmem : Φ (t - s) ∈ Icc (0 : ℝ) 1 :=
          ⟨hΦT _ ⟨h0, by linarith [hs.1, ht.2]⟩, hΦ1 _ h0⟩
        simp only [hc, h1 _ h0, projIcc_of_mem zero_le_one hmem]
      have hint : ∫ s in 0..t, (-Ψ s - F (c (u (t - s)).1) * Ψ s)
          = -(∫ s in 0..t, Ψ s) - ∫ s in 0..t, F (Φ (t - s)) * Ψ s := by
        rw [← intervalIntegral.integral_neg, ← integral_sub
          (Continuous.intervalIntegrable (u := fun s => -Ψ s) (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        simp only [hcu s hs]
      rw [hraw t ht.1 (hbefore t ht).2, h2 t ht.1, hint]
      simp only [hΦdef]
      ring
    have hmem : Continuous fun t => ∫ s in 0..t, F (Φ (t - s)) * Ψ s :=
      continuous_parametric_intervalIntegral_of_continuous
        (f := fun t s => F (Φ (t - s)) * Ψ s) (by fun_prop) continuous_id
    intro t ht
    exact Set.EqOn.closure (s := Ico 0 T)
      (f := fun t => Ψ t + Φ t + ∫ s in 0..t, F (Φ (t - s)) * Ψ s) (g := fun _ => 0)
      hon ((hΨ.add hΦc).add hmem) continuous_const (hcl ▸ ht)
  have hall : ∀ t, 0 ≤ t → 0 < Φ t ∧ Ψ t < 0 := fun t ht =>
    pos_and_neg_of_step hΦc hΨ
      ⟨by rw [hΦ0]; exact one_pos, by rw [hΨ0]; exact neg_one_lt_zero⟩
      (fun T hT hbefore =>
        pos_and_neg_at hF hΨ hΦ hΦ0 hT (heq T hT hbefore) hbefore) t ht
  refine ⟨Φ, Ψ, hΦ0, fun t _ => (hΦ t).hasDerivWithinAt, hΨ.continuousOn, fun t ht => ?_⟩
  exact heq (t + 1) (by linarith) (fun s hs => hall s hs.1) t ⟨ht, by linarith⟩

/-- **The solution is unique.** -/
theorem IsModeCouplingSolution.eqOn (hF : IsMemoryKernel F) (h : IsModeCouplingSolution F φ φ')
    (h' : IsModeCouplingSolution F χ χ') : EqOn φ χ (Ici 0) ∧ EqOn φ' χ' (Ici 0) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedKernel hF
  -- every solution solves the clamped equation
  have key : ∀ f f' : ℝ → ℝ, IsModeCouplingSolution F f f' →
      ∃ u : ℝ → ℝ × ℝ, Continuous u ∧ (∀ t, 0 ≤ t → u t = (f t, f' t))
        ∧ ∀ t, 0 ≤ t → u t = (1, -1) + ∫ s in 0..t, clampedKernel F (u s, u (t - s)) := by
    intro f f' hf
    have hmax : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
    have hcm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    set u : ℝ → ℝ × ℝ := fun x => (f (max x 0), f' (max x 0)) with hu
    have huc : Continuous u := (hf.continuousOn_fun.comp_continuous hcm hmax).prodMk
      (hf.continuousOn.comp_continuous hcm hmax)
    have hue : ∀ t, 0 ≤ t → u t = (f t, f' t) := fun t ht => by simp only [hu, max_eq_left ht]
    refine ⟨u, huc, hue, fun t ht => ?_⟩
    have hd : ∀ s, 0 ≤ s → (projIcc (-1 : ℝ) 0 (neg_nonpos.2 zero_le_one) (f' s) : ℝ) = f' s :=
      fun s hs => by
      rw [projIcc_of_mem]
      exact ⟨(neg_le_neg (hf.le_one hF hs)).trans (hf.neg_le_deriv hF hs),
        (hf.deriv_neg hF hs).le⟩
    have hc : ∀ s, 0 ≤ s → (projIcc (0 : ℝ) 1 zero_le_one (f s) : ℝ) = f s := fun s hs => by
      rw [projIcc_of_mem _ (hf.mem_Icc hF hs)]
    have hGc : Continuous fun s => clampedKernel F (u s, u (t - s)) :=
      hK.continuous.comp (huc.prodMk (huc.comp (continuous_const.sub continuous_id)))
    have hint : ∫ s in 0..t, clampedKernel F (u s, u (t - s))
        = ∫ s in 0..t, (f' s, -f' s - F (f (t - s)) * f' s) := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      have h0 : 0 ≤ t - s := sub_nonneg.2 hs.2
      simp only [clampedKernel, hue s hs.1, hue _ h0, hd s hs.1, hc _ h0]
    have hf'i := hf.intervalIntegrable_deriv ht
    have hmi := hf.intervalIntegrable_memory hF.contDiff.continuous ht
    have h2i : IntervalIntegrable (fun s => -f' s - F (f (t - s)) * f' s) volume 0 t :=
      hf'i.neg.sub hmi
    rw [hue t ht, hint]
    have hpair : ∫ s in 0..t, (f' s, -f' s - F (f (t - s)) * f' s)
        = (∫ s in 0..t, f' s, ∫ s in 0..t, (-f' s - F (f (t - s)) * f' s)) := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_of_le ht]
      exact integral_pair hf'i.1 h2i.1
    rw [hpair, integral_sub (f := fun s => -f' s) hf'i.neg hmi,
      intervalIntegral.integral_neg, hf.integral_deriv ht, Prod.mk_add_mk]
    refine Prod.ext (by ring) ?_
    linear_combination hf.equation t ht
  obtain ⟨u, huc, hue, hu⟩ := key φ φ' h
  obtain ⟨v, hvc, hve, hv⟩ := key χ χ' h'
  have huv := eqOn_of_eq_add_integral_convolution hK huc hvc hu hv
  have e : ∀ t ∈ Ici (0 : ℝ), (φ t, φ' t) = (χ t, χ' t) := fun t ht => by
    rw [← hue t ht, ← hve t ht, huv ht]
  exact ⟨fun t ht => congrArg Prod.fst (e t ht), fun t ht => congrArg Prod.snd (e t ht)⟩

end PhysicsMath.StatisticalMechanics.GlassyDynamics
