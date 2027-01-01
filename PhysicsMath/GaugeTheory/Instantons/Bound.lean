module

public import PhysicsMath.GaugeTheory.Instantons.Duality
public import PhysicsMath.GaugeTheory.YangMills.TraceForm
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The bound of Belavin, Polyakov, Schwartz and Tyupkin

The Euclidean action `S = -(1/(2g²)) ∫ ∑ Re tr (F_μν F_μν)` and the charge
`k = -(1/(32π²)) ∫ ε^μνρσ Re tr (F_μν F_ρσ)` of a potential with anti-Hermitian values and finite
action satisfy `S ≥ 8π² |k|/g²`, with equality exactly for the self-dual and the anti-self-dual
fields. Since the charge does not change under variations of compact support, a self-dual field has
the smallest action among all fields that differ from it on a bounded set.

## Physical assumptions
The Euclidean action is an input that describes the system. The coupling is absorbed into the
potential.

## Main definitions
- `actionDensity A x = -∑ ⟨F_μν, F_μν⟩`, `euclideanAction g A`, `instantonNumber A`
- `HasFiniteAction A`

## Main results
- `eight_pi_sq_mul_abs_instantonNumber_le`: the bound
- `euclideanAction_eq_bound_iff`: the case of equality
- `euclideanAction_of_selfDual`
- `actionDensity_gaugeTransform`, `pseudoscalarContract_gaugeTransform`
- `euclideanAction_le_add_of_selfDual`: minimality

## Not covered
That `k` is an integer for every field of finite action, the classification of all self-dual
fields (Atiyah, Drinfeld, Hitchin and Manin), and quantum corrections.

## References
- A. A. Belavin, A. M. Polyakov, A. S. Schwartz, Yu. S. Tyupkin, *Pseudoparticle solutions of the
  Yang-Mills equations*, Phys. Lett. B **59**, 85 (1975)
- M. F. Atiyah, N. J. Hitchin, V. G. Drinfeld, Yu. I. Manin, *Construction of instantons*,
  Phys. Lett. A **65**, 185 (1978)
-/

@[expose] public section

open Real Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Instantons

variable {n : ℕ} {𝔤 : GaugeAlgebra n} {A a : Potential n} {g : ℝ}

/-- The density `-∑ Re tr (F_μν F_μν)` of the action, without the factor `1/(2g²)`. -/
noncomputable def actionDensity (A : Potential n) (x : FourVector) : ℝ :=
  -∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν) (fieldStrength A x μ ν)

/-- The **Euclidean action** `S = -(1/(2g²)) ∫ ∑ Re tr (F_μν F_μν)`. It is meaningful if the
action is finite. -/
noncomputable def euclideanAction (g : ℝ) (A : Potential n) : ℝ :=
  1 / (2 * g ^ 2) * ∫ x, actionDensity A x

/-- The **charge** `k = -(1/(32π²)) ∫ ε^μνρσ Re tr (F_μν F_ρσ)` of a field. -/
noncomputable def instantonNumber (A : Potential n) : ℝ :=
  -(1 / (32 * π ^ 2)) * ∫ x, pseudoscalarContract (fieldStrength A x)

/-- The action of `A` is finite. -/
def HasFiniteAction (A : Potential n) : Prop := Integrable (actionDensity A)

private theorem traceForm_self_neg (X : CMatrix n) :
    traceForm n (-X) (-X) = traceForm n X X := by
  simp

/-- The sum `-∑ ⟨F - s *F, F - s *F⟩` for `s² = 1`. -/
private theorem neg_sum_sub_dual (A : Potential n) (x : FourVector) {s : ℝ} (hs : s ^ 2 = 1) :
    -∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν - s • dualStrength A x μ ν)
        (fieldStrength A x μ ν - s • dualStrength A x μ ν)
      = 2 * actionDensity A x + s * pseudoscalarContract (fieldStrength A x) := by
  have h : ∀ μ ν, traceForm n (fieldStrength A x μ ν - s • dualStrength A x μ ν)
        (fieldStrength A x μ ν - s • dualStrength A x μ ν)
      = traceForm n (fieldStrength A x μ ν) (fieldStrength A x μ ν)
        - 2 * s * traceForm n (fieldStrength A x μ ν) (dualStrength A x μ ν)
        + traceForm n (dualStrength A x μ ν) (dualStrength A x μ ν) := fun μ ν => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      traceForm_comm (dualStrength A x μ ν) (fieldStrength A x μ ν)]
    linear_combination
      (traceForm n (dualStrength A x μ ν) (dualStrength A x μ ν)) * hs
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_traceForm_dualStrength, sum_traceForm_dualStrength_dualStrength, actionDensity]
  ring

section AntiHermitian

variable (hA : Differentiable ℝ A) (h𝔤 : TakesValues 𝔤 A)
include hA h𝔤

private theorem sub_dual_mem (x : FourVector) (s : ℝ) (μ ν : Fin 4) :
    fieldStrength A x μ ν - s • dualStrength A x μ ν ∈ 𝔤.carrier := by
  refine sub_mem (fieldStrength_mem hA h𝔤 x μ ν) (𝔤.carrier.smul_mem _ ?_)
  refine 𝔤.carrier.smul_mem _ (sum_mem fun ρ _ => sum_mem fun σ _ => ?_)
  exact 𝔤.carrier.smul_mem _ (fieldStrength_mem hA h𝔤 x ρ σ)

theorem actionDensity_nonneg (x : FourVector) : 0 ≤ actionDensity A x := by
  rw [actionDensity, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun ν _ =>
    neg_traceForm_self_nonneg (𝔤.star_eq_neg _ (fieldStrength_mem hA h𝔤 x μ ν))

private theorem neg_sum_sub_dual_nonneg (x : FourVector) (s : ℝ) :
    0 ≤ -∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν - s • dualStrength A x μ ν)
        (fieldStrength A x μ ν - s • dualStrength A x μ ν) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun ν _ =>
    neg_traceForm_self_nonneg (𝔤.star_eq_neg _ (sub_dual_mem hA h𝔤 x s μ ν))

/-- `|ε^μνρσ tr F_μν F_ρσ|` is at most twice the density of the action. -/
theorem abs_pseudoscalarContract_le (x : FourVector) :
    |pseudoscalarContract (fieldStrength A x)| ≤ 2 * actionDensity A x := by
  have h1 := neg_sum_sub_dual_nonneg hA h𝔤 x 1
  have h2 := neg_sum_sub_dual_nonneg hA h𝔤 x (-1)
  rw [neg_sum_sub_dual A x (one_pow 2)] at h1
  rw [neg_sum_sub_dual A x neg_one_sq] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The density of the action vanishes on `F - s *F` only where `F = s *F`. -/
private theorem eq_smul_dual_of_sum_eq_zero {x : FourVector} {s : ℝ}
    (h : -∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν - s • dualStrength A x μ ν)
        (fieldStrength A x μ ν - s • dualStrength A x μ ν) = 0) (μ ν : Fin 4) :
    fieldStrength A x μ ν = s • dualStrength A x μ ν := by
  have hn : ∀ μ ν, 0 ≤ -traceForm n (fieldStrength A x μ ν - s • dualStrength A x μ ν)
      (fieldStrength A x μ ν - s • dualStrength A x μ ν) := fun μ ν =>
    neg_traceForm_self_nonneg (𝔤.star_eq_neg _ (sub_dual_mem hA h𝔤 x s μ ν))
  simp only [← Finset.sum_neg_distrib] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
    Finset.sum_nonneg fun ν _ => hn μ ν).1 h μ (Finset.mem_univ μ)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => hn μ ν).1 h1 ν (Finset.mem_univ ν)
  exact sub_eq_zero.1 (eq_zero_of_traceForm_self
    (𝔤.star_eq_neg _ (sub_dual_mem hA h𝔤 x s μ ν)) (neg_eq_zero.1 h2))

end AntiHermitian

theorem continuous_actionDensity (hA : ContDiff ℝ 1 A) : Continuous (actionDensity A) := by
  have h : ∀ μ ν, Continuous fun x => fieldStrength A x μ ν := fun μ ν =>
    (contDiff_fieldStrength (m := 0) (by simpa using hA) μ ν).continuous
  exact (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
    continuous_traceForm (h μ ν) (h μ ν)).neg

theorem continuous_pseudoscalarContract (hA : ContDiff ℝ 1 A) :
    Continuous fun x => pseudoscalarContract (fieldStrength A x) := by
  have h : ∀ μ ν, Continuous fun x => fieldStrength A x μ ν := fun μ ν =>
    (contDiff_fieldStrength (m := 0) (by simpa using hA) μ ν).continuous
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_traceForm (h _ _) (h _ _))

/-- A field of finite action has an integrable density of the charge. -/
theorem HasFiniteAction.integrable_pseudoscalarContract (h : HasFiniteAction A)
    (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A) :
    Integrable fun x => pseudoscalarContract (fieldStrength A x) :=
  (h.const_mul 2).mono' (continuous_pseudoscalarContract hA).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      abs_pseudoscalarContract_le (hA.differentiable one_ne_zero) h𝔤 x)

/-- `S - 8π² σk/g² ≥ 0`, written as an integral of squares. -/
private theorem euclideanAction_sub (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A)
    (h : HasFiniteAction A) (hg : g ≠ 0) (s : ℝ) :
    Integrable (fun x => 2 * actionDensity A x + s * pseudoscalarContract (fieldStrength A x))
      ∧ ∫ x, (2 * actionDensity A x + s * pseudoscalarContract (fieldStrength A x))
        = 4 * g ^ 2 * (euclideanAction g A - 8 * π ^ 2 * (s * instantonNumber A) / g ^ 2) := by
  have h1 := h.const_mul 2
  have h2 := (h.integrable_pseudoscalarContract hA h𝔤).const_mul s
  refine ⟨h1.add h2, ?_⟩
  have hπ := pi_ne_zero
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, euclideanAction,
    instantonNumber]
  field_simp
  ring

/-- **The bound of Belavin, Polyakov, Schwartz and Tyupkin**: `S ≥ 8π² |k|/g²`. -/
theorem eight_pi_sq_mul_abs_instantonNumber_le (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A)
    (h : HasFiniteAction A) (hg : g ≠ 0) :
    8 * π ^ 2 * |instantonNumber A| / g ^ 2 ≤ euclideanAction g A := by
  have key : ∀ s : ℝ, s ^ 2 = 1 →
      8 * π ^ 2 * (s * instantonNumber A) / g ^ 2 ≤ euclideanAction g A := fun s hs => by
    have h0 : 0 ≤ ∫ x, (2 * actionDensity A x
        + s * pseudoscalarContract (fieldStrength A x)) := integral_nonneg fun x => by
      dsimp only [Pi.zero_apply]
      rw [← neg_sum_sub_dual A x hs]
      exact neg_sum_sub_dual_nonneg (hA.differentiable one_ne_zero) h𝔤 x s
    rw [(euclideanAction_sub hA h𝔤 h hg s).2] at h0
    have hg2 : 0 < 4 * g ^ 2 := by positivity
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h0 hg2)
  rcases abs_choice (instantonNumber A) with h1 | h1
  · rw [h1]
    simpa using key 1 (one_pow 2)
  · rw [h1]
    simpa using key (-1) neg_one_sq

/-- `S = 8π² s k/g²` with `s = ±1` exactly if `*F = s F` everywhere. -/
theorem euclideanAction_eq_mul_iff (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A)
    (h : HasFiniteAction A) (hg : g ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) :
    euclideanAction g A = 8 * π ^ 2 * (s * instantonNumber A) / g ^ 2
      ↔ ∀ x, dualStrength A x = fun μ ν => s • fieldStrength A x μ ν := by
  obtain ⟨hint, heq⟩ := euclideanAction_sub hA h𝔤 h hg s
  have hd := hA.differentiable one_ne_zero
  have h0 : ∀ x, 0 ≤ 2 * actionDensity A x + s * pseudoscalarContract (fieldStrength A x) :=
    fun x => by
      rw [← neg_sum_sub_dual A x hs]
      exact neg_sum_sub_dual_nonneg hd h𝔤 x s
  have hc : Continuous fun x => 2 * actionDensity A x
      + s * pseudoscalarContract (fieldStrength A x) :=
    (continuous_const.mul (continuous_actionDensity hA)).add
      (continuous_const.mul (continuous_pseudoscalarContract hA))
  have hg2 : (4 : ℝ) * g ^ 2 ≠ 0 := by positivity
  have hzero : euclideanAction g A = 8 * π ^ 2 * (s * instantonNumber A) / g ^ 2
      ↔ ∀ x, 2 * actionDensity A x + s * pseudoscalarContract (fieldStrength A x) = 0 := by
    rw [← sub_eq_zero, ← mul_right_inj' hg2, mul_zero, ← heq,
      integral_eq_zero_iff_of_nonneg h0 hint, hc.ae_eq_iff_eq volume continuous_zero,
      funext_iff]
    rfl
  have hss : s * s = 1 := by rw [← sq, hs]
  rw [hzero]
  refine forall_congr' fun x => ?_
  constructor
  · intro hx
    rw [← neg_sum_sub_dual A x hs] at hx
    have h1 := eq_smul_dual_of_sum_eq_zero hd h𝔤 hx
    funext μ ν
    rw [h1 μ ν, smul_smul, hss, one_smul]
  · intro hx
    have h1 : ∀ μ ν, fieldStrength A x μ ν - s • dualStrength A x μ ν = 0 := fun μ ν => by
      rw [hx, smul_smul, hss, one_smul, sub_self]
    rw [← neg_sum_sub_dual A x hs]
    simp [h1]

/-- **Equality in the bound** holds exactly for the self-dual and the anti-self-dual fields. -/
theorem euclideanAction_eq_bound_iff (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A)
    (h : HasFiniteAction A) (hg : g ≠ 0) :
    euclideanAction g A = 8 * π ^ 2 * |instantonNumber A| / g ^ 2
      ↔ (∀ x, dualStrength A x = fieldStrength A x) ∨
        ∀ x, dualStrength A x = fun μ ν => -fieldStrength A x μ ν := by
  have h1 := euclideanAction_eq_mul_iff hA h𝔤 h hg (one_pow 2)
  have h2 := euclideanAction_eq_mul_iff hA h𝔤 h hg neg_one_sq
  simp only [one_mul, one_smul] at h1
  simp only [neg_one_mul, neg_one_smul] at h2
  have hle := eight_pi_sq_mul_abs_instantonNumber_le hA h𝔤 h hg
  have hmono : ∀ {u v : ℝ}, u ≤ v → 8 * π ^ 2 * u / g ^ 2 ≤ 8 * π ^ 2 * v / g ^ 2 :=
    fun huv => by gcongr
  rw [← h1, ← h2]
  constructor
  · intro he
    rcases abs_choice (instantonNumber A) with h3 | h3 <;> rw [h3] at he
    exacts [Or.inl he, Or.inr he]
  · rintro (he | he)
    · exact le_antisymm (he ▸ hmono (le_abs_self _)) hle
    · exact le_antisymm (he ▸ hmono (neg_le_abs _)) hle

/-- **A self-dual field** has the action `8π² k/g²`; its charge is not negative. -/
theorem euclideanAction_of_selfDual (hA : ContDiff ℝ 1 A) (h𝔤 : TakesValues 𝔤 A)
    (h : HasFiniteAction A) (hg : g ≠ 0) (hd : ∀ x, dualStrength A x = fieldStrength A x) :
    euclideanAction g A = 8 * π ^ 2 * instantonNumber A / g ^ 2 ∧ 0 ≤ instantonNumber A := by
  have he : euclideanAction g A = 8 * π ^ 2 * instantonNumber A / g ^ 2 := by
    have := (euclideanAction_eq_mul_iff hA h𝔤 h hg (one_pow 2)).2 fun x => by
      simp only [one_smul]
      exact hd x
    simpa using this
  refine ⟨he, ?_⟩
  have h0 : 0 ≤ euclideanAction g A := mul_nonneg (by positivity)
    (integral_nonneg (actionDensity_nonneg (hA.differentiable one_ne_zero) h𝔤))
  have hg2 : 0 < g ^ 2 := by positivity
  rw [he, le_div_iff₀ hg2, zero_mul] at h0
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

/-! ### Gauge invariance and minimality -/

variable {G : Subgroup (unitaryGroup (Fin n) ℂ)} {U : FourVector → G}

/-- The density of the action is gauge invariant. -/
theorem actionDensity_gaugeTransform (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 1 A)
    (x : FourVector) : actionDensity (gaugeTransform U A) x = actionDensity A x := by
  simp only [actionDensity, fieldStrength_gaugeTransform hU hA, traceForm_conj (star_mul_mat U x)]

/-- The density of the charge is gauge invariant. -/
theorem pseudoscalarContract_gaugeTransform (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 1 A)
    (x : FourVector) :
    pseudoscalarContract (fieldStrength (gaugeTransform U A) x)
      = pseudoscalarContract (fieldStrength A x) := by
  simp only [pseudoscalarContract, fieldStrength_gaugeTransform hU hA,
    traceForm_conj (star_mul_mat U x)]

/-- **A self-dual field has the smallest action** among all fields that differ from it by a `C²`
potential of compact support. -/
theorem euclideanAction_le_add_of_selfDual (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ 2 a)
    (has : HasCompactSupport a) (h𝔤 : TakesValues 𝔤 A) (h𝔤a : TakesValues 𝔤 a)
    (h : HasFiniteAction A) (hg : g ≠ 0) (hd : ∀ x, dualStrength A x = fieldStrength A x) :
    HasFiniteAction (A + a) ∧ instantonNumber (A + a) = instantonNumber A ∧
      euclideanAction g A ≤ euclideanAction g (A + a) := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have hAa : ContDiff ℝ 1 (A + a) := (hA.add ha).of_le one_le_two
  have h𝔤' : TakesValues 𝔤 (A + a) := fun x μ => add_mem (h𝔤 x μ) (h𝔤a x μ)
  have hF : HasFiniteAction (A + a) := by
    have hdiff : Integrable fun x => actionDensity (A + a) x - actionDensity A x := by
      refine ((continuous_actionDensity hAa).sub
        (continuous_actionDensity hA1)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro has fun x hx => sub_eq_zero.2 ?_)
      have h0 : a =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      have hAx : ∀ κ, (fun y => (A + a) y κ) =ᶠ[nhds x] fun y => A y κ := fun κ =>
        h0.mono fun y hy => by simp [hy]
      have hF : fieldStrength (A + a) x = fieldStrength A x := by
        funext μ ν
        have e : ∀ κ α, partialDeriv α (fun y => (A + a) y κ) x
            = partialDeriv α (fun y => A y κ) x := fun κ α =>
          partialDeriv_congr_of_eventuallyEq (hAx κ) α
        simp only [fieldStrength, e, (hAx _).self_of_nhds]
      simp only [actionDensity, hF]
    exact (hdiff.add h).congr (Filter.Eventually.of_forall fun x => sub_add_cancel _ _)
  have hk : instantonNumber (A + a) = instantonNumber A := by
    obtain ⟨hi, h0⟩ := integrable_and_integral_pseudoscalarContract_add_sub hA ha has
    have hP := h.integrable_pseudoscalarContract hA1 h𝔤
    have hP' := hF.integrable_pseudoscalarContract hAa h𝔤'
    rw [integral_sub hP' hP, sub_eq_zero] at h0
    rw [instantonNumber, instantonNumber, h0]
  refine ⟨hF, hk, ?_⟩
  obtain ⟨he, hk0⟩ := euclideanAction_of_selfDual hA1 h𝔤 h hg hd
  have := eight_pi_sq_mul_abs_instantonNumber_le hAa h𝔤' hF hg
  rwa [hk, abs_of_nonneg hk0, ← he] at this

end PhysicsMath.GaugeTheory.Instantons
