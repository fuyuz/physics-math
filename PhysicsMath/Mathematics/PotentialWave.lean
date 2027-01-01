module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LeibnizRule

/-!
# The wave equation on a line with a potential

`∂_t² u - ∂_x² u + V(x) u = 0`. Pure analysis; no physical assumption is used.

## Main definitions
- `IsPotentialWave V u`: a `C²` solution
- `waveEnergy V u t`: `½ ∫ ((∂_t u)² + (∂_x u)² + V u²) dx`
- `HasCompactData u R`: `u` and `∂_t u` vanish at `t = 0` outside `[-R, R]`

## Main results
- `IsPotentialWave.eq_zero_of_compactData`: for `V ≥ 0` the support spreads at most with speed one
- `IsPotentialWave.waveEnergy_eq`: the energy is constant

Bounds on the solution are in `PotentialWaveBounds.lean`.

## Not covered
The existence of solutions with given initial data.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative `∂_t u` of a function of `(t, x)`. -/
noncomputable def waveDt (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ u p (1, 0)

/-- The derivative `∂_x u` of a function of `(t, x)`. -/
noncomputable def waveDx (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ u p (0, 1)

/-- A twice continuously differentiable solution of `∂_t² u - ∂_x² u + V(x) u = 0`. -/
structure IsPotentialWave (V : ℝ → ℝ) (u : ℝ × ℝ → E) : Prop where
  /-- The solution is `C²`. -/
  contDiff : ContDiff ℝ 2 u
  /-- The wave equation. -/
  equation : ∀ p, waveDt (waveDt u) p - waveDx (waveDx u) p + V p.2 • u p = 0

variable {u : ℝ × ℝ → E} {V : ℝ → ℝ} {n : ℕ∞ω}

theorem contDiff_waveDt (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (waveDt u) :=
  (hu.fderiv_right le_rfl).clm_apply contDiff_const

theorem contDiff_waveDx (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (waveDx u) :=
  (hu.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasDerivAt_waveDt {t x : ℝ} (hu : DifferentiableAt ℝ u (t, x)) :
    HasDerivAt (fun s => u (s, x)) (waveDt u (t, x)) t :=
  hu.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem hasDerivAt_waveDx {t x : ℝ} (hu : DifferentiableAt ℝ u (t, x)) :
    HasDerivAt (fun y => u (t, y)) (waveDx u (t, x)) x :=
  hu.hasFDerivAt.comp_hasDerivAt (f := fun y => (t, y)) x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- The mixed derivatives of a `C²` function agree. -/
theorem waveDx_waveDt (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    waveDx (waveDt u) p = waveDt (waveDx u) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ u q v) p w
      = fderiv ℝ (fderiv ℝ u) p w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs : IsSymmSndFDerivAt ℝ u p := hu.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (0, 1)
    = fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (1, 0)
  rw [e, e]
  exact hs _ _

/-- A continuous linear map sends solutions to solutions. -/
theorem IsPotentialWave.clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hu : IsPotentialWave V u) (L : E →L[ℝ] F) : IsPotentialWave V fun p => L (u p) := by
  have h1 : ContDiff ℝ 1 (waveDt u) := contDiff_waveDt (n := 1) hu.contDiff
  have h2 : ContDiff ℝ 1 (waveDx u) := contDiff_waveDx (n := 1) hu.contDiff
  have key : ∀ (f : ℝ × ℝ → E), Differentiable ℝ f → ∀ p v,
      fderiv ℝ (fun q => L (f q)) p v = L (fderiv ℝ f p v) := fun f hf p v => by
    have := (L.hasFDerivAt.comp p (hf p).hasFDerivAt).fderiv
    rw [show (fun q => L (f q)) = L ∘ f from rfl, this]
    rfl
  have hd := hu.contDiff.differentiable two_ne_zero
  have et : waveDt (fun p => L (u p)) = fun p => L (waveDt u p) := funext fun p => key u hd p _
  have ex : waveDx (fun p => L (u p)) = fun p => L (waveDx u p) := funext fun p => key u hd p _
  refine ⟨L.contDiff.comp hu.contDiff, fun p => ?_⟩
  have a : waveDt (fun q => L (waveDt u q)) p = L (waveDt (waveDt u) p) :=
    key _ (h1.differentiable one_ne_zero) p _
  have b : waveDx (fun q => L (waveDx u q)) p = L (waveDx (waveDx u) p) :=
    key _ (h2.differentiable one_ne_zero) p _
  rw [et, ex, a, b, ← map_sub, ← map_smul, ← map_add, hu.equation p, map_zero]

/-- The time derivative of a `C³` solution is a solution. -/
theorem IsPotentialWave.timeDeriv (hu : IsPotentialWave V u) (h3 : ContDiff ℝ 3 u) :
    IsPotentialWave V (waveDt u) := by
  have ht : ContDiff ℝ 2 (waveDt u) := contDiff_waveDt (n := 2) h3
  have hx : ContDiff ℝ 2 (waveDx u) := contDiff_waveDx (n := 2) h3
  have htt : ContDiff ℝ 1 (waveDt (waveDt u)) := contDiff_waveDt (n := 1) ht
  have hxx : ContDiff ℝ 1 (waveDx (waveDx u)) := contDiff_waveDx (n := 1) hx
  refine ⟨ht, fun p => ?_⟩
  obtain ⟨t, x⟩ := p
  have hxt : waveDx (waveDt u) = waveDt (waveDx u) := funext (waveDx_waveDt hu.contDiff)
  have e : waveDx (waveDx (waveDt u)) (t, x) = waveDt (waveDx (waveDx u)) (t, x) := by
    rw [hxt]
    exact waveDx_waveDt hx (t, x)
  have h1 := ((hasDerivAt_waveDt ((htt.differentiable one_ne_zero) (t, x))).sub
    (hasDerivAt_waveDt ((hxx.differentiable one_ne_zero) (t, x)))).add
    ((hasDerivAt_waveDt ((hu.contDiff.differentiable two_ne_zero) (t, x))).const_smul (V x))
  rw [e]
  refine h1.unique ?_
  have z : ((fun s => waveDt (waveDt u) (s, x)) - fun s => waveDx (waveDx u) (s, x))
      + V x • (fun s => u (s, x)) = fun _ => (0 : E) := funext fun s => hu.equation (s, x)
  rw [z]
  exact hasDerivAt_const t (0 : E)

/-- The time reversal of a solution. -/
theorem IsPotentialWave.timeReversal (hu : IsPotentialWave V u) :
    IsPotentialWave V (fun p => u (-p.1, p.2))
      ∧ ∀ p, waveDt (fun p => u (-p.1, p.2)) p = -waveDt u (-p.1, p.2) := by
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hR
  have key : ∀ (f : ℝ × ℝ → E), Differentiable ℝ f → ∀ p v,
      fderiv ℝ (fun q => f (R q)) p v = fderiv ℝ f (R p) (R v) := fun f hf p v => by
    have := ((hf (R p)).hasFDerivAt.comp p R.hasFDerivAt).fderiv
    rw [show (fun q => f (R q)) = f ∘ R from rfl, this]
    rfl
  have R1 : R (1, 0) = -(1, 0) := by simp [hR]
  have R2 : R (0, 1) = (0, 1) := by simp [hR]
  have hd := hu.contDiff.differentiable two_ne_zero
  have h1 : Differentiable ℝ (waveDt u) :=
    (contDiff_waveDt (n := 1) hu.contDiff).differentiable one_ne_zero
  have h2 : Differentiable ℝ (waveDx u) :=
    (contDiff_waveDx (n := 1) hu.contDiff).differentiable one_ne_zero
  have et : waveDt (fun q => u (R q)) = fun q => -waveDt u (R q) := funext fun p => by
    rw [waveDt, key u hd, R1, map_neg, waveDt]
  have ex : waveDx (fun q => u (R q)) = fun q => waveDx u (R q) := funext fun p => by
    rw [waveDx, key u hd, R2, waveDx]
  change IsPotentialWave V (fun p => u (R p)) ∧ ∀ p, waveDt (fun p => u (R p)) p = -waveDt u (R p)
  refine ⟨⟨hu.contDiff.comp R.contDiff, fun p => ?_⟩, fun p => congrFun et p⟩
  have a : waveDt (fun q => -waveDt u (R q)) p = waveDt (waveDt u) (R p) := by
    rw [waveDt, fderiv_fun_neg, _root_.neg_apply, key _ h1, R1, map_neg, neg_neg, waveDt]
  have b : waveDx (fun q => waveDx u (R q)) p = waveDx (waveDx u) (R p) := by
    rw [waveDx, key _ h2, R2, waveDx]
  rw [et, ex, a, b]
  exact hu.equation (R p)

/-! ### Energy -/

variable {u w : ℝ × ℝ → ℝ} {R t x a b v₀ : ℝ}

/-- The energy density `½ ((∂_t u)² + (∂_x u)² + V u²)`. -/
noncomputable def waveDensity (V : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (waveDt u p ^ 2 + waveDx u p ^ 2 + V p.2 * u p ^ 2) / 2

/-- The energy `∫ ½ ((∂_t u)² + (∂_x u)² + V u²) dx` at the time `t`. It is meaningful where the
density is integrable, as for solutions with compactly supported data. -/
noncomputable def waveEnergy (V : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, waveDensity V u (t, x)

/-- The initial values `u` and `∂_t u` vanish outside `[-R, R]`. -/
def HasCompactData (u : ℝ × ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x, R < |x| → u (0, x) = 0 ∧ waveDt u (0, x) = 0

theorem waveDensity_nonneg (hV : ∀ x, 0 ≤ V x) (p : ℝ × ℝ) : 0 ≤ waveDensity V u p :=
  div_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (hV _) (sq_nonneg _))) zero_le_two

private noncomputable def densityDt (V : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  waveDt (waveDt u) p * waveDt u p + waveDx u p * waveDt (waveDx u) p
    + V p.2 * u p * waveDt u p

private theorem continuous_waveDensity (hV : Continuous V) (hu : ContDiff ℝ 2 u) :
    Continuous (waveDensity V u) := by
  have h1 : Continuous (waveDt u) := (contDiff_waveDt (n := 1) hu).continuous
  have h2 : Continuous (waveDx u) := (contDiff_waveDx (n := 1) hu).continuous
  exact (((h1.pow 2).add (h2.pow 2)).add ((hV.comp continuous_snd).mul (hu.continuous.pow 2))
    ).div_const 2

private theorem continuous_densityDt (hV : Continuous V) (hu : ContDiff ℝ 2 u) :
    Continuous (densityDt V u) := by
  have ht : ContDiff ℝ 1 (waveDt u) := contDiff_waveDt (n := 1) hu
  have hx : ContDiff ℝ 1 (waveDx u) := contDiff_waveDx (n := 1) hu
  have htt : Continuous (waveDt (waveDt u)) := (contDiff_waveDt (n := 0) ht).continuous
  have htx : Continuous (waveDt (waveDx u)) := (contDiff_waveDt (n := 0) hx).continuous
  exact ((htt.mul ht.continuous).add (hx.continuous.mul htx)).add
    (((hV.comp continuous_snd).mul hu.continuous).mul ht.continuous)

private theorem hasDerivAt_waveDensity (hu : ContDiff ℝ 2 u) (t x : ℝ) :
    HasDerivAt (fun s => waveDensity V u (s, x)) (densityDt V u (t, x)) t := by
  have ht : ContDiff ℝ 1 (waveDt u) := contDiff_waveDt (n := 1) hu
  have hx : ContDiff ℝ 1 (waveDx u) := contDiff_waveDx (n := 1) hu
  have h1 := hasDerivAt_waveDt (t := t) (x := x) ((ht.differentiable one_ne_zero) _)
  have h2 := hasDerivAt_waveDt (t := t) (x := x) ((hx.differentiable one_ne_zero) _)
  have h3 := hasDerivAt_waveDt (t := t) (x := x) ((hu.differentiable two_ne_zero) _)
  refine ((((h1.fun_pow 2).fun_add (h2.fun_pow 2)).fun_add ((h3.fun_pow 2).const_mul (V x))
    ).div_const 2).congr_deriv ?_
  rw [densityDt]
  push_cast
  ring

/-- The local conservation law `∂_t e = ∂_x (∂_t u ∂_x u)`. -/
private theorem integral_densityDt (hV : Continuous V) (hu : IsPotentialWave V u) (t a b : ℝ) :
    ∫ y in a..b, densityDt V u (t, y)
      = waveDt u (t, b) * waveDx u (t, b) - waveDt u (t, a) * waveDx u (t, a) := by
  have ht : ContDiff ℝ 1 (waveDt u) := contDiff_waveDt (n := 1) hu.contDiff
  have hx : ContDiff ℝ 1 (waveDx u) := contDiff_waveDx (n := 1) hu.contDiff
  refine integral_eq_sub_of_hasDerivAt (f := fun y => waveDt u (t, y) * waveDx u (t, y))
    (fun y _ => ?_) (((continuous_densityDt hV hu.contDiff).comp
      (Continuous.prodMk_right t)).intervalIntegrable _ _)
  have h1 := hasDerivAt_waveDx (t := t) (x := y) ((ht.differentiable one_ne_zero) _)
  have h2 := hasDerivAt_waveDx (t := t) (x := y) ((hx.differentiable one_ne_zero) _)
  refine (h1.mul h2).congr_deriv ?_
  have e := hu.equation (t, y)
  rw [smul_eq_mul] at e
  rw [densityDt, waveDx_waveDt hu.contDiff]
  linear_combination (-waveDt u (t, y)) * e

private theorem hasDerivAt_integral_density (hV : Continuous V) (hu : IsPotentialWave V u)
    (t a b : ℝ) :
    HasDerivAt (fun s => ∫ y in a..b, waveDensity V u (s, y))
      (∫ y in a..b, densityDt V u (t, y)) t := by
  have hc := continuous_densityDt hV hu.contDiff
  have he := continuous_waveDensity hV hu.contDiff
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hc.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => waveDensity V u (s, y)) (F' := fun s y => densityDt V u (s, y))
    (bound := fun _ => M) (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (he.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
    ((he.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
    (hc.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (Eventually.of_forall fun y hy s hs => hM (s, y) ⟨hs, uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun y _ s _ => hasDerivAt_waveDensity hu.contDiff s y)).2

/-- The energy in the shrinking interval `[a + s, b - s]` does not increase. -/
private theorem antitone_cone_energy (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x)
    (hu : IsPotentialWave V u) (a b : ℝ) :
    Antitone fun s => ∫ y in (a + s)..(b - s), waveDensity V u (s, y) := by
  have he := continuous_waveDensity hV hu.contDiff
  have hc := continuous_densityDt hV hu.contDiff
  have hint : ∀ (s a b : ℝ), IntervalIntegrable (fun y => waveDensity V u (s, y)) volume a b :=
    fun s a b => (he.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
  have hdint : ∀ (s a b : ℝ), IntervalIntegrable (fun y => densityDt V u (s, y)) volume a b :=
    fun s a b => (hc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
  -- the two pieces that are cut off
  have side : ∀ (c σ : ℝ), σ ^ 2 = 1 → ∀ s, HasDerivAt
      (fun s => ∫ r in (0 : ℝ)..s, waveDensity V u (s, c + σ * r))
      (waveDensity V u (s, c + σ * s) + ∫ r in (0 : ℝ)..s, densityDt V u (s, c + σ * r)) s := by
    intro c σ _ s
    have hm : Continuous fun p : ℝ × ℝ => (p.1, c + σ * p.2) := by fun_prop
    exact hasDerivAt_integral_self (K := fun s r => waveDensity V u (s, c + σ * r))
      (K' := fun s r => densityDt V u (s, c + σ * r)) (he.comp hm) (hc.comp hm)
      (fun s r => hasDerivAt_waveDensity hu.contDiff s (c + σ * r)) 0 s
  have split : ∀ (f : ℝ → ℝ), Continuous f → ∀ s, ∫ y in (a + s)..(b - s), f y
      = (∫ y in a..b, f y) - (∫ r in (0 : ℝ)..s, f (a + 1 * r))
        - ∫ r in (0 : ℝ)..s, f (b + (-1) * r) := by
    intro f hf s
    have i : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
    have e1 : ∫ r in (0 : ℝ)..s, f (a + 1 * r) = ∫ y in a..(a + s), f y := by
      simp only [one_mul]
      rw [integral_comp_add_left, add_zero]
    have e2 : ∫ r in (0 : ℝ)..s, f (b + (-1) * r) = ∫ y in (b - s)..b, f y := by
      simp only [neg_one_mul, ← sub_eq_add_neg]
      rw [integral_comp_sub_left, sub_zero]
    rw [e1, e2, ← integral_add_adjacent_intervals (i a (a + s)) (i (a + s) b),
      ← integral_add_adjacent_intervals (i (a + s) (b - s)) (i (b - s) b)]
    ring
  have key : ∀ s, HasDerivAt (fun s => ∫ y in (a + s)..(b - s), waveDensity V u (s, y))
      ((waveDt u (s, b - s) * waveDx u (s, b - s) - waveDensity V u (s, b - s))
        - (waveDt u (s, a + s) * waveDx u (s, a + s) + waveDensity V u (s, a + s))) s := by
    intro s
    have h := ((hasDerivAt_integral_density hV hu s a b).sub (side a 1 (one_pow 2) s)).sub
      (side b (-1) (by norm_num) s)
    have e : (fun s => ∫ y in (a + s)..(b - s), waveDensity V u (s, y))
        = ((fun s => ∫ y in a..b, waveDensity V u (s, y))
          - fun s => ∫ r in (0 : ℝ)..s, waveDensity V u (s, a + 1 * r))
          - fun s => ∫ r in (0 : ℝ)..s, waveDensity V u (s, b + (-1) * r) :=
      funext fun s => split _ (he.comp (Continuous.prodMk_right s)) s
    rw [e]
    refine h.congr_deriv ?_
    have d := split _ (hc.comp (Continuous.prodMk_right s)) s
    simp only [Function.comp_def] at d
    have f := integral_densityDt hV hu s (a + s) (b - s)
    rw [d] at f
    rw [show a + 1 * s = a + s by ring, show b + (-1) * s = b - s by ring]
    linear_combination f
  refine antitone_of_hasDerivAt_nonpos key fun s => ?_
  have bound : ∀ p, |waveDt u p * waveDx u p| ≤ waveDensity V u p := fun p => by
    have h := mul_nonneg (hV0 p.2) (sq_nonneg (u p))
    rw [waveDensity, abs_le]
    constructor
    · linear_combination (1 / 2 : ℝ) * sq_nonneg (waveDt u p + waveDx u p)
        + (1 / 2 : ℝ) * h
    · linear_combination (1 / 2 : ℝ) * sq_nonneg (waveDt u p - waveDx u p)
        + (1 / 2 : ℝ) * h
  have h1 := (le_abs_self _).trans (bound (s, b - s))
  have h2 := (neg_le_abs _).trans (bound (s, a + s))
  rw [Pi.zero_apply]
  linarith

private theorem eq_zero_of_compactData_nonneg (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x)
    (hu : IsPotentialWave V u) (hR : HasCompactData u R) (ht : 0 ≤ t) (hx : R + t < |x|) :
    u (t, x) = 0 := by
  have he := continuous_waveDensity hV hu.contDiff
  obtain ⟨δ, hδ, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ R + t + δ < |x| :=
    ⟨(|x| - R - t) / 2, by linarith, by linarith⟩
  set a := x - t - δ with ha
  set b := x + t + δ with hb
  have far : ∀ y ∈ Icc a b, R < |y| := by
    intro y hy
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hδx
      exact lt_of_lt_of_le (by linarith [hy.1]) (le_abs_self y)
    · rw [abs_of_nonpos h] at hδx
      exact lt_of_lt_of_le (by linarith [hy.2]) (neg_le_abs y)
  have data : ∀ y ∈ Icc a b, waveDensity V u (0, y) = 0 := by
    intro y hy
    have h0 := hR y (far y hy)
    have hxd : waveDx u (0, y) = 0 := by
      have h1 := hasDerivAt_waveDx (t := 0) (x := y) ((hu.contDiff.differentiable two_ne_zero) _)
      have h2 : (fun z => u (0, z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (far y hy)]
          with z hz using (hR z hz).1
      exact h1.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h2)
    simp [waveDensity, h0.1, h0.2, hxd]
  have vanish : ∀ s ∈ Icc 0 t, waveDt u (s, x) = 0 := by
    intro s hs
    have hF := antitone_cone_energy hV hV0 hu a b hs.1
    simp only [add_zero, sub_zero] at hF
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := a) (fun y hy => data y
      (by rwa [uIcc_of_le (by linarith : a ≤ b)] at hy)), intervalIntegral.integral_zero] at hF
    have hy : x ∈ Icc (a + s) (b - s) := ⟨by linarith [hs.2], by linarith [hs.2]⟩
    have h0 : waveDensity V u (s, x) = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (waveDensity_nonneg hV0 _)
      have := integral_pos (a := a + s) (b := b - s) (by linarith [hs.2])
        (he.comp (Continuous.prodMk_right s)).continuousOn
        (fun y _ => waveDensity_nonneg hV0 _) ⟨x, hy, hpos⟩
      exact absurd hF (not_le.2 this)
    rw [waveDensity] at h0
    have h1 := mul_nonneg (hV0 x) (sq_nonneg (u (s, x)))
    have h2 : waveDt u (s, x) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (waveDx u (s, x))]) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hc := constant_of_has_deriv_right_zero (f := fun s => u (s, x)) (a := 0) (b := t)
    (hu.contDiff.continuous.comp (Continuous.prodMk_left x)).continuousOn
    (fun s hs => by
      have := hasDerivAt_waveDt (t := s) (x := x) ((hu.contDiff.differentiable two_ne_zero) _)
      rw [vanish s (Ico_subset_Icc_self hs)] at this
      exact this.hasDerivWithinAt)
    t ⟨ht, le_rfl⟩
  rw [hc]
  exact (hR x (by linarith)).1

/-- **The support spreads at most with speed one**: for `V ≥ 0`, a solution whose data vanish
outside `[-R, R]` vanishes for `|x| > R + |t|`. -/
theorem IsPotentialWave.eq_zero_of_compactData (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData u R) (hx : R + |t| < |x|) : u (t, x) = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hx
    exact eq_zero_of_compactData_nonneg hV hV0 hu hR ht hx
  · rw [abs_of_nonpos ht] at hx
    have h := eq_zero_of_compactData_nonneg hV hV0 hu.timeReversal.1 (R := R) (t := -t) (x := x)
      (fun y hy => by
        refine ⟨by simpa using (hR y hy).1, ?_⟩
        rw [hu.timeReversal.2, neg_zero, (hR y hy).2, neg_zero]) (neg_nonneg.2 ht) hx
    simpa using h

/-- Near any time, a solution with compactly supported data and its first derivatives vanish
outside one interval. -/
private theorem eventually_density_eq_zero (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData u R) (t x : ℝ) (hx : R + |t| + 1 < |x|) :
    waveDt u (t, x) = 0 ∧ waveDx u (t, x) = 0 ∧ u (t, x) = 0 := by
  have h : u =ᶠ[𝓝 (t, x)] fun _ => 0 := by
    have o : IsOpen {p : ℝ × ℝ | R + |p.1| < |p.2|} :=
      isOpen_lt (continuous_const.add (continuous_abs.comp continuous_fst))
        (continuous_abs.comp continuous_snd)
    filter_upwards [o.mem_nhds (show R + |t| < |x| by linarith)] with p hp
    exact hu.eq_zero_of_compactData hV hV0 hR hp
  have d := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_const] at d
  change fderiv ℝ u (t, x) = 0 at d
  exact ⟨by rw [waveDt, d, _root_.zero_apply], by rw [waveDx, d, _root_.zero_apply],
    h.self_of_nhds⟩

private theorem waveEnergy_eq_interval (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData u R) (hR0 : 0 ≤ R) {s L : ℝ}
    (hL : R + |s| + 1 < L) :
    Integrable (fun x => waveDensity V u (s, x))
      ∧ waveEnergy V u s = ∫ y in (-L)..L, waveDensity V u (s, y) := by
  have hL0 : 0 ≤ L := by linarith [abs_nonneg s]
  have z : ∀ y ∉ Ioc (-L) L, waveDensity V u (s, y) = 0 := by
    intro y hy
    have hy' : R + |s| + 1 < |y| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h | h
      · exact hL.trans_le (le_trans (by linarith) (neg_le_abs y))
      · exact hL.trans (h.trans_le (le_abs_self y))
    obtain ⟨a, b, c⟩ := eventually_density_eq_zero hu hV hV0 hR s y hy'
    simp [waveDensity, a, b, c]
  have he := (continuous_waveDensity hV hu.contDiff).comp (Continuous.prodMk_right s)
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ z
    exact (he.integrableOn_Icc (a := -L) (b := L)).mono_set Ioc_subset_Icc_self
  · rw [integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero z, waveEnergy]

/-- The energy density of a solution with compactly supported data is integrable. -/
theorem IsPotentialWave.integrable_waveDensity (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData u R) (t : ℝ) :
    Integrable fun x => waveDensity V u (t, x) :=
  (waveEnergy_eq_interval hu hV hV0 (R := max R 0) (L := max R 0 + |t| + 2)
    (fun x hx => hR x ((le_max_left _ _).trans_lt hx)) (le_max_right _ _) (by linarith)).1

/-- **Conservation of energy** for a solution with compactly supported data and `V ≥ 0`. -/
theorem IsPotentialWave.waveEnergy_eq (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData u R) (t : ℝ) :
    waveEnergy V u t = waveEnergy V u 0 := by
  have hR' : HasCompactData u (max R 0) := fun x hx => hR x ((le_max_left _ _).trans_lt hx)
  have key : ∀ t, HasDerivAt (waveEnergy V u) 0 t := by
    intro t
    set L := max R 0 + |t| + 3 with hL
    have h1 : waveEnergy V u =ᶠ[𝓝 t] fun s => ∫ y in (-L)..L, waveDensity V u (s, y) := by
      filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      exact (waveEnergy_eq_interval hu hV hV0 hR' (le_max_right _ _) (by linarith)).2
    have h2 := hasDerivAt_integral_density hV hu t (-L) L
    rw [integral_densityDt hV hu] at h2
    have far : ∀ y : ℝ, |y| = L → waveDt u (t, y) = 0 := fun y hy =>
      (eventually_density_eq_zero hu hV hV0 hR' t y (by linarith)).1
    have hL0 : 0 ≤ L := by
      have := le_max_right R 0
      linarith [abs_nonneg t]
    rw [far L (abs_of_nonneg hL0), far (-L) (by rw [abs_neg, abs_of_nonneg hL0]), zero_mul,
      zero_mul, sub_zero] at h2
    exact h2.congr_of_eventuallyEq h1
  exact is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv) t 0

end PhysicsMath.Mathematics
