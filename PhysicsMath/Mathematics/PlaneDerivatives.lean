module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Partial derivatives of a function of two real variables, and periodic integration by parts

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_fstDeriv`, `hasDerivAt_sndDeriv`, `fstDeriv_sndDeriv_comm`
- `iteratedDeriv_slice`
- `hasDerivAt_intervalIntegral_of_continuous`, `periodic_of_hasDerivAt`,
  `integral_mul_deriv_periodic`
- `integral_mul_deriv_deriv_periodic`: `∫ f g'' = ∫ f'' g` over a period
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- The partial derivative with respect to the first variable. -/
noncomputable def fstDeriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- The partial derivative with respect to the second variable. -/
noncomputable def sndDeriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

variable {f : ℝ × ℝ → ℝ} {n : ℕ}

theorem contDiff_fstDeriv (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (fstDeriv f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem contDiff_sndDeriv (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (sndDeriv f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasDerivAt_fstDeriv {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (s, p.2)) (fstDeriv f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem hasDerivAt_sndDeriv {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y => f (p.1, y)) (sndDeriv f p) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun y => (p.1, y)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem fderiv_apply_eq_partial (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ f p v = v.1 * fstDeriv f p + v.2 * sndDeriv f p := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fstDeriv, sndDeriv]

/-- The first partial derivative is the derivative in the first variable with the second one
held fixed. -/
theorem fstDeriv_eq_of_hasDerivAt {p : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun s => f (s, p.2)) d p.1) : fstDeriv f p = d :=
  (hasDerivAt_fstDeriv hf).unique hd

/-- The second partial derivative is the derivative in the second variable with the first one
held fixed. -/
theorem sndDeriv_eq_of_hasDerivAt {p : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun y => f (p.1, y)) d p.2) : sndDeriv f p = d :=
  (hasDerivAt_sndDeriv hf).unique hd

/-- Partial derivatives commute. -/
theorem fstDeriv_sndDeriv_comm (hf : ContDiff ℝ 2 f) :
    fstDeriv (sndDeriv f) = sndDeriv (fstDeriv f) := by
  funext p
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  have h : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) p w
      = fderiv ℝ (fderiv ℝ f) p w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0)
    = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The derivatives of a slice are the partial derivatives. -/
theorem iteratedDeriv_slice (hf : ContDiff ℝ n f) (t : ℝ) :
    iteratedDeriv n (fun y => f (t, y)) = fun y => sndDeriv^[n] f (t, y) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h1 : deriv (fun y => f (t, y)) = fun y => sndDeriv f (t, y) := funext fun y =>
      (hasDerivAt_sndDeriv (p := (t, y)) (hf.differentiable (by simp) _)).deriv
    rw [iteratedDeriv_succ', h1, ih (contDiff_sndDeriv hf)]
    simp only [Function.iterate_succ_apply]

/-- Differentiation under an interval integral of a function that is continuous in the variable of
integration, with a jointly continuous derivative in the parameter. -/
theorem hasDerivAt_intervalIntegral_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : ℝ → ℝ → E} {a b : ℝ}
    (hF : ∀ s, Continuous (F s)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s x, HasDerivAt (fun s => F s x) (F' s x) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, F' t x) t := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t) (a := a) (b := b) (bound := fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable _ _)
    (hF'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs => hC (s, x)
      ⟨Metric.ball_subset_closedBall hs, Set.uIoc_subset_uIcc hx⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun x _ s _ => hd s x)).2

/-- The derivative of a periodic function is periodic. -/
theorem periodic_of_hasDerivAt {g g' : ℝ → ℝ} {L : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hp : Function.Periodic g L) : Function.Periodic g' L := fun x => by
  have h1 := (hg (x + L)).comp_add_const x L
  have h2 : (fun y => g (y + L)) = g := funext hp
  rw [h2] at h1
  exact h1.unique (hg x)

/-- **Integration by parts over a period**: `∫ f g' = -∫ f' g` if `f` and `g` take the same
values at both ends. -/
theorem integral_mul_deriv_periodic {f f' g g' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hfc : IntervalIntegrable f' volume 0 L) (hgc : IntervalIntegrable g' volume 0 L)
    (hpf : f L = f 0) (hpg : g L = g 0) :
    ∫ x in (0 : ℝ)..L, f x * g' x = -∫ x in (0 : ℝ)..L, f' x * g x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hg x)
    hfc hgc, hpf, hpg, sub_self, zero_sub]

/-- **Integration by parts twice over a period**: `∫ f g'' = ∫ f'' g`. -/
theorem integral_mul_deriv_deriv_periodic {f f' f'' g g' g'' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hfc : Continuous f'') (hgc : Continuous g'')
    (hpf : f L = f 0) (hpf' : f' L = f' 0) (hpg : g L = g 0) (hpg' : g' L = g' 0) :
    ∫ x in (0 : ℝ)..L, f x * g'' x = ∫ x in (0 : ℝ)..L, f'' x * g x := by
  have c : ∀ {h h' : ℝ → ℝ}, (∀ x, HasDerivAt h (h' x) x) → Continuous h := fun hh =>
    continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  rw [integral_mul_deriv_periodic hf hg' ((c hf').intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) hpf hpg',
    integral_mul_deriv_periodic hf' hg (hfc.intervalIntegrable _ _)
      ((c hg').intervalIntegrable _ _) hpf' hpg, neg_neg]

end PhysicsMath.Mathematics
