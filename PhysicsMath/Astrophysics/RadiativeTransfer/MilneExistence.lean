module

public import PhysicsMath.Astrophysics.RadiativeTransfer.Milne

/-!
# Milne's problem: existence of a solution

The equation `q = Λq + E₃/2` of a grey atmosphere in radiative equilibrium (`Milne.lean`) has a
solution with `1/2 ≤ q ≤ 1`: the iteration that starts with `q₀ = 1/2` increases, because
`E₃ ≥ E₂/2`, and stays below `1`, because `E₃ ≤ E₂`. It converges, and `Λ` smooths, so that the
limit is continuous.

## Physical assumptions
- The equation of transfer in a plane atmosphere with no light from outside, a grey opacity and
  radiative equilibrium `S = J` are inputs that describe the system.

## Main results
- `exists_isHopfFunction`

## References
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
- E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, Mon. Not. R.
  Astron. Soc. 90, 287 (1930)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {τ μ : ℝ} {q : ℝ → ℝ}

/-! ### Existence -/

/-- The iteration `q ↦ Λq + E₃/2`, continued by its value at the surface to `τ < 0`. -/
private noncomputable def hopfStep (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  lambdaOp q (max τ 0) + integralExpE 3 (max τ 0) / 2

private noncomputable def hopfIterate : ℕ → ℝ → ℝ
  | 0 => fun _ => 1 / 2
  | n + 1 => hopfStep (hopfIterate n)

private theorem abs_hopfStep_sub_le (hq : SourceGrowth q 1 0) (x y : ℝ) :
    |hopfStep q x - hopfStep q y| ≤ 5 * √|x - y| := by
  have hx := le_max_right x 0
  have hy := le_max_right y 0
  have hxy : |max x 0 - max y 0| ≤ |x - y| := abs_max_sub_max_le_abs _ _ _
  have h1 := abs_lambdaOp_sub_le hq hx hy
  have h2 : |integralExpE 3 (max x 0) - integralExpE 3 (max y 0)| ≤ √|max x 0 - max y 0| := by
    set d := |max x 0 - max y 0| with hd
    rcases le_total d 1 with hd1 | hd1
    · refine (abs_integralExpE_three_sub_le hx hy).trans (le_sqrt_of_sq_le ?_)
      rw [sq]
      exact mul_le_of_le_one_left (abs_nonneg _) hd1
    · have h1 : 1 ≤ √d := by
        rw [le_sqrt zero_le_one (abs_nonneg _), one_pow]
        exact hd1
      refine le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) h1 <;>
      · have a := integralExpE_nonneg 3 (max x 0)
        have b := integralExpE_nonneg 3 (max y 0)
        have a' := (integralExpE_three_le_two hx).trans (integralExpE_two_le_one hx)
        have b' := (integralExpE_three_le_two hy).trans (integralExpE_two_le_one hy)
        linarith
  have h3 := sqrt_le_sqrt hxy
  have e : hopfStep q x - hopfStep q y = (lambdaOp q (max x 0) - lambdaOp q (max y 0))
      + (integralExpE 3 (max x 0) - integralExpE 3 (max y 0)) / 2 := by
    simp only [hopfStep]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  linarith [sqrt_nonneg |x - y|]

private theorem continuous_of_abs_sub_le_sqrt {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x y, |f x - f y| ≤ C * √|x - y|) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : Tendsto (fun y => C * √|y - x|) (𝓝 x) (𝓝 0) := by
    have hc : Continuous fun y => C * √|y - x| := by fun_prop
    simpa using hc.tendsto x
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => by
      rw [Real.norm_eq_abs]
      exact h y x) h0)

private theorem sourceGrowth_of_mem (hc : Continuous q) (h : ∀ t, q t ∈ Icc (1 / 2 : ℝ) 1) :
    SourceGrowth q 1 0 :=
  ⟨hc, fun t _ => by
    rw [abs_of_nonneg (le_trans (by norm_num) (h t).1), zero_mul, add_zero]
    exact (h t).2⟩

private theorem hopfStep_mem (hq : SourceGrowth q 1 0) (h : ∀ t, q t ∈ Icc (1 / 2 : ℝ) 1) (τ : ℝ) :
    hopfStep q τ ∈ Icc (1 / 2 : ℝ) 1 := by
  have hτ := le_max_right τ 0
  have h1 := lambdaOp_mono (sourceGrowth_const (1 / 2)) hq hτ fun t _ => (h t).1
  have h2 := lambdaOp_mono hq (sourceGrowth_const 1) hτ fun t _ => (h t).2
  rw [lambdaOp_const _ hτ] at h1 h2
  have h3 := integralExpE_two_le_two_mul_three hτ
  have h4 := integralExpE_three_le_two hτ
  refine ⟨?_, ?_⟩ <;> unfold hopfStep <;> linarith

private theorem hopfIterate_spec (n : ℕ) :
    Continuous (hopfIterate n) ∧ ∀ t, hopfIterate n t ∈ Icc (1 / 2 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨continuous_const, fun _ => by norm_num [hopfIterate]⟩
  | succ n ih =>
    have hg := sourceGrowth_of_mem ih.1 ih.2
    exact ⟨continuous_of_abs_sub_le_sqrt (abs_hopfStep_sub_le hg), hopfStep_mem hg ih.2⟩

private theorem hopfIterate_le_succ (n : ℕ) (t : ℝ) : hopfIterate n t ≤ hopfIterate (n + 1) t := by
  induction n generalizing t with
  | zero => exact ((hopfIterate_spec 1).2 t).1
  | succ n ih =>
    have h1 := sourceGrowth_of_mem (hopfIterate_spec n).1 (hopfIterate_spec n).2
    have h2 := sourceGrowth_of_mem (hopfIterate_spec (n + 1)).1 (hopfIterate_spec (n + 1)).2
    exact add_le_add (lambdaOp_mono h1 h2 (le_max_right t 0) fun s _ => ih s) le_rfl

private theorem tendsto_lambdaOp_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, SourceGrowth (f n) 1 0)
    (h : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (hτ : 0 ≤ τ) :
    Tendsto (fun n => lambdaOp (f n) τ) atTop (𝓝 (lambdaOp g τ)) := by
  have hb : ∀ n t, 0 ≤ t → |f n t| ≤ 1 := fun n t ht => by simpa using (hf n).bound t ht
  have hout : ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun n => outward (f n) τ μ) atTop (𝓝 (outward g τ μ)) := fun μ hμ => by
    refine tendsto_integral_of_dominated_convergence (fun s => exp (-s))
      (fun n => (((hf n).continuous.comp (by fun_prop)).mul
        (by fun_prop : Continuous fun s : ℝ => exp (-s))).aestronglyMeasurable)
      integrableOn_exp_neg' (fun n => (ae_restrict_mem measurableSet_Ioi).mono
        fun s (hs : 0 < s) => ?_) (ae_of_all _ fun s => (h _).mul_const _)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (exp_pos _).le
      (hb n _ (add_nonneg hτ (mul_nonneg hμ.1.le hs.le)))
  have hin : ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun n => inward (f n) τ μ) atTop (𝓝 (inward g τ μ)) := fun μ hμ => by
    have hX : 0 ≤ τ / μ := div_nonneg hτ hμ.1.le
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => exp (-s))
      (Eventually.of_forall fun n => (((hf n).continuous.comp (by fun_prop)).mul
        (by fun_prop : Continuous fun s : ℝ => exp (-s))).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s : ℝ => exp (-s)).intervalIntegrable _ _)
      (ae_of_all _ fun s _ => (h _).mul_const _)
    rw [uIoc_of_le hX] at hs
    have h1 := (le_div_iff₀ hμ.1).1 hs.2
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (exp_pos _).le (hb n _ (by linarith))
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + 1)
    (Eventually.of_forall fun n => ((intervalIntegrable_outward (hf n) hτ).add
      (intervalIntegrable_inward (hf n) hτ)).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun n => ae_of_all _ fun μ hμ => ?_) intervalIntegrable_const
    (ae_of_all _ fun μ hμ => ?_)).div_const 2
  · rw [uIoc_of_le zero_le_one] at hμ
    exact (norm_add_le _ _).trans (add_le_add (abs_outward_le_of_bounded (hf n) hτ hμ)
      (abs_inward_le_of_bounded (hf n) hτ hμ.1))
  · rw [uIoc_of_le zero_le_one] at hμ
    exact (hout μ hμ).add (hin μ hμ)

/-- **Milne's problem has a solution**, with `1/2 ≤ q ≤ 1`: the iteration that starts with
`q = 1/2` increases and stays below `1`. -/
theorem exists_isHopfFunction : ∃ q, IsHopfFunction 1 q ∧ ∀ τ, q τ ∈ Icc (1 / 2 : ℝ) 1 := by
  set q : ℝ → ℝ := fun t => ⨆ n, hopfIterate n t with hq
  have hbdd : ∀ t, BddAbove (range fun n => hopfIterate n t) := fun t =>
    ⟨1, forall_mem_range.2 fun n => ((hopfIterate_spec n).2 t).2⟩
  have hlim : ∀ t, Tendsto (fun n => hopfIterate n t) atTop (𝓝 (q t)) := fun t =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hopfIterate_le_succ n t) (hbdd t)
  have hmem : ∀ t, q t ∈ Icc (1 / 2 : ℝ) 1 := fun t =>
    isClosed_Icc.mem_of_tendsto (hlim t) (Eventually.of_forall fun n => (hopfIterate_spec n).2 t)
  have hcont : Continuous q := by
    refine continuous_of_abs_sub_le_sqrt (C := 5) fun x y => ?_
    refine le_of_tendsto (((hlim x).sub (hlim y)).abs.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun n => ?_)
    exact abs_hopfStep_sub_le
      (sourceGrowth_of_mem (hopfIterate_spec n).1 (hopfIterate_spec n).2) x y
  have hg := sourceGrowth_of_mem hcont hmem
  refine ⟨q, ⟨hcont, ⟨1, fun t _ => by simpa using hg.bound t ‹_›⟩, fun τ hτ => ?_⟩, hmem⟩
  have h1 := (tendsto_lambdaOp_of_tendsto
    (fun n => sourceGrowth_of_mem (hopfIterate_spec n).1 (hopfIterate_spec n).2) hlim
    hτ).add_const (integralExpE 3 τ / 2)
  have h2 : Tendsto (fun n => hopfIterate (n + 1) τ) atTop (𝓝 (q τ)) :=
    (hlim τ).comp (tendsto_add_atTop_nat 1)
  have e : (fun n => hopfIterate (n + 1) τ)
      = fun n => lambdaOp (hopfIterate n) τ + integralExpE 3 τ / 2 := by
    funext n
    change hopfStep (hopfIterate n) τ = _
    rw [hopfStep, max_eq_left hτ]
  rw [e] at h2
  rw [one_mul]
  exact tendsto_nhds_unique h2 h1

end PhysicsMath.Astrophysics.RadiativeTransfer
