module

public import PhysicsMath.Mathematics.GaussianInterpolation

/-!
# Elementary properties of `E log ∑ w σ exp (X σ)`

A lower bound by a single term, the relabelling of the states, and additivity for two independent
systems. Pure probability theory; no physical assumption is used.

## Main results
- `log_le_gaussianLogSum`
- `gaussianLogSum_comp_equiv`
- `gaussianLogSum_prod`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace PhysicsMath.Mathematics

variable {S T J K L : Type*} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype L]

/-- The mean of the logarithm is at least the logarithm of the weight of any one state. -/
theorem log_le_gaussianLogSum {w : S → ℝ} (hw : ∀ σ, 0 < w σ) (c : S → J → ℝ) (σ : S) :
    log (w σ) ≤ gaussianLogSum w c := by
  have : Nonempty S := ⟨σ⟩
  have hX : ∀ j, Integrable (fun g : J → ℝ => c σ j * g j) (stdGaussianPi J) := fun j =>
    ((HasExponentialGrowth.eval j).integrable
      (measurable_pi_apply j).aestronglyMeasurable).const_mul _
  have h0 : ∫ g : J → ℝ, ∑ j, c σ j * g j ∂stdGaussianPi J = 0 := by
    rw [integral_finsetSum _ fun j _ => hX j]
    refine sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : J => gaussianReal 0 1) (i := j)
      (f := fun x => x) aestronglyMeasurable_id, integral_id_gaussianReal, mul_zero]
  have hle : ∀ g : J → ℝ, log (w σ) + ∑ j, c σ j * g j ≤ log (expSum w c g) := fun g => by
    have h := log_le_log (mul_pos (hw σ) (exp_pos _))
      (single_le_sum (f := fun σ => w σ * exp (∑ j, c σ j * g j))
        (fun τ _ => (mul_pos (hw τ) (exp_pos _)).le) (mem_univ σ))
    rwa [log_mul (hw σ).ne' (exp_ne_zero _), log_exp] at h
  have hsum := integrable_finsetSum univ fun j _ => hX j
  have h := integral_mono (g := fun g => log (expSum w c g))
    ((integrable_const (log (w σ))).add hsum) (integrable_log_expSum hw) hle
  rw [integral_add' (integrable_const _) hsum, h0] at h
  unfold gaussianLogSum
  simpa using h

/-- The value does not depend on the names of the states. -/
theorem gaussianLogSum_comp_equiv (e : T ≃ S) (w : S → ℝ) (c : S → J → ℝ) :
    gaussianLogSum (fun τ => w (e τ)) (fun τ => c (e τ)) = gaussianLogSum w c := by
  refine integral_congr_ae (.of_forall fun g => congrArg log ?_)
  exact Equiv.sum_comp e fun σ => w σ * exp (∑ j, c σ j * g j)

/-- **Two independent systems**: the value is additive. -/
theorem gaussianLogSum_prod [Nonempty S] [Nonempty T] {w : S → ℝ} {v : T → ℝ}
    (hw : ∀ σ, 0 < w σ) (hv : ∀ τ, 0 < v τ) (a : S → K → ℝ) (b : T → L → ℝ) :
    gaussianLogSum (fun p : S × T => w p.1 * v p.2) (fun p => Sum.elim (a p.1) (b p.2))
      = gaussianLogSum w a + gaussianLogSum v b := by
  have hZ : ∀ g : K ⊕ L → ℝ, expSum (fun p : S × T => w p.1 * v p.2)
        (fun p => Sum.elim (a p.1) (b p.2)) g
      = expSum w a (fun k => g (.inl k)) * expSum v b (fun l => g (.inr l)) := fun g => by
    simp only [expSum, sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, exp_add]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring
  have hlog : ∀ g : K ⊕ L → ℝ, log (expSum (fun p : S × T => w p.1 * v p.2)
        (fun p => Sum.elim (a p.1) (b p.2)) g)
      = log (expSum w a (fun k => g (.inl k))) + log (expSum v b (fun l => g (.inr l))) :=
    fun g => by rw [hZ, log_mul (expSum_pos hw _).ne' (expSum_pos hv _).ne']
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ L => ℝ)
    (fun _ => gaussianReal 0 1)
  have h1 : Integrable (fun g : K ⊕ L → ℝ => log (expSum w a (fun k => g (.inl k))))
      (stdGaussianPi (K ⊕ L)) :=
    hmp.integrable_comp_of_integrable
      (g := fun p : (K → ℝ) × (L → ℝ) => log (expSum w a p.1))
      ((integrable_log_expSum hw).comp_fst _)
  have h2 : Integrable (fun g : K ⊕ L → ℝ => log (expSum v b (fun l => g (.inr l))))
      (stdGaussianPi (K ⊕ L)) :=
    hmp.integrable_comp_of_integrable
      (g := fun p : (K → ℝ) × (L → ℝ) => log (expSum v b p.2))
      ((integrable_log_expSum hv).comp_snd _)
  unfold gaussianLogSum
  simp only [hlog]
  rw [integral_add h1 h2, integral_comp_inl_stdGaussianPi (L := L) (fun g => log (expSum w a g)),
    integral_comp_inr_stdGaussianPi (K := K) (fun g => log (expSum v b g))]

end PhysicsMath.Mathematics
