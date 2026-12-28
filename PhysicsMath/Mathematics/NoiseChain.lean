module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Recursions with additive Gaussian noise

The values `x_1, …, x_n` of `x_{k+1} = m (x_k) + Δ_k`, with independent Gaussian `Δ_k`, have the
product of the Gaussian transition densities as their joint density. Pure probability theory; no
physical assumption is used.

## Main definitions
- `noiseChain m n x₀ Δ`: the values of the recursion

## Main results
- `map_noiseChain`: the joint density
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysicsMath.Mathematics

/-- The values `x_1, …, x_n` of the recursion `x_{k+1} = m (x_k) + Δ_k` that starts at `x₀`. -/
def noiseChain (m : ℝ → ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => Fin.elim0
  | n + 1, x₀, Δ =>
      Fin.cons (m x₀ + Δ 0) (noiseChain m n (m x₀ + Δ 0) (Fin.tail Δ))

/-- The values satisfy `x_{k+1} = m (x_k) + Δ_k`. -/
theorem noiseChain_apply (m : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) (Δ : Fin n → ℝ) (k : Fin n) :
    noiseChain m n x₀ Δ k
      = m (Fin.cons (α := fun _ => ℝ) x₀ (noiseChain m n x₀ Δ) k.castSucc) + Δ k := by
  induction n generalizing x₀ with
  | zero => exact k.elim0
  | succ n ih =>
    cases k using Fin.cases with
    | zero => simp [noiseChain]
    | succ j =>
      have h := ih (m x₀ + Δ 0) (Fin.tail Δ) j
      simp only [noiseChain, Fin.cons_succ, ← Fin.succ_castSucc]
      exact h

private theorem measurable_noiseChain {m : ℝ → ℝ} (hm : Measurable m) (n : ℕ) :
    Measurable fun z : ℝ × (Fin n → ℝ) => noiseChain m n z.1 z.2 := by
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    have h1 : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) => m z.1 + z.2 0 :=
      (hm.comp measurable_fst).add ((measurable_pi_apply 0).comp measurable_snd)
    have h2 : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) => Fin.tail z.2 :=
      Measurable.of_eval fun k => (measurable_pi_apply k.succ).comp measurable_snd
    have h3 := ih.comp (h1.prodMk h2)
    refine Measurable.of_eval fun k => ?_
    cases k using Fin.cases with
    | zero => simpa only [noiseChain, Fin.cons_zero] using h1
    | succ j =>
      simp only [noiseChain, Fin.cons_succ]
      exact (measurable_pi_apply j).comp h3

private theorem measurable_transitionDensity {β : Type*} [MeasurableSpace β] {m : ℝ → ℝ}
    (hm : Measurable m) (v : ℝ≥0) {n : ℕ} {a : β → ℝ} (ha : Measurable a) {b : β → Fin n → ℝ}
    (hb : Measurable b) :
    Measurable fun z =>
      ∏ k : Fin n, gaussianPDF (m (Fin.cons (α := fun _ => ℝ) (a z) (b z) k.castSucc)) v
        (b z k) := by
  refine Finset.measurable_prod _ fun k _ => ?_
  have h1 : Measurable fun z => Fin.cons (α := fun _ => ℝ) (a z) (b z) k.castSucc := by
    generalize k.castSucc = i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ha
    | succ j =>
      simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp hb
  have h2 : Measurable fun z => m (Fin.cons (α := fun _ => ℝ) (a z) (b z) k.castSucc) :=
    hm.comp h1
  have h3 : Measurable fun z => b z k := (measurable_pi_apply k).comp hb
  unfold gaussianPDF gaussianPDFReal
  fun_prop

private theorem lintegral_pi_succ (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ)
      = ∫⁻ a, ∫⁻ y, F (Fin.cons a y) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← h.lintegral_comp hF, lintegral_prod]
  · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero']
  · exact (hF.comp (MeasurableEquiv.measurable _)).aemeasurable

private theorem lintegral_noiseChain {m : ℝ → ℝ} (hm : Measurable m) {v : ℝ≥0} (hv : v ≠ 0)
    (n : ℕ) : ∀ (x₀ : ℝ) (F : (Fin n → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ Δ, F (noiseChain m n x₀ Δ) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)
        = ∫⁻ y, (∏ k : Fin n,
            gaussianPDF (m (Fin.cons (α := fun _ => ℝ) x₀ y k.castSucc)) v (y k)) * F y := by
  induction n with
  | zero =>
    intro x₀ F _
    have h : ∀ y : Fin 0 → ℝ, F y = F Fin.elim0 := fun y => congrArg F (Subsingleton.elim _ _)
    simp [h, volume_pi]
  | succ n ih =>
    intro x₀ F hF
    have hE : Measurable fun Δ => F (noiseChain m (n + 1) x₀ Δ) :=
      hF.comp ((measurable_noiseChain hm (n + 1)).comp (measurable_prodMk_left (x := x₀)))
    have hρ : Measurable fun y : Fin (n + 1) → ℝ =>
        (∏ k : Fin (n + 1),
          gaussianPDF (m (Fin.cons (α := fun _ => ℝ) x₀ y k.castSucc)) v (y k)) * F y :=
      (measurable_transitionDensity hm v measurable_const measurable_id).mul hF
    have hρn : Measurable fun z : ℝ × (Fin n → ℝ) => ∏ k : Fin n,
        gaussianPDF (m (Fin.cons (α := fun _ => ℝ) z.1 z.2 k.castSucc)) v (z.2 k) :=
      measurable_transitionDensity hm v measurable_fst measurable_snd
    set G : ℝ → ℝ≥0∞ := fun a => ∫⁻ y, (∏ k : Fin n,
      gaussianPDF (m (Fin.cons (α := fun _ => ℝ) a y k.castSucc)) v (y k))
        * F (Fin.cons a y) with hG
    have hcons : Measurable fun z : ℝ × (Fin n → ℝ) => F (Fin.cons z.1 z.2) := by
      refine hF.comp (Measurable.of_eval fun k => ?_)
      cases k using Fin.cases with
      | zero => simpa using measurable_fst
      | succ j =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hGm : Measurable G := (hρn.mul hcons).lintegral_prod_right'
    -- the left side: one increment, then the others
    have hL : ∫⁻ Δ, F (noiseChain m (n + 1) x₀ Δ)
          ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 v)
        = ∫⁻ d, G (m x₀ + d) ∂gaussianReal 0 v := by
      rw [lintegral_pi_succ _ n hE]
      refine lintegral_congr fun d => ?_
      simp only [noiseChain, Fin.cons_zero, Fin.tail_cons]
      exact ih (m x₀ + d) (fun y => F (Fin.cons (m x₀ + d) y))
        (hcons.comp (measurable_prodMk_left (x := m x₀ + d)))
    have hshift : ∫⁻ d, G (m x₀ + d) ∂gaussianReal 0 v
        = ∫⁻ a, gaussianPDF (m x₀) v a * G a := by
      rw [← lintegral_map hGm (measurable_const_add (m x₀)), gaussianReal_map_const_add,
        zero_add, gaussianReal_of_var_ne_zero _ hv,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hGm]
      simp only [Pi.mul_apply]
    -- the right side: the first position, then the others
    rw [hL, hshift, volume_pi, lintegral_pi_succ _ n hρ]
    refine lintegral_congr fun a => ?_
    have h1 : Measurable fun y : Fin n → ℝ => (∏ k : Fin n,
        gaussianPDF (m (Fin.cons (α := fun _ => ℝ) a y k.castSucc)) v (y k))
          * F (Fin.cons a y) :=
      (measurable_transitionDensity hm v measurable_const measurable_id).mul
        (hcons.comp (measurable_prodMk_left (x := a)))
    rw [hG, ← volume_pi]
    dsimp only
    rw [← lintegral_const_mul _ h1]
    refine lintegral_congr fun y => ?_
    simp only [Fin.prod_univ_succ (n := n), Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
      ← Fin.succ_castSucc, mul_assoc]

/-- **The density of the values** of the recursion with independent Gaussian increments of variance
`v` is the product of the Gaussian transition densities. -/
theorem map_noiseChain {m : ℝ → ℝ} (hm : Measurable m) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ)
    (x₀ : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (noiseChain m n x₀)
      = volume.withDensity fun y => ∏ k : Fin n,
          gaussianPDF (m (Fin.cons (α := fun _ => ℝ) x₀ y k.castSucc)) v (y k) := by
  have hE : Measurable (noiseChain m n x₀) :=
    (measurable_noiseChain hm n).comp (measurable_prodMk_left (x := x₀))
  have hρ : Measurable fun y : Fin n → ℝ => ∏ k : Fin n,
      gaussianPDF (m (Fin.cons (α := fun _ => ℝ) x₀ y k.castSucc)) v (y k) :=
    measurable_transitionDensity hm v measurable_const measurable_id
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hE, lintegral_withDensity_eq_lintegral_mul _ hρ hF,
    lintegral_noiseChain hm hv n x₀ F hF]
  simp only [Pi.mul_apply]

end PhysicsMath.Mathematics
