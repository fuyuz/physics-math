module

public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Identities for the curl and the divergence

Facts about `curl` and `divergence` on `Fin 3 → ℝ`. Pure analysis; no physical assumption is used.
They are stated here because `curl` is defined in `Electromagnetism/Electrostatics`.

## Main results
- `curl_add_const_mul`, `curl_const_smul`, `curl_congr_of_eventuallyEq`
- `divergence_curl`: `∇·(∇×V) = 0`
- `curl_gradient`: `∇×(∇χ) = 0`
- `integral_dot_curl`: `∫ B·(∇×a) = ∫ a·(∇×B)`
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff Topology

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {V W B a : Space → Space} {χ : Space → ℝ} {x : Space}

theorem contDiff_curl {n : ℕ∞ω} (hV : ContDiff ℝ (n + 1) V) : ContDiff ℝ n (curl V) := by
  have h : ∀ i k : Fin 3, ContDiff ℝ n (partialDeriv i fun z => V z k) := fun i k =>
    contDiff_partialDeriv (contDiff_pi.1 hV k)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> exact (h _ _).sub (h _ _)

theorem continuous_curl (hV : ContDiff ℝ 1 V) : Continuous (curl V) :=
  (contDiff_curl (n := 0) (by simpa using hV)).continuous

/-- `∇×(V + c W) = ∇×V + c ∇×W`. -/
theorem curl_add_const_mul (hV : Differentiable ℝ V) (hW : Differentiable ℝ W) (c : ℝ)
    (x : Space) (i : Fin 3) : curl (V + c • W) x i = curl V x i + c * curl W x i := by
  have h : ∀ m k : Fin 3, partialDeriv m (fun z => (V + c • W) z k) x
      = partialDeriv m (fun z => V z k) x + c * partialDeriv m (fun z => W z k) x := by
    intro m k
    have hVk := differentiable_pi.1 hV k x
    have hWk := differentiable_pi.1 hW k x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_add hVk (hWk.const_mul c), partialDeriv_const_mul c hWk]
  fin_cases i <;> simp [curl, -Pi.add_apply, -Pi.smul_apply, h] <;> ring

/-- The curl only depends on the field near the point. -/
theorem curl_congr_of_eventuallyEq (h : V =ᶠ[𝓝 x] W) : curl V x = curl W x := by
  have hd : ∀ m k : Fin 3, partialDeriv m (fun z => V z k) x = partialDeriv m (fun z => W z k) x :=
    fun m k => partialDeriv_congr_of_eventuallyEq
      (by filter_upwards [h] with y hy using by rw [hy]) m
  funext i
  fin_cases i <;> simp [curl, hd]

theorem curl_const_smul (hV : DifferentiableAt ℝ V x) (c : ℝ) :
    curl (fun y => c • V y) x = c • curl V x := by
  have h : ∀ m k : Fin 3, partialDeriv m (fun z => (c • V z) k) x
      = c * partialDeriv m (fun z => V z k) x := fun m k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact partialDeriv_const_mul c (differentiableAt_pi.1 hV k)
  funext i
  fin_cases i <;> simp [curl, -Pi.smul_apply, h] <;> ring

/-- `∇·(∇×V) = 0` for a `C²` field. -/
theorem divergence_curl (hV : ContDiff ℝ 2 V) (x : Space) : divergence (curl V) x = 0 := by
  have h : ∀ m k : Fin 3, DifferentiableAt ℝ (partialDeriv m fun z => V z k) x := fun m k =>
    (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hV k)).differentiable one_ne_zero x
  have hc : ∀ i m k : Fin 3, partialDeriv i (partialDeriv m fun z => V z k) x
      = partialDeriv m (partialDeriv i fun z => V z k) x := fun i m k =>
    partialDeriv_comm (contDiff_pi.1 hV k) i m x
  simp only [divergence, Fin.sum_univ_three, curl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [partialDeriv_sub (h _ _) (h _ _), partialDeriv_sub (h _ _) (h _ _),
    partialDeriv_sub (h _ _) (h _ _), hc 0 1 2, hc 0 2 1, hc 1 2 0]
  ring

/-- `∇×(∇χ) = 0` for a `C²` function. -/
theorem curl_gradient (hχ : ContDiff ℝ 2 χ) (x : Space) :
    curl (fun y i => partialDeriv i χ y) x = 0 := by
  funext i
  fin_cases i <;> simp [curl, partialDeriv_comm hχ 1 2, partialDeriv_comm hχ 2 0,
    partialDeriv_comm hχ 0 1]

/-- `∫ B·(∇×a) = ∫ a·(∇×B)` for `C¹` fields, if `a` has compact support. -/
theorem integral_dot_curl (hB : ContDiff ℝ 1 B) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    ∫ x, ∑ i, B x i * curl a x i = ∫ x, ∑ i, a x i * curl B x i := by
  have hBk : ∀ k, ContDiff ℝ 1 fun z => B z k := contDiff_pi.1 hB
  have hak : ∀ k, ContDiff ℝ 1 fun z => a z k := contDiff_pi.1 ha
  have hsk : ∀ k, HasCompactSupport fun z => a z k := fun k =>
    has.comp_left (g := fun v : Space => v k) (Pi.zero_apply k)
  have hI : ∀ i m k : Fin 3,
      Integrable fun x => B x i * partialDeriv m (fun z => a z k) x := fun i m k =>
    integrable_mul_of_hasCompactSupport (hBk i).continuous (continuous_partialDeriv (hak k))
      (hasCompactSupport_partialDeriv (hsk k))
  have hJ : ∀ i m k : Fin 3,
      Integrable fun x => partialDeriv m (fun z => B z i) x * a x k := fun i m k =>
    integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hBk i)) (hak k).continuous
      (hsk k)
  have hp : ∀ i m k : Fin 3, ∫ x, B x i * partialDeriv m (fun z => a z k) x
      = -∫ x, partialDeriv m (fun z => B z i) x * a x k := fun i m k =>
    integral_mul_partialDeriv (hBk i) (hak k) (hsk k) m
  have hL : (fun x => ∑ i, B x i * curl a x i) = fun x =>
      (B x 0 * partialDeriv 1 (fun z => a z 2) x - B x 0 * partialDeriv 2 (fun z => a z 1) x)
      + (B x 1 * partialDeriv 2 (fun z => a z 0) x - B x 1 * partialDeriv 0 (fun z => a z 2) x)
      + (B x 2 * partialDeriv 0 (fun z => a z 1) x
        - B x 2 * partialDeriv 1 (fun z => a z 0) x) := by
    funext x
    simp only [Fin.sum_univ_three, curl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hR : (fun x => ∑ i, a x i * curl B x i) = fun x =>
      (partialDeriv 1 (fun z => B z 2) x * a x 0 - partialDeriv 2 (fun z => B z 1) x * a x 0)
      + (partialDeriv 2 (fun z => B z 0) x * a x 1 - partialDeriv 0 (fun z => B z 2) x * a x 1)
      + (partialDeriv 0 (fun z => B z 1) x * a x 2
        - partialDeriv 1 (fun z => B z 0) x * a x 2) := by
    funext x
    simp only [Fin.sum_univ_three, curl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have h6 : ∀ {f₁ f₂ f₃ f₄ f₅ f₆ : Space → ℝ}, Integrable f₁ → Integrable f₂ →
      Integrable f₃ → Integrable f₄ → Integrable f₅ → Integrable f₆ →
      ∫ x, (f₁ x - f₂ x) + (f₃ x - f₄ x) + (f₅ x - f₆ x)
        = ((∫ x, f₁ x) - ∫ x, f₂ x) + ((∫ x, f₃ x) - ∫ x, f₄ x)
          + ((∫ x, f₅ x) - ∫ x, f₆ x) := by
    intro f₁ f₂ f₃ f₄ f₅ f₆ h₁ h₂ h₃ h₄ h₅ h₆
    have h12 : Integrable fun x => f₁ x - f₂ x := h₁.sub h₂
    have h34 : Integrable fun x => f₃ x - f₄ x := h₃.sub h₄
    have h56 : Integrable fun x => f₅ x - f₆ x := h₅.sub h₆
    have h14 : Integrable fun x => (f₁ x - f₂ x) + (f₃ x - f₄ x) := h12.add h34
    rw [integral_add h14 h56, integral_add h12 h34, integral_sub h₁ h₂, integral_sub h₃ h₄,
      integral_sub h₅ h₆]
  rw [hL, hR, h6 (hI _ _ _) (hI _ _ _) (hI _ _ _) (hI _ _ _) (hI _ _ _) (hI _ _ _),
    h6 (hJ _ _ _) (hJ _ _ _) (hJ _ _ _) (hJ _ _ _) (hJ _ _ _) (hJ _ _ _),
    hp, hp, hp, hp, hp, hp]
  ring

end PhysicsMath.CondensedMatter.Superconductivity
