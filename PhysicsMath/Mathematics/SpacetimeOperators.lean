module

public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Gradient, divergence, curl and Laplacian of fields on spacetime

The first coordinate of `Fin (n + 1) → ℝ` is the time and the others are the position. The
operators of this file differentiate only in the directions of space, so `∂_i` is
`partialDeriv i.succ`. The components of a field may lie in any normed space, for example `ℝ` for
real fields and `ℂ` for plane waves. Pure analysis; no physical assumption is used.

For fields that do not depend on the time see `Electromagnetism/Electrostatics`, and for the
Laplacian of a function on space `laplacian` in `Mathematics/MaximumPrinciple`.

## Main definitions
- `spatialGradient f`: `∂_i f`
- `spatialDiv F`: `∇ · F = ∂_i F_i`
- `spatialCurl F`: `∇ × F`
- `spatialLaplacian f`: `Δf = ∂_i ∂_i f`

## Main results
- `contDiff_spatialGradient`, `contDiff_spatialDiv`
- `spatialDiv_add`, `spatialDiv_sub`, `spatialDiv_const_smul`, `spatialCurl_sub`,
  `spatialCurl_const_smul`
- `partialDeriv_spatialDiv`: partial derivatives commute with the divergence
- `spatialDiv_spatialCurl`: `∇ · (∇ × F) = 0`
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {m : ℕ∞ω}

/-- The spatial gradient `∂_i f` of a field. -/
noncomputable def spatialGradient (f : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    Fin n → E :=
  fun i => partialDeriv i.succ f x

/-- The spatial divergence `∇ · F = ∂_i F_i` of a field of vectors. -/
noncomputable def spatialDiv (F : (Fin (n + 1) → ℝ) → Fin n → E) (x : Fin (n + 1) → ℝ) : E :=
  ∑ i : Fin n, partialDeriv i.succ (fun y => F y i) x

/-- The spatial Laplacian `Δf = ∂_i ∂_i f`. -/
noncomputable def spatialLaplacian (f : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) : E :=
  ∑ i : Fin n, partialDeriv i.succ (partialDeriv i.succ f) x

/-- The spatial curl `∇ × F` of a field of vectors in three dimensions. -/
noncomputable def spatialCurl (F : (Fin 4 → ℝ) → Fin 3 → E) (x : Fin 4 → ℝ) : Fin 3 → E :=
  ![partialDeriv 2 (fun y => F y 2) x - partialDeriv 3 (fun y => F y 1) x,
    partialDeriv 3 (fun y => F y 0) x - partialDeriv 1 (fun y => F y 2) x,
    partialDeriv 1 (fun y => F y 1) x - partialDeriv 2 (fun y => F y 0) x]

theorem contDiff_spatialGradient {f : (Fin (n + 1) → ℝ) → E} (hf : ContDiff ℝ (m + 1) f)
    (i : Fin n) : ContDiff ℝ m fun x => spatialGradient f x i :=
  contDiff_partialDeriv hf

theorem contDiff_spatialDiv {F : (Fin (n + 1) → ℝ) → Fin n → E} (hF : ContDiff ℝ (m + 1) F) :
    ContDiff ℝ m (spatialDiv F) :=
  ContDiff.sum fun i _ => contDiff_partialDeriv (contDiff_pi.1 hF i)

theorem contDiff_spatialCurl {F : (Fin 4 → ℝ) → Fin 3 → E} (hF : ContDiff ℝ (m + 1) F) :
    ContDiff ℝ m (spatialCurl F) := by
  have h : ∀ (μ : Fin 4) (i : Fin 3), ContDiff ℝ m (partialDeriv μ fun y => F y i) :=
    fun _ i => contDiff_partialDeriv (contDiff_pi.1 hF i)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> exact (h _ _).sub (h _ _)

/-- `∇ · (∇f) = Δf`. -/
theorem spatialDiv_spatialGradient (f : (Fin (n + 1) → ℝ) → E) :
    spatialDiv (spatialGradient f) = spatialLaplacian f :=
  rfl

@[simp]
theorem spatialCurl_zero (x : Fin 4 → ℝ) : spatialCurl (0 : (Fin 4 → ℝ) → Fin 3 → E) x = 0 := by
  funext i
  fin_cases i <;> simp [spatialCurl]

theorem spatialDiv_add {F G : (Fin (n + 1) → ℝ) → Fin n → E} {x : Fin (n + 1) → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (F + G) x = spatialDiv F x + spatialDiv G x := by
  unfold spatialDiv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    partialDeriv_add (differentiableAt_pi.1 hF i) (differentiableAt_pi.1 hG i)

theorem spatialDiv_sub {F G : (Fin (n + 1) → ℝ) → Fin n → E} {x : Fin (n + 1) → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (F - G) x = spatialDiv F x - spatialDiv G x := by
  unfold spatialDiv
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    partialDeriv_sub (differentiableAt_pi.1 hF i) (differentiableAt_pi.1 hG i)

theorem spatialDiv_const_smul {F : (Fin (n + 1) → ℝ) → Fin n → E} {x : Fin (n + 1) → ℝ}
    (hF : DifferentiableAt ℝ F x) (c : ℝ) : spatialDiv (c • F) x = c • spatialDiv F x := by
  unfold spatialDiv
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_const_smul c (differentiableAt_pi.1 hF i)

theorem spatialCurl_sub {F G : (Fin 4 → ℝ) → Fin 3 → E} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i : Fin 3) :
    spatialCurl (F - G) x i = spatialCurl F x i - spatialCurl G x i := by
  have h : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ (fun y => (F - G) y j) x
      = partialDeriv μ (fun y => F y j) x - partialDeriv μ (fun y => G y j) x := fun _ j =>
    partialDeriv_sub (differentiableAt_pi.1 hF j) (differentiableAt_pi.1 hG j)
  fin_cases i <;> simp only [spatialCurl, h, Fin.reduceFinMk, Matrix.cons_val] <;> abel

theorem spatialCurl_const_smul {F : (Fin 4 → ℝ) → Fin 3 → E} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F x) (c : ℝ) (i : Fin 3) :
    spatialCurl (c • F) x i = c • spatialCurl F x i := by
  have h : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ (fun y => (c • F) y j) x
      = c • partialDeriv μ (fun y => F y j) x := fun _ j =>
    partialDeriv_const_smul c (differentiableAt_pi.1 hF j)
  fin_cases i <;> simp only [spatialCurl, h, Fin.reduceFinMk, Matrix.cons_val, smul_sub]

/-- A partial derivative of a `C²` field commutes with the divergence. -/
theorem partialDeriv_spatialDiv {F : (Fin (n + 1) → ℝ) → Fin n → E} (hF : ContDiff ℝ 2 F)
    (μ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    partialDeriv μ (spatialDiv F) x
      = spatialDiv (fun y i => partialDeriv μ (fun z => F z i) y) x := by
  have hc : ∀ i, ContDiff ℝ 2 fun y => F y i := contDiff_pi.1 hF
  unfold spatialDiv
  rw [partialDeriv_sum (f := fun i y => partialDeriv i.succ (fun z => F z i) y) fun i _ =>
    (contDiff_partialDeriv (n := 1) (hc i)).differentiable one_ne_zero x]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_comm (hc i) _ _ _

/-- `∇ · (∇ × F) = 0` for a `C²` field. -/
theorem spatialDiv_spatialCurl {F : (Fin 4 → ℝ) → Fin 3 → E} (hF : ContDiff ℝ 2 F)
    (x : Fin 4 → ℝ) : spatialDiv (spatialCurl F) x = 0 := by
  have hc : ∀ i, ContDiff ℝ 2 fun y => F y i := contDiff_pi.1 hF
  have hd : ∀ (μ : Fin 4) (i : Fin 3), DifferentiableAt ℝ (partialDeriv μ fun y => F y i) x :=
    fun _ i => (contDiff_partialDeriv (n := 1) (hc i)).differentiable one_ne_zero x
  simp only [spatialDiv, Fin.sum_univ_three, spatialCurl, Matrix.cons_val, Fin.reduceSucc,
    partialDeriv_sub (hd _ _) (hd _ _)]
  rw [partialDeriv_comm (hc 2) 1 2, partialDeriv_comm (hc 1) 3 1, partialDeriv_comm (hc 0) 2 3]
  abel

end PhysicsMath.Mathematics
