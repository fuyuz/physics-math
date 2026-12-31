module

public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# The curl of the curl

`∇ × (∇ × F) = ∇ (∇ · F) - Δ F` for the spatial operators of fields on time and three-dimensional
space. Pure analysis; no physical assumption is used.

## Main results
- `spatialCurl_spatialCurl`
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- **The curl of the curl** of a `C²` field: `∇ × (∇ × F) = ∇ (∇ · F) - Δ F`. -/
theorem spatialCurl_spatialCurl {F : (Fin 4 → ℝ) → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    spatialCurl (spatialCurl F) x i
      = partialDeriv i.succ (spatialDiv F) x - spatialLaplacian (fun y => F y i) x := by
  have hc : ∀ k, ContDiff ℝ 2 fun y => F y k := contDiff_pi.1 hF
  have hd : ∀ (κ : Fin 4) (k : Fin 3),
      DifferentiableAt ℝ (partialDeriv κ fun y => F y k) x := fun κ k =>
    (contDiff_partialDeriv (n := 1) (hc k)).differentiable one_ne_zero x
  have comm : ∀ (κ μ : Fin 4) (k : Fin 3), partialDeriv κ (partialDeriv μ fun y => F y k) x
      = partialDeriv μ (partialDeriv κ fun y => F y k) x := fun κ μ k =>
    partialDeriv_comm (hc k) κ μ x
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  have hdiv : partialDeriv i.succ (spatialDiv F) x
      = ∑ k : Fin 3, partialDeriv i.succ (partialDeriv k.succ fun y => F y k) x := by
    have e : spatialDiv F = fun y => ∑ k : Fin 3, partialDeriv k.succ (fun z => F z k) y := rfl
    rw [e, partialDeriv_sum fun k _ => hd k.succ k]
  have h0 : (fun y => spatialCurl F y 0)
      = fun y => partialDeriv 2 (fun z => F z 2) y - partialDeriv 3 (fun z => F z 1) y := rfl
  have h1 : (fun y => spatialCurl F y 1)
      = fun y => partialDeriv 3 (fun z => F z 0) y - partialDeriv 1 (fun z => F z 2) y := rfl
  have h2 : (fun y => spatialCurl F y 2)
      = fun y => partialDeriv 1 (fun z => F z 1) y - partialDeriv 2 (fun z => F z 0) y := rfl
  have key : ∀ (κ μ ν : Fin 4) (k l : Fin 3),
      partialDeriv κ (fun y => partialDeriv μ (fun z => F z k) y
        - partialDeriv ν (fun z => F z l) y) x
      = partialDeriv κ (partialDeriv μ fun z => F z k) x
        - partialDeriv κ (partialDeriv ν fun z => F z l) x := fun κ μ ν k l =>
    partialDeriv_sub (hd μ k) (hd ν l)
  have c0 : spatialCurl (spatialCurl F) x 0 = partialDeriv 2 (fun y => spatialCurl F y 2) x
      - partialDeriv 3 (fun y => spatialCurl F y 1) x := rfl
  have c1 : spatialCurl (spatialCurl F) x 1 = partialDeriv 3 (fun y => spatialCurl F y 0) x
      - partialDeriv 1 (fun y => spatialCurl F y 2) x := rfl
  have c2 : spatialCurl (spatialCurl F) x 2 = partialDeriv 1 (fun y => spatialCurl F y 1) x
      - partialDeriv 2 (fun y => spatialCurl F y 0) x := rfl
  rw [hdiv, spatialLaplacian]
  simp only [Fin.sum_univ_three, e1, e2, e3]
  fin_cases i
  · simp only [Fin.zero_eta, c0, h1, h2, key, e1]
    rw [comm 2 1, comm 3 1]
    ring
  · simp only [Fin.mk_one, c1, h0, h2, key, e2]
    rw [comm 3 2, comm 1 2]
    ring
  · simp only [Fin.reduceFinMk, c2, h0, h1, key, e3]
    rw [comm 1 3, comm 2 3]
    ring

end PhysicsMath.Mathematics
