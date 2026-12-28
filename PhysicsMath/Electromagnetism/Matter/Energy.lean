module

public import PhysicsMath.Electromagnetism.Matter.Macroscopic

/-!
# Energy in a linear medium: Poynting's theorem

In a homogeneous medium with `D = εE` and `B = μH` the energy density
`u = (E·D + H·B)/2` and the energy current `S = E × H` satisfy

`∂_t u + ∇ · S = -j · E`,

with `j` the free current density.

## Physical assumptions
- The macroscopic Maxwell equations `∇×H - ∂_t D = j`, `∇×E + ∂_t B = 0`, which follow from the
  equations in vacuum (`Macroscopic.lean`).
- The **linear response** of the medium, `D = εE`, `B = μH`, with constants `ε, μ`. This is a
  property of the material, an input. Dispersion and absorption are excluded.

## Main results
- `poynting`: `∂_t u + ∇ · (E × H) = -j · E`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.7
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell

namespace PhysicsMath.Electromagnetism.Matter

/-- The energy density `(E·D + H·B)/2` in a medium with `D = εE` and `B = μH`. -/
noncomputable def linearEnergyDensity (ε μ : ℝ) (E H : Field) (x : FourVector) : ℝ :=
  (E x ⬝ᵥ (ε • E x) + H x ⬝ᵥ (μ • H x)) / 2

/-- The **Poynting vector** `S = E × H`. -/
def poyntingVector (E H : Field) : Field :=
  fun x => E x ⨯₃ H x

/-- `∇ · (E × H) = H · (∇ × E) - E · (∇ × H)`. -/
theorem spatialDiv_cross {E H : Field} {x : FourVector} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x) :
    spatialDiv (poyntingVector E H) x = H x ⬝ᵥ spatialCurl E x - E x ⬝ᵥ spatialCurl H x := by
  have hE' := differentiableAt_pi.1 hE
  have hH' := differentiableAt_pi.1 hH
  have key : ∀ (μ : Fin 4) (a b c d : Fin 3),
      partialDeriv μ (fun y => E y a * H y b - E y c * H y d) x
        = partialDeriv μ (fun y => E y a) x * H x b + E x a * partialDeriv μ (fun y => H y b) x
          - (partialDeriv μ (fun y => E y c) x * H x d
            + E x c * partialDeriv μ (fun y => H y d) x) := by
    intro μ a b c d
    have h1 : DifferentiableAt ℝ (fun y => E y a * H y b) x := (hE' a).mul (hH' b)
    have h2 : DifferentiableAt ℝ (fun y => E y c * H y d) x := (hE' c).mul (hH' d)
    rw [partialDeriv_sub h1 h2, partialDeriv_mul (hE' a) (hH' b), partialDeriv_mul (hE' c) (hH' d)]
  simp only [spatialDiv, poyntingVector, Fin.sum_univ_three, cross_apply, Matrix.cons_val, key,
    dotProduct, spatialCurl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

/-- **Poynting's theorem** in a linear medium: `∂_t u + ∇ · (E × H) = -j · E`. -/
theorem poynting {ε μ : ℝ} {E H j : Field} {x : FourVector} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x)
    (ampere : ∀ i, spatialCurl H x i - ε * partialDeriv 0 (fun y => E y i) x = j x i)
    (faraday : ∀ i, spatialCurl E x i + μ * partialDeriv 0 (fun y => H y i) x = 0) :
    partialDeriv 0 (linearEnergyDensity ε μ E H) x + spatialDiv (poyntingVector E H) x
      = -(j x ⬝ᵥ E x) := by
  have hE' := differentiableAt_pi.1 hE
  have hH' := differentiableAt_pi.1 hH
  have hu : linearEnergyDensity ε μ E H = fun y => (1 / 2) * ∑ i : Fin 3,
      (ε * (E y i * E y i) + μ * (H y i * H y i)) := by
    funext y
    simp only [linearEnergyDensity, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hterm : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y => ε * (E y i * E y i) + μ * (H y i * H y i)) x := fun i =>
    (((hE' i).mul (hE' i)).const_mul ε).add (((hH' i).mul (hH' i)).const_mul μ)
  have h0 : partialDeriv 0 (linearEnergyDensity ε μ E H) x = ∑ i : Fin 3,
      (ε * E x i * partialDeriv 0 (fun y => E y i) x
        + μ * H x i * partialDeriv 0 (fun y => H y i) x) := by
    rw [hu, partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun i _ => hterm i),
      partialDeriv_sum fun i _ => hterm i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : DifferentiableAt ℝ (fun y => E y i * E y i) x := (hE' i).mul (hE' i)
    have h2 : DifferentiableAt ℝ (fun y => H y i * H y i) x := (hH' i).mul (hH' i)
    rw [partialDeriv_add (h1.const_mul ε) (h2.const_mul μ), partialDeriv_const_mul _ h1,
      partialDeriv_const_mul _ h2, partialDeriv_mul (hE' i) (hE' i),
      partialDeriv_mul (hH' i) (hH' i)]
    ring
  have ha : ∀ i, spatialCurl H x i = j x i + ε * partialDeriv 0 (fun y => E y i) x := fun i => by
    linear_combination ampere i
  have hf : ∀ i, spatialCurl E x i = -(μ * partialDeriv 0 (fun y => H y i) x) := fun i => by
    linear_combination faraday i
  rw [h0, spatialDiv_cross hE hH]
  simp only [dotProduct, ha, hf, Fin.sum_univ_three]
  ring

end PhysicsMath.Electromagnetism.Matter
