module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The elasticity of rubber

Rubber is a network of long chains. The end-to-end vector `r` of a chain between two cross-links has
a Gaussian distribution with some variance `v` in every direction (`v = N ℓ²/3` for `N` free links
of length `ℓ`), and the entropy of a chain held at `r` is the logarithm of that density. If the
cross-links follow a deformation `Λ` of the body affinely, `r ↦ Λr`, the free energy of `ν` chains
rises by `(νT/2)(tr ΛᵀΛ - 3)`: the elasticity is entropic, grows with the temperature and does not
depend on the chains. Stretching by the factor `lam` at constant volume needs the force
`νT (lam - 1/lam²)`.

## Physical assumptions
- **Inputs**, not derived from the chains: the Gaussian distribution of the end-to-end vectors (the
  limit of long ideal chains), affine motion of the cross-links, and that the energy of a chain does
  not depend on `r`. Entanglements and the excluded volume are neglected.

## Main definitions
- `chainDensity`, `rubberFreeEnergy`, `uniaxialStretch`

## Main results
- `rubberFreeEnergy_eq`: `ΔF = (νT/2)(tr ΛᵀΛ - 3)`
- `rubberFreeEnergy_uniaxialStretch`: `ΔF = (νT/2)(lam² + 2/lam - 3)`
- `hasDerivAt_rubberFreeEnergy_uniaxial`: **the force is `νT (lam - 1/lam²)`**
- `hasDerivAt_rubberForce_one`: Young's modulus `3νT`

## Not covered
The finite extensibility of the chains, the phantom network with fluctuating cross-links,
entanglements (Mooney–Rivlin corrections) and viscoelasticity.

## References
- H. M. James, E. Guth, *Theory of the elastic properties of rubber*, J. Chem. Phys. **11**, 455
  (1943)
- P. J. Flory, J. Rehner, *Statistical mechanics of cross-linked polymer networks I. Rubberlike
  elasticity*, J. Chem. Phys. **11**, 512 (1943)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

namespace PhysicsMath.SoftMatter.Polymers

variable {v : ℝ≥0} {ν T lam : ℝ}

/-- The Gaussian density of the end-to-end vector of a chain, of variance `v` in every
direction. -/
noncomputable def chainDensity (v : ℝ≥0) (r : Fin 3 → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 v (r i)

/-- The distribution of the end-to-end vectors in the undeformed network. -/
noncomputable def chainDistribution (v : ℝ≥0) : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

/-- The change of the free energy of `ν` chains in the deformation `Λ`: `-T` times the change of
the entropy `log p(r)`, averaged over the chains. -/
noncomputable def rubberFreeEnergy (ν T : ℝ) (v : ℝ≥0) (Λ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ν * ∫ r, -T * (log (chainDensity v (Λ *ᵥ r)) - log (chainDensity v r)) ∂chainDistribution v

instance (v : ℝ≥0) : IsProbabilityMeasure (chainDistribution v) := by
  unfold chainDistribution
  infer_instance

private theorem log_chainDensity (hv : v ≠ 0) (r : Fin 3 → ℝ) :
    log (chainDensity v r) = 3 * log (√(2 * π * v))⁻¹ - (∑ i, r i ^ 2) / (2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h : ∀ i : Fin 3, log (gaussianPDFReal 0 v (r i))
      = log (√(2 * π * v))⁻¹ - r i ^ 2 / (2 * v) := by
    intro i
    rw [gaussianPDFReal, log_mul (inv_ne_zero (sqrt_pos.2 (by positivity)).ne') (exp_ne_zero _),
      log_exp, sub_zero, neg_div, ← sub_eq_add_neg]
  rw [chainDensity, log_prod fun i _ => (gaussianPDFReal_pos 0 v (r i) hv).ne']
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div]
  norm_num

private theorem memLp_coord (v : ℝ≥0) (i : Fin 3) :
    MemLp (fun r : Fin 3 → ℝ => r i) 2 (chainDistribution v) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) i)

/-- The components of the end-to-end vector are uncorrelated, with the variance `v`. -/
private theorem integral_coord_mul (v : ℝ≥0) (i j : Fin 3) :
    ∫ r, r i * r j ∂chainDistribution v = if i = j then (v : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have h1 : ∫ r, r i * r i ∂chainDistribution v = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
      rw [← (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      simp only [sq]
      rfl
    have h2 := variance_of_integral_eq_zero (X := fun x : ℝ => x)
      (μ := gaussianReal 0 v) aemeasurable_id' integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal] at h2
    rw [h1, ← h2]
  · have h1 : ∀ r : Fin 3 → ℝ, r i * r j
        = ∏ k, ((if k = i then r k else 1) * (if k = j then r k else 1)) := by
      intro r
      rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
      simp
    simp only [h1, chainDistribution]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun k (x : ℝ) => (if k = i then x else 1) * (if k = j then x else 1))]
    refine prod_eq_zero (mem_univ i) ?_
    simp [h]

private theorem integral_sq_mulVec (v : ℝ≥0) (Λ : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    Integrable (fun r => (Λ *ᵥ r) k ^ 2) (chainDistribution v)
      ∧ ∫ r, (Λ *ᵥ r) k ^ 2 ∂chainDistribution v = v * ∑ i, Λ k i ^ 2 := by
  have h : ∀ r : Fin 3 → ℝ, (Λ *ᵥ r) k ^ 2 = ∑ i, ∑ j, Λ k i * Λ k j * (r i * r j) := by
    intro r
    rw [sq, mulVec, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hint : ∀ i j : Fin 3,
      Integrable (fun r => Λ k i * Λ k j * (r i * r j)) (chainDistribution v) := fun i j =>
    ((memLp_coord v i).integrable_mul (memLp_coord v j)).const_mul _
  simp only [h]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  simp only [integral_const_mul, integral_coord_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true]
  ring

/-- **The free energy of a deformed rubber** is `ΔF = (νT/2)(tr ΛᵀΛ - 3)`, whatever the variance
of the chains. -/
theorem rubberFreeEnergy_eq (ν T : ℝ) (hv : v ≠ 0) (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    rubberFreeEnergy ν T v Λ = ν * T / 2 * ((Λᵀ * Λ).trace - 3) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h : ∀ r : Fin 3 → ℝ, -T * (log (chainDensity v (Λ *ᵥ r)) - log (chainDensity v r))
      = T / (2 * v)
        * ((∑ k, (Λ *ᵥ r) k ^ 2) - ∑ k, ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ r) k ^ 2) := by
    intro r
    rw [log_chainDensity hv, log_chainDensity hv, one_mulVec]
    ring
  have hs : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      Integrable (fun r => ∑ k, (M *ᵥ r) k ^ 2) (chainDistribution v)
        ∧ ∫ r, ∑ k, (M *ᵥ r) k ^ 2 ∂chainDistribution v = v * ∑ k, ∑ i, M k i ^ 2 := by
    intro M
    refine ⟨integrable_finsetSum _ fun k _ => (integral_sq_mulVec v M k).1, ?_⟩
    rw [integral_finsetSum _ fun k _ => (integral_sq_mulVec v M k).1, mul_sum]
    exact sum_congr rfl fun k _ => (integral_sq_mulVec v M k).2
  have htr : (Λᵀ * Λ).trace = ∑ k, ∑ i, Λ k i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have h1 : ∑ k : Fin 3, ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i ^ 2 = 3 := by
    simp [Matrix.one_apply, ite_pow]
  rw [rubberFreeEnergy]
  simp only [h]
  rw [integral_const_mul, integral_sub (hs Λ).1 (hs 1).1, (hs Λ).2, (hs 1).2, h1, htr]
  field_simp

/-! ### Uniaxial stretching -/

/-- Stretching by `lam` along the first axis at constant volume. -/
noncomputable def uniaxialStretch (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![lam, (√lam)⁻¹, (√lam)⁻¹]

/-- The volume does not change. -/
theorem det_uniaxialStretch (h : 0 < lam) : (uniaxialStretch lam).det = 1 := by
  rw [uniaxialStretch, det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_assoc, ← mul_inv, mul_self_sqrt h.le, mul_inv_cancel₀ h.ne']

/-- `ΔF = (νT/2)(lam² + 2/lam - 3)`. -/
theorem rubberFreeEnergy_uniaxialStretch (ν T : ℝ) (hv : v ≠ 0) (h : 0 ≤ lam) :
    rubberFreeEnergy ν T v (uniaxialStretch lam) = ν * T / 2 * (lam ^ 2 + 2 / lam - 3) := by
  rw [rubberFreeEnergy_eq ν T hv, uniaxialStretch, diagonal_transpose, diagonal_mul_diagonal,
    trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← mul_inv, mul_self_sqrt h]
  ring

/-- **The force** that stretches the rubber is `νT (lam - 1/lam²)`: it vanishes without a stretch
and is proportional to the temperature. -/
theorem hasDerivAt_rubberFreeEnergy_uniaxial (ν T : ℝ) (hv : v ≠ 0) (h : 0 < lam) :
    HasDerivAt (fun l => rubberFreeEnergy ν T v (uniaxialStretch l))
      (ν * T * (lam - 1 / lam ^ 2)) lam := by
  have h1 := (((hasDerivAt_pow 2 lam).add ((hasDerivAt_inv h.ne').const_mul 2)).sub_const
    3).const_mul (ν * T / 2)
  have h2 : (fun l => rubberFreeEnergy ν T v (uniaxialStretch l))
      =ᶠ[nhds lam] fun l => ν * T / 2 * (l ^ 2 + 2 * l⁻¹ - 3) := by
    filter_upwards [eventually_gt_nhds h] with l hl
    rw [rubberFreeEnergy_uniaxialStretch ν T hv hl.le, div_eq_mul_inv 2]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  push_cast
  ring

/-- The small-strain **Young's modulus** is `3νT`. -/
theorem hasDerivAt_rubberForce_one (ν T : ℝ) :
    HasDerivAt (fun l : ℝ => ν * T * (l - 1 / l ^ 2)) (3 * ν * T) 1 := by
  have h := ((hasDerivAt_id' (1 : ℝ)).sub
    ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num))).const_mul (ν * T)
  simp only [one_div]
  refine h.congr_deriv ?_
  norm_num
  ring

end PhysicsMath.SoftMatter.Polymers
