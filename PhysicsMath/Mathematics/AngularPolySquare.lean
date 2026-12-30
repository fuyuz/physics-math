module

public import PhysicsMath.Mathematics.SolidHarmonics
public import PhysicsMath.Mathematics.SpinorHarmonics

/-!
# The square of the angular momentum on polynomials

With `L_i = -i (x_j ∂_k - x_k ∂_j)` one has `L² = -r² Δ + (x·∇)² + x·∇` on polynomials, so a
solid harmonic of degree `l` is an eigenfunction of `L²` with the eigenvalue `l(l+1)`. Pure
mathematics; no physical assumption is used.

## Main results
- `sum_angularPoly_angularPoly`, `IsSolidHarmonic.sum_angularPoly_angularPoly`
-/

@[expose] public section

open MvPolynomial

namespace PhysicsMath.Mathematics

/-- `L² = -r² Δ + (x·∇)² + x·∇` on polynomials. -/
theorem sum_angularPoly_angularPoly (p : MvPolynomial (Fin 3) ℂ) :
    ∑ i, angularPoly i (angularPoly i p)
      = -((∑ j, X j ^ 2) * ∑ j, pderiv j (pderiv j p))
        + (∑ i, X i * pderiv i (∑ j, X j * pderiv j p)) + ∑ j, X j * pderiv j p := by
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  have h2 : (1 : Fin 3) + 2 = 0 := rfl
  have h3 : (2 : Fin 3) + 1 = 0 := rfl
  have h4 : (2 : Fin 3) + 2 = 1 := rfl
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 3) ℂ) = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have e : ∀ i : Fin 3, angularPoly i (angularPoly i p)
      = -((X (i + 1) * pderiv (i + 2) (X (i + 1) * pderiv (i + 2) p
            - X (i + 2) * pderiv (i + 1) p)
          - X (i + 2) * pderiv (i + 1) (X (i + 1) * pderiv (i + 2) p
            - X (i + 2) * pderiv (i + 1) p))) := fun i => by
    rw [angularPoly, angularPoly, neg_mul, neg_mul, map_neg, map_neg, pderiv_C_mul,
      pderiv_C_mul]
    linear_combination (X (i + 1) * pderiv (i + 2) (X (i + 1) * pderiv (i + 2) p
        - X (i + 2) * pderiv (i + 1) p)
      - X (i + 2) * pderiv (i + 1) (X (i + 1) * pderiv (i + 2) p
        - X (i + 2) * pderiv (i + 1) p)) * hI
  simp only [e, Fin.sum_univ_three, zero_add, h1, h2, h3, h4, map_add, map_sub,
    pderiv_mul, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
    pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  simp only [pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1]
  ring

/-- **A solid harmonic of degree `l` is an eigenfunction of `L²` with the eigenvalue `l(l+1)`.** -/
theorem IsSolidHarmonic.sum_angularPoly_angularPoly {l : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : IsSolidHarmonic l p) :
    ∑ i, angularPoly i (angularPoly i p) = ((l : ℂ) * (l + 1)) • p := by
  have hE : ∑ j, X j * pderiv j p = (l : MvPolynomial (Fin 3) ℂ) * p := by
    rw [hp.isHomogeneous.sum_X_mul_pderiv, nsmul_eq_mul]
  have hE2 : ∑ i, X i * pderiv i ((l : MvPolynomial (Fin 3) ℂ) * p)
      = (l : MvPolynomial (Fin 3) ℂ) * ((l : MvPolynomial (Fin 3) ℂ) * p) := by
    rw [← hE, Finset.mul_sum, hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul, Derivation.map_natCast, zero_mul, zero_add]
    ring
  rw [PhysicsMath.Mathematics.sum_angularPoly_angularPoly, hp.laplacian_eq_zero, hE, hE2,
    mul_zero, neg_zero, zero_add, smul_eq_C_mul, map_mul, map_add, map_natCast, map_one]
  ring

end PhysicsMath.Mathematics
