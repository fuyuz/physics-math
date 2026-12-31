module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.ParticlePhysics.SoftTheorems.PhotonAndGraviton

/-!
# No soft interaction of spin three

A massless particle of spin three would couple to the soft factor
`∑ η_n g_n ε(p_n,p_n,p_n)/(p_n·q)`. Its change under `ε → ε + sym(q ⊗ ζ ⊗ ζ)` for a null `ζ` is
`3 ∑ η_n g_n (p_n·ζ)²`, so that gauge invariance demands
`∑ η_n g_n (p_n·ζ)² = 0` for all complex `ζ` with `ζ·ζ = 0`. For the elastic scattering of two
particles through an angle other than `0` and `π` this forces `g₁ = g₂ = 0`.

## Physical assumptions
**The form of the soft factor** for spin three and **gauge invariance** (Weinberg), inputs that
describe the amplitude; elastic scattering, with the coupling of each particle the same before and
after. Units `ħ = c = 1`.

## Main definitions
- `complexDot p ζ`
- `softSpinThreeFactor η g p q ε`
- `spinThreeShift q ζ`

## Main results
- `softSpinThreeFactor_add`: the change of the factor
- `softSpinThreeFactor_gauge_iff`
- `spinThree_couplings_eq_zero`: **no coupling of spin three**

## Not covered
Spins above three, inelastic reactions, and massless particles of spin three that interact
without a soft factor of this form.

## References
- S. Weinberg, *Photons and Gravitons in S-Matrix Theory: Derivation of Charge Conservation and
  Equality of Gravitational and Inertial Mass*, Phys. Rev. **135**, B1049 (1964),
  doi 10.1103/PhysRev.135.B1049
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.ParticlePhysics.SoftTheorems

open PhysicsMath.SpaceTime.Minkowski

/-- `p·ζ` for a real momentum and a complex vector. -/
noncomputable def complexDot (p : FourVector) (ζ : Fin 4 → ℂ) : ℂ :=
  ∑ μ, (metricSign μ : ℂ) * p μ * ζ μ

/-- **The soft factor of spin three**, `∑ η_n g_n ε(p_n,p_n,p_n)/(p_n·q)`, for the cubic form
`ε(p) = ε(p,p,p)` of the polarization. -/
noncomputable def softSpinThreeFactor {ι : Type*} [Fintype ι] (η g : ι → ℝ) (p : ι → FourVector)
    (q : FourVector) (ε : FourVector → ℂ) : ℂ :=
  ∑ n, (η n * g n : ℂ) * (ε (p n) / (minkowski (p n) q : ℂ))

/-- The change of the polarization by the symmetrized `q ⊗ ζ ⊗ ζ`: at `(p, p, p)` it is
`3 (p·q) (p·ζ)²`. -/
noncomputable def spinThreeShift (q : FourVector) (ζ : Fin 4 → ℂ) (p : FourVector) : ℂ :=
  3 * (minkowski p q : ℂ) * complexDot p ζ ^ 2

variable {ι : Type*} [Fintype ι] {η g : ι → ℝ} {p : ι → FourVector} {q : FourVector}

/-- The shift changes the factor by `3 ∑ η g (p·ζ)²`. -/
theorem softSpinThreeFactor_add (hq : ∀ n, minkowski (p n) q ≠ 0) (ε : FourVector → ℂ)
    (ζ : Fin 4 → ℂ) :
    softSpinThreeFactor η g p q (ε + spinThreeShift q ζ)
      = softSpinThreeFactor η g p q ε + 3 * ∑ n, (η n * g n : ℂ) * complexDot (p n) ζ ^ 2 := by
  rw [softSpinThreeFactor, softSpinThreeFactor, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : (minkowski (p n) q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hq n)
  rw [Pi.add_apply, spinThreeShift]
  field_simp

/-- The factor is unchanged by the shift exactly if `∑ η_n g_n (p_n·ζ)² = 0`. -/
theorem softSpinThreeFactor_gauge_iff (hq : ∀ n, minkowski (p n) q ≠ 0) (ε : FourVector → ℂ)
    (ζ : Fin 4 → ℂ) :
    softSpinThreeFactor η g p q (ε + spinThreeShift q ζ) = softSpinThreeFactor η g p q ε
      ↔ ∑ n, (η n * g n : ℂ) * complexDot (p n) ζ ^ 2 = 0 := by
  rw [softSpinThreeFactor_add hq, add_eq_left, mul_eq_zero,
    or_iff_right (three_ne_zero : (3 : ℂ) ≠ 0)]

/-- **No soft coupling of spin three**: if `∑ η_n g_n (p_n·ζ)² = 0` for all null `ζ` in the elastic
scattering of two particles through an angle `θ` with `sin θ ≠ 0`, both couplings vanish. -/
theorem spinThree_couplings_eq_zero {E₁ E₂ k θ g₁ g₂ : ℝ} (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hE : E₁ + E₂ ≠ 0)
    (h : ∀ ζ : Fin 4 → ℂ, ∑ μ, (metricSign μ : ℂ) * ζ μ ^ 2 = 0 →
      g₁ * (complexDot (centreOfMassMomentum E₁ k ![Real.sin θ, 0, Real.cos θ]) ζ ^ 2
          - complexDot (centreOfMassMomentum E₁ k ![0, 0, 1]) ζ ^ 2)
        + g₂ * (complexDot (centreOfMassMomentum E₂ (-k) ![Real.sin θ, 0, Real.cos θ]) ζ ^ 2
          - complexDot (centreOfMassMomentum E₂ (-k) ![0, 0, 1]) ζ ^ 2) = 0) :
    g₁ = 0 ∧ g₂ = 0 := by
  -- the two null vectors `(1, ±1, 0, 0)`
  have key : ∀ t : ℝ, t ^ 2 = 1 →
      g₁ * ((E₁ - k * Real.sin θ * t) ^ 2 - E₁ ^ 2)
        + g₂ * ((E₂ + k * Real.sin θ * t) ^ 2 - E₂ ^ 2) = 0 := by
    intro t ht
    have h' := h ![1, t, 0, 0] (by
      have : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht
      simp [Fin.sum_univ_four, metricSign, this])
    simp only [complexDot, centreOfMassMomentum, Fin.sum_univ_four, metricSign, Matrix.cons_val,
      mul_zero, ofReal_zero, add_zero, ofReal_one, ofReal_neg, one_mul, mul_one, ofReal_mul,
      zero_mul, neg_mul] at h'
    apply ofReal_injective
    push_cast at h' ⊢
    linear_combination h'
  have h1 := key 1 (one_pow 2)
  have h2 := key (-1) neg_one_sq
  have hs : k * Real.sin θ ≠ 0 := mul_ne_zero hk hθ
  have hsum : (g₁ + g₂) * (2 * (k * Real.sin θ) ^ 2) = 0 := by linear_combination h1 + h2
  have hg : g₂ = -g₁ := by
    have := (mul_eq_zero.1 hsum).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs))
    linarith
  have hdiff : g₁ * ((E₁ + E₂) * (4 * (k * Real.sin θ))) = 0 := by
    rw [hg] at h1 h2
    linear_combination h2 - h1
  have h0 := (mul_eq_zero.1 hdiff).resolve_right
    (mul_ne_zero hE (mul_ne_zero four_ne_zero hs))
  exact ⟨h0, by rw [hg, h0, neg_zero]⟩

end PhysicsMath.ParticlePhysics.SoftTheorems
