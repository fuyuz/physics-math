module

public import PhysicsMath.Relativity.BlackHoles.Rotating.Horizons

/-!
# The ergosphere of a rotating black hole

In the coordinates of `Metric.lean`, `g_vv = 1 - 2 M r/Σ` is the norm of the Killing vector `∂_v`
of the stationarity (`∂_t` in the coordinates of Boyer and Lindquist). It is negative exactly for
`M - √(M² - a² u²) < r < M + √(M² - a² u²)`. There no particle or signal can have `r, u, φ`
constant. The outer boundary of this region lies outside the outer horizon and touches it only at
the poles.

## Physical assumptions
- Signals move on causal curves: matter and light do not move faster than light.

## Inputs
The metric and the time orientation of `Horizons.lean`.

## Main definitions
- `kerrRErgo`

## Main results
- `kerrMatrix_tt_neg_iff`: where `g_tt < 0`
- `IsFutureCausalKerr.not_at_rest`: **nothing is at rest in the ergosphere**
- `kerrRPlus_lt_kerrRErgo`, `kerrRErgo_eq_kerrRPlus_iff`

## Not covered
The topology of the surfaces.

## References
- R. H. Boyer, R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*, J. Math. Phys. 8,
  265 (1967), doi 10.1063/1.1705193
- R. Penrose, R. M. Floyd, *Extraction of Rotational Energy from a Black Hole*, Nature Phys. Sci.
  229, 177 (1971), doi 10.1038/physci229177a0
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Relativity.BlackHoles

/-- The outer boundary `r = M + √(M² - a² u²)` of the ergosphere, at `u = cos θ`. -/
noncomputable def kerrRErgo (M a u : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 * u ^ 2)

variable {M a r u : ℝ}

/-- **`g_tt < 0` exactly in `M - √(M² - a² u²) < r < M + √(M² - a² u²)`.** -/
theorem kerrMatrix_tt_neg_iff (hS : 0 < kerrSigma a r u) :
    kerrMatrix M a r u 0 0 < 0 ↔ M - √(M ^ 2 - a ^ 2 * u ^ 2) < r ∧ r < kerrRErgo M a u := by
  have h : kerrMatrix M a r u 0 0 < 0 ↔ (r - M) ^ 2 < M ^ 2 - a ^ 2 * u ^ 2 := by
    have e : kerrMatrix M a r u 0 0 = (kerrSigma a r u - 2 * M * r) / kerrSigma a r u := by
      simp [kerrMatrix, sub_div, hS.ne']
    rw [e, div_neg_iff]
    unfold kerrSigma at hS ⊢
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 hS.le)
      · linear_combination h
    · exact fun h => Or.inr ⟨by linear_combination h, hS⟩
  rw [h, ← sq_abs, ← Real.lt_sqrt (abs_nonneg _), abs_sub_lt_iff, kerrRErgo]
  constructor <;> exact fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩

/-- **Nothing is at rest in the ergosphere**: where `g_tt < 0` no causal vector towards the future
has `w^r = w^u = w^φ = 0`. -/
theorem IsFutureCausalKerr.not_at_rest {y w : Fin 4 → ℝ} (h : IsFutureCausalKerr M a y w)
    (he : kerrMatrix M a (y 1) (y 2) 0 0 < 0) (h1 : w 1 = 0) (h2 : w 2 = 0) : w 3 ≠ 0 := by
  intro h3
  have hn : w ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ w)
      = kerrMatrix M a (y 1) (y 2) 0 0 * w 0 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, h1, h2, h3]
    ring
  have h0 : w 0 = 0 := by
    by_contra h0
    exact absurd (hn ▸ h.1) (not_le.2 (mul_neg_of_neg_of_pos he (pow_two_pos_of_ne_zero h0)))
  have := h.2.2 (by rw [h0, h3]; ring)
  exact this.ne h1

/-- Away from the poles the boundary of the ergosphere lies outside the outer horizon. -/
theorem kerrRPlus_lt_kerrRErgo (ha : a ≠ 0) (h : a ^ 2 ≤ M ^ 2) (hu : u ^ 2 < 1) :
    kerrRPlus M a < kerrRErgo M a u := by
  unfold kerrRPlus kerrRErgo
  refine add_lt_add_right (Real.sqrt_lt_sqrt (sub_nonneg.2 h) ?_) M
  have : a ^ 2 * u ^ 2 < a ^ 2 := mul_lt_of_lt_one_right (pow_two_pos_of_ne_zero ha) hu
  linarith

/-- The boundary of the ergosphere touches the outer horizon exactly at the poles `u² = 1`. -/
theorem kerrRErgo_eq_kerrRPlus_iff (ha : a ≠ 0) (h : a ^ 2 ≤ M ^ 2) (hu : u ^ 2 ≤ 1) :
    kerrRErgo M a u = kerrRPlus M a ↔ u ^ 2 = 1 := by
  refine ⟨fun he => ?_, fun he => by simp [kerrRErgo, kerrRPlus, he]⟩
  rcases hu.lt_or_eq with hu | hu
  · exact absurd he (kerrRPlus_lt_kerrRErgo ha h hu).ne'
  · exact hu

end PhysicsMath.Relativity.BlackHoles
