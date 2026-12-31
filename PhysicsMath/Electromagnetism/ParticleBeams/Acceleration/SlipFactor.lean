module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The time of one turn: momentum compaction and transition

A particle of momentum `p` needs the time `T = C(p)/v(p)` for one turn, `v = p/√(p² + m²)`. If
the length of its orbit grows as `d ln C/d ln p = α_c`, then `d ln T/d ln p = α_c - 1/γ²`: at
`γ = α_c^{-1/2}` (**transition**) particles of all momenta need the same time to first order.

## Physical assumptions
- Input: the length of the closed orbit as a function of the momentum, differentiable.
  `Focusing/Dispersion.lean` computes its derivative `α_c` from the focusing.

Units with `c = 1`.

## Main definitions
- `revolutionTime m C p`

## Main results
- `hasDerivAt_log_revolutionTime`, `slip_eq_zero_iff`

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Real

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- The time of one turn, length over speed, of a particle of momentum `p` and mass `m`. -/
noncomputable def revolutionTime (m : ℝ) (C : ℝ → ℝ) (p : ℝ) : ℝ := C p / (p / √(p ^ 2 + m ^ 2))

/-- **The slip factor**: `d ln T/d ln p = α_c - 1/γ²` with `γ² = (p² + m²)/m²`. -/
theorem hasDerivAt_log_revolutionTime {m p α : ℝ} {C : ℝ → ℝ} (hp : 0 < p) (hC : C p ≠ 0)
    (h : HasDerivAt C (α * C p / p) p) :
    HasDerivAt (fun l => log (revolutionTime m C (exp l)))
      (α - (√(p ^ 2 + m ^ 2) / m)⁻¹ ^ 2) (log p) := by
  have hpos : 0 < p ^ 2 + m ^ 2 := by positivity
  have he : HasDerivAt exp p (log p) := by
    have h := hasDerivAt_exp (log p)
    rwa [exp_log hp] at h
  have hCe : HasDerivAt (fun l => C (exp l)) (α * C p) (log p) := by
    have h' : HasDerivAt C (α * C p / p) (exp (log p)) := by rwa [exp_log hp]
    refine (h'.comp (log p) he).congr_deriv ?_
    rw [div_mul_cancel₀ _ hp.ne']
  have hsum : HasDerivAt (fun l => exp l ^ 2 + m ^ 2) (2 * p ^ 2) (log p) := by
    refine ((he.pow 2).add_const (m ^ 2)).congr_deriv ?_
    rw [exp_log hp]
    push_cast
    ring
  have hlog := (hCe.log (by rwa [exp_log hp])).sub (hasDerivAt_id' (log p))
  have hfull := hlog.add ((hsum.log (by rw [exp_log hp]; exact hpos.ne')).div_const 2)
  have hev : (fun l => log (revolutionTime m C (exp l))) =ᶠ[nhds (log p)]
      fun l => log (C (exp l)) - l + log (exp l ^ 2 + m ^ 2) / 2 := by
    have hne : ∀ᶠ l in nhds (log p), C (exp l) ≠ 0 :=
      hCe.continuousAt.eventually_ne (by rwa [exp_log hp])
    filter_upwards [hne] with l hl
    have h2 : 0 < exp l ^ 2 + m ^ 2 := by positivity
    have hs : 0 < √(exp l ^ 2 + m ^ 2) := sqrt_pos.2 h2
    rw [revolutionTime, div_div_eq_mul_div, log_div (mul_ne_zero hl hs.ne') (exp_pos l).ne',
      log_mul hl hs.ne', log_sqrt h2.le, log_exp]
    ring
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [exp_log hp, inv_pow, div_pow, inv_div, sq_sqrt hpos.le, mul_div_assoc, div_self hC, mul_one]
  field_simp
  ring

/-- **Transition**: the slip vanishes exactly at `γ = α_c^{-1/2}`. -/
theorem slip_eq_zero_iff {α γ : ℝ} (hγ : 0 < γ) : α - γ⁻¹ ^ 2 = 0 ↔ 0 < α ∧ γ = (√α)⁻¹ := by
  rw [sub_eq_zero]
  constructor
  · intro h
    refine ⟨h ▸ by positivity, ?_⟩
    rw [h, sqrt_sq (inv_nonneg.2 hγ.le), inv_inv]
  · rintro ⟨hα, rfl⟩
    rw [inv_inv, sq_sqrt hα.le]

end PhysicsMath.Electromagnetism.ParticleBeams
