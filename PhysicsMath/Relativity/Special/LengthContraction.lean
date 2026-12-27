module

public import PhysicsMath.Relativity.Special.Boost

/-!
# Length contraction

## Main results
- `length_contraction`: `L = L₀/γ` for a rod moving along its length

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- **Length contraction**. A rod lies along the first axis at rest in the frame `S'` moving with
velocity `v`. The events `x` and `y` mark the positions of its two ends at the same time in `S`, so
`y 1 - x 1` is its length measured in `S`, while the distance of the ends in `S'` is its rest length
(the ends are at rest there, so it does not matter that these events are not simultaneous in `S'`).
The measured length is the rest length divided by `γ`: a moving rod is shortened. -/
theorem length_contraction {c v : ℝ} (hc : 0 < c) (hv : |v| < c) {x y : FourVector}
    (simultaneous : x 0 = y 0) :
    y 1 - x 1 = (boostFrame c v y 1 - boostFrame c v x 1) / lorentzFactor (v / c) := by
  have hγ := (lorentzFactor_pos (abs_div_lt_one hc hv)).ne'
  rw [eq_div_iff hγ]
  simp only [boostFrame_apply hc hv, Matrix.cons_val, simultaneous]
  ring

end PhysicsMath.Relativity.Special
