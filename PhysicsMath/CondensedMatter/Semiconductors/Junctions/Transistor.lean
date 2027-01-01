module

public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Diffusion

/-!
# The junction transistor

Minority carriers are injected from the emitter into a thin base of width `d`, where they diffuse
and recombine, and the collector removes all that arrive: `p(0) = P`, `p(d) = 0` (the equilibrium
density of the base is neglected against `P`). Of the current that enters the base the part

`α = 1/cosh(d/L)`

arrives at the collector, the rest recombines and has to be supplied by the base contact. The gain
`α/(1 - α) = 1/(cosh(d/L) - 1)` of the collector current over the base current exceeds any bound
for a thin base.

## Physical assumptions
- Those of `Diffusion.lean`; the boundary values of the emitter and the collector (inputs), and no
  current of the other carriers from the base into the emitter.

## Main results
- `transistor_transfer`: `j(d) = j(0)/cosh(d/L)`
- `transistor_gain`, `tendsto_transistor_gain`

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set Filter
open scoped Topology

variable {L P d : ℝ} {p p' : ℝ → ℝ}

/-- **Of the current that enters the base the part `1/cosh(d/L)` arrives.** -/
theorem transistor_transfer (hL : 0 < L) (hd : 0 < d)
    (hp : IsDiffusionSolution L 0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = 0) :
    p' d = p' 0 / cosh (d / L) := by
  rw [interval_current_left hL hd hp h0 h1, interval_current_right hL hd hp h0 h1]
  have := (cosh_pos (d / L)).ne'
  field_simp
  ring

/-- The collector current `-D p'(d)` is `D P/(L sinh(d/L))`. -/
theorem transistor_collector (hL : 0 < L) (hd : 0 < d)
    (hp : IsDiffusionSolution L 0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = 0) :
    -p' d = P / (L * sinh (d / L)) := by
  rw [interval_current_right hL hd hp h0 h1]
  ring

/-- **The gain** of the collector current over the base current, the difference of the currents at
the two ends of the base, is `1/(cosh(d/L) - 1)`. -/
theorem transistor_gain (hL : 0 < L) (hd : 0 < d) (hP : P ≠ 0)
    (hp : IsDiffusionSolution L 0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = 0) :
    -p' d / (-p' 0 - -p' d) = 1 / (cosh (d / L) - 1) := by
  have x : d / L ≠ 0 := (div_pos hd hL).ne'
  have c : 1 < cosh (d / L) := one_lt_cosh.2 x
  have s : sinh (d / L) ≠ 0 := sinh_ne_zero.2 x
  have c1 : cosh (d / L) - 1 ≠ 0 := (sub_pos.2 c).ne'
  have c0 : cosh (d / L) ≠ 0 := (cosh_pos _).ne'
  have t := transistor_transfer hL hd hp h0 h1
  have col := transistor_collector hL hd hp h0 h1
  have e : -p' 0 = -p' d * cosh (d / L) := by
    rw [t]
    field_simp
  have ne : -p' d ≠ 0 := by
    rw [col]
    exact div_ne_zero hP (mul_ne_zero hL.ne' s)
  rw [e, ← mul_sub_one, div_mul_cancel_left₀ ne, one_div]

/-- **For thin bases the gain exceeds any bound.** -/
theorem tendsto_transistor_gain (hL : 0 < L) :
    Tendsto (fun d => 1 / (cosh (d / L) - 1)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun d => cosh (d / L) - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun d (hd : 0 < d) =>
      sub_pos.2 (one_lt_cosh.2 (div_pos hd hL).ne')⟩
    have c : Continuous fun d => cosh (d / L) - 1 := by fun_prop
    have := c.tendsto 0
    rw [zero_div, cosh_zero, sub_self] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  exact h.inv_tendsto_nhdsGT_zero.congr fun d => by rw [Pi.inv_apply, one_div]

end PhysicsMath.CondensedMatter.Semiconductors
