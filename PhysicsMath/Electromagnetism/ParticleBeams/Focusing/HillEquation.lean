module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.OnePeriod
public import PhysicsMath.Mathematics.LinearODE
public import PhysicsMath.Mathematics.LinearODEUnique

/-!
# The equation of the oscillations about the orbit: `x'' + K(s) x = 0`

The displacement `x` of a particle from the design orbit of a focusing system obeys, to first
order, `x'' + K(s) x = 0`, where `s` is the length along the orbit. The state `(x, x')` after a
length `s` is a linear function of the state at `0`, given by the matrix of the two solutions that
start with `(1, 0)` and `(0, 1)`. Its determinant is one. If `K` has the period `L`, the state
after `n` periods is `Mⁿ` applied to the first state, `M` the matrix at `s = L`, so that
`OnePeriod.lean` applies.

The same equation occurs, with other names for the solutions, in
`CondensedMatter/Electrons/Hill.lean` (complex, with an energy), and for a coefficient that may jump
in `Mathematics/SecondOrderLinear.lean`.

## Physical assumptions
- Input that describes the system: the linear equation with a given **continuous** focusing
  function `K`. Magnets with sharp edges are described by products of matrices
  (`ThinLenses.lean`).

## Main definitions
- `IsHillMotion K x v`, `IsHillBasis K c c' d d'`, `transferMatrix`

## Main results
- `exists_isHillBasis`, `IsHillBasis.state_eq`, `IsHillBasis.det_transferMatrix`
- `IsHillBasis.state_nat_mul`: `(x, x')(nL) = Mⁿ (x, x')(0)`

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Function

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- A solution `x` with the derivative `v` of `x'' + K(s) x = 0`. -/
structure IsHillMotion (K x v : ℝ → ℝ) : Prop where
  /-- `v` is the slope. -/
  hasDerivAt_position : ∀ s, HasDerivAt x (v s) s
  /-- The equation of motion. -/
  hasDerivAt_slope : ∀ s, HasDerivAt v (-(K s * x s)) s

/-- The two solutions that start with `(1, 0)` and with `(0, 1)`. -/
structure IsHillBasis (K c c' d d' : ℝ → ℝ) : Prop where
  /-- The cosine-like solution. -/
  cosine : IsHillMotion K c c'
  /-- The sine-like solution. -/
  sine : IsHillMotion K d d'
  cos_zero : c 0 = 1
  cos_slope_zero : c' 0 = 0
  sin_zero : d 0 = 0
  sin_slope_zero : d' 0 = 1

/-- The matrix that carries the state `(x, x')` from `0` to `s`. -/
def transferMatrix (c c' d d' : ℝ → ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c s, d s; c' s, d' s]

variable {K x v y w c c' d d' : ℝ → ℝ} {L : ℝ}

namespace IsHillMotion

/-- Sums of multiples of motions are motions. -/
theorem linear_combination (h : IsHillMotion K x v) (h' : IsHillMotion K y w) (a b : ℝ) :
    IsHillMotion K (fun s => a * x s + b * y s) (fun s => a * v s + b * w s) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · exact ((h.hasDerivAt_position s).const_mul a).add ((h'.hasDerivAt_position s).const_mul b)
  · exact (((h.hasDerivAt_slope s).const_mul a).add
      ((h'.hasDerivAt_slope s).const_mul b)).congr_deriv (by ring)

/-- A shift by a period of `K` maps motions to motions. -/
theorem comp_add_period (h : IsHillMotion K x v) (hK : Periodic K L) :
    IsHillMotion K (fun s => x (s + L)) (fun s => v (s + L)) := by
  refine ⟨fun s => (h.hasDerivAt_position (s + L)).comp_add_const s L, fun s => ?_⟩
  refine ((h.hasDerivAt_slope (s + L)).comp_add_const s L).congr_deriv ?_
  rw [hK s]

/-- **Determinism**: a motion is fixed by position and slope at the start. -/
theorem unique (h : IsHillMotion K x v) (h' : IsHillMotion K y w) (hK : Continuous K)
    (hx : x 0 = y 0) (hv : v 0 = w 0) : x = y ∧ v = w := by
  set A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(K s) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hA
  have hAc : Continuous A := by
    have e : A = fun s => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
        + (-(K s)) • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      funext s
      refine ContinuousLinearMap.ext fun z => ?_
      simp [hA]
    rw [e]
    exact continuous_const.add (hK.neg.smul continuous_const)
  have key : ∀ {x v : ℝ → ℝ}, IsHillMotion K x v → ∀ s,
      HasDerivAt (fun s => (x s, v s)) (A s (x s, v s)) s := by
    intro x v h s
    refine ((h.hasDerivAt_position s).prodMk (h.hasDerivAt_slope s)).congr_deriv ?_
    simp [hA]
  have e := eq_of_hasDerivAt_linear hAc (key h) (key h') (Prod.ext hx hv)
  exact ⟨funext fun s => congrArg Prod.fst (congrFun e s),
    funext fun s => congrArg Prod.snd (congrFun e s)⟩

end IsHillMotion

/-- For continuous `K` there is a motion with any position and slope at the start. -/
theorem exists_isHillMotion (hK : Continuous K) (x₀ v₀ : ℝ) :
    ∃ x v : ℝ → ℝ, IsHillMotion K x v ∧ x 0 = x₀ ∧ v 0 = v₀ := by
  set A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s =>
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      + (-(K s)) • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) with hA
  have hAc : Continuous A := continuous_const.add (hK.neg.smul continuous_const)
  obtain ⟨z, h0, hz⟩ := exists_hasDerivAt_linear hAc (g := fun _ => 0) continuous_const (x₀, v₀)
  refine ⟨fun s => (z s).1, fun s => (z s).2, ⟨fun s => ?_, fun s => ?_⟩, by simp [h0],
    by simp [h0]⟩
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
    simpa [hA, Function.comp_def] using h
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
    simpa [hA, Function.comp_def] using h

theorem exists_isHillBasis (hK : Continuous K) : ∃ c c' d d' : ℝ → ℝ, IsHillBasis K c c' d d' := by
  obtain ⟨c, c', hc, hc0, hc1⟩ := exists_isHillMotion hK 1 0
  obtain ⟨d, d', hd, hd0, hd1⟩ := exists_isHillMotion hK 0 1
  exact ⟨c, c', d, d', hc, hd, hc0, hc1, hd0, hd1⟩

namespace IsHillBasis

/-- The **Wronskian** of the two solutions is one. -/
theorem wronskian (h : IsHillBasis K c c' d d') (s : ℝ) : c s * d' s - d s * c' s = 1 := by
  have hd : ∀ s, HasDerivAt (fun s => c s * d' s - d s * c' s) 0 s := fun s => by
    refine (((h.cosine.hasDerivAt_position s).mul (h.sine.hasDerivAt_slope s)).sub
      ((h.sine.hasDerivAt_position s).mul (h.cosine.hasDerivAt_slope s))).congr_deriv ?_
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s 0
  rw [e, h.cos_zero, h.sin_slope_zero, h.sin_zero]
  ring

theorem det_transferMatrix (h : IsHillBasis K c c' d d') (s : ℝ) :
    (transferMatrix c c' d d' s).det = 1 := by
  rw [transferMatrix, det_fin_two_of]
  exact h.wronskian s

/-- Every motion is the combination of the two with its initial position and slope. -/
theorem eq_add (h : IsHillBasis K c c' d d') (hm : IsHillMotion K x v) (hK : Continuous K) :
    x = (fun s => x 0 * c s + v 0 * d s) ∧ v = fun s => x 0 * c' s + v 0 * d' s := by
  refine hm.unique (h.cosine.linear_combination h.sine (x 0) (v 0)) hK ?_ ?_
  · rw [h.cos_zero, h.sin_zero]
    ring
  · rw [h.cos_slope_zero, h.sin_slope_zero]
    ring

/-- The state at `s` is the transfer matrix applied to the state at `0`. -/
theorem state_eq (h : IsHillBasis K c c' d d') (hm : IsHillMotion K x v) (hK : Continuous K)
    (s : ℝ) : ![x s, v s] = transferMatrix c c' d d' s *ᵥ ![x 0, v 0] := by
  obtain ⟨hx, hv⟩ := h.eq_add hm hK
  funext i
  fin_cases i <;>
    simp only [transferMatrix, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · rw [congrFun hx s]
    ring
  · rw [congrFun hv s]
    ring

/-- **After `n` periods** the state is `Mⁿ` applied to the first one. -/
theorem state_nat_mul (h : IsHillBasis K c c' d d') (hm : IsHillMotion K x v) (hK : Continuous K)
    (hper : Periodic K L) (n : ℕ) :
    ![x (n * L), v (n * L)] = transferMatrix c c' d d' L ^ n *ᵥ ![x 0, v 0] := by
  induction n generalizing x v with
  | zero => simp
  | succ n ih =>
    have e := ih (hm.comp_add_period hper)
    simp only [zero_add] at e
    rw [pow_succ, ← mulVec_mulVec, ← h.state_eq hm hK L, ← e]
    push_cast
    rw [add_one_mul]

end IsHillBasis

end PhysicsMath.Electromagnetism.ParticleBeams
