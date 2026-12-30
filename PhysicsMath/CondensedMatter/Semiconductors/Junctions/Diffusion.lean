module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.BoundedConvex

/-!
# Minority carriers in a neutral region diffuse and recombine

In a neutral region the few carriers of the other kind (the minority carriers, density `p`,
equilibrium density `p₀`) feel hardly any field. They diffuse, with the constant `D`, and recombine
within the lifetime `τ`:

`D p'' = (p - p₀)/τ`, that is `p'' = (p - p₀)/L²`, `L = √(D τ)`.

On the half line `x ≥ 0` with `p(0) = P` there is exactly one bounded solution,
`p₀ + (P - p₀) e^{-x/L}`; between two places with given densities it is a combination of `sinh`.

## Physical assumptions
- Diffusion and recombination with a lifetime, without field, for the steady state: inputs that
  describe the model (van Roosbroeck; Shockley).

## Main definitions
- `IsDiffusionSolution L p0 s p p'`, `diffusionLength`

## Main results
- `isDiffusionSolution_halfLine`, `IsDiffusionSolution.eq_halfLine`: the bounded solution
- `isDiffusionSolution_interval`, `IsDiffusionSolution.eq_interval`: two boundary values
- `halfLine_current`, `interval_current_left`, `interval_current_right`: the currents

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set PhysicsMath.Mathematics

/-- The **diffusion length** `L = √(D τ)`. -/
noncomputable def diffusionLength (D τ : ℝ) : ℝ := √(D * τ)

/-- `p` with the derivative `p'` solves `p'' = (p - p₀)/L²` on the set `s`. -/
def IsDiffusionSolution (L p0 : ℝ) (s : Set ℝ) (p p' : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, HasDerivWithinAt p (p' x) s x ∧ HasDerivWithinAt p' ((p x - p0) / L ^ 2) s x

/-- `D p'' = (p - p₀)/τ` is `p'' = (p - p₀)/L²` with `L = √(D τ)`. -/
theorem diffusion_equation_iff {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a p p0 : ℝ) :
    D * a = (p - p0) / τ ↔ a = (p - p0) / diffusionLength D τ ^ 2 := by
  rw [diffusionLength, sq_sqrt (mul_pos hD hτ).le, eq_div_iff hτ.ne',
    eq_div_iff (mul_pos hD hτ).ne']
  constructor <;> intro h <;> linear_combination h

variable {L p0 P Q d : ℝ} {p p' q q' : ℝ → ℝ}

/-- The difference of two solutions solves the equation without source. -/
private theorem IsDiffusionSolution.sub {s : Set ℝ} (hp : IsDiffusionSolution L p0 s p p')
    (hq : IsDiffusionSolution L p0 s q q') :
    (∀ x ∈ s, HasDerivWithinAt (fun y => p y - q y) (p' x - q' x) s x)
      ∧ (∀ x ∈ s, HasDerivWithinAt (fun y => p' y - q' y) ((p x - q x) / L ^ 2) s x)
      ∧ ∀ x ∈ s, 0 ≤ (p x - q x) * ((p x - q x) / L ^ 2) := by
  refine ⟨fun x hx => (hp x hx).1.sub (hq x hx).1, fun x hx => ?_, fun x _ => ?_⟩
  · exact ((hp x hx).2.sub (hq x hx).2).congr_deriv (by ring)
  · rw [← mul_div_assoc, ← sq]
    positivity

/-- The solution on the half line. -/
theorem isDiffusionSolution_halfLine (L p0 P : ℝ) :
    IsDiffusionSolution L p0 (Ici 0) (fun x => p0 + (P - p0) * exp (-(x / L)))
      (fun x => -((P - p0) / L) * exp (-(x / L))) := by
  intro x _
  have e : HasDerivAt (fun x => exp (-(x / L))) (exp (-(x / L)) * -(1 / L)) x :=
    ((hasDerivAt_id x).div_const L).neg.exp
  constructor
  · exact (((e.const_mul (P - p0)).const_add p0).congr_deriv (by ring)).hasDerivWithinAt
  · refine ((e.const_mul (-((P - p0) / L))).congr_deriv ?_).hasDerivWithinAt
    rw [add_sub_cancel_left]
    ring

/-- **The only bounded solution on the half line** with `p(0) = P` is
`p₀ + (P - p₀) e^{-x/L}`. -/
theorem IsDiffusionSolution.eq_halfLine (hL : 0 < L) (hp : IsDiffusionSolution L p0 (Ici 0) p p')
    (h0 : p 0 = P) {M : ℝ} (hM : ∀ x ∈ Ici (0 : ℝ), |p x| ≤ M) :
    EqOn p (fun x => p0 + (P - p0) * exp (-(x / L))) (Ici 0) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hp.sub (isDiffusionSolution_halfLine L p0 P)
  refine sub_eq_zero.1 (eq_zero_of_bounded_of_mul_nonneg_Ici (M := M + (|p0| + |P - p0|))
    h1 h2 h3 (fun y hy => ?_) ?_ hx)
  · refine (abs_sub _ _).trans (add_le_add (hM y hy) ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_)))
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hy hL.le)))
  · simp [h0]

/-- The solution with the values `P` at `0` and `Q` at `d`. -/
theorem isDiffusionSolution_interval (L p0 P Q d : ℝ) :
    IsDiffusionSolution L p0 (Icc 0 d)
      (fun x => p0 + ((P - p0) * sinh ((d - x) / L) + (Q - p0) * sinh (x / L)) / sinh (d / L))
      (fun x => (-(P - p0) * cosh ((d - x) / L) + (Q - p0) * cosh (x / L)) / (L * sinh (d / L)))
    := by
  intro x _
  have a : HasDerivAt (fun x => (d - x) / L) (-(1 / L)) x :=
    (((hasDerivAt_id x).const_sub d).div_const L).congr_deriv (by ring)
  have b : HasDerivAt (fun x => x / L) (1 / L) x := (hasDerivAt_id x).div_const L
  constructor
  · refine (((((a.sinh.const_mul (P - p0)).add (b.sinh.const_mul (Q - p0))).div_const
      (sinh (d / L))).const_add p0).congr_deriv ?_).hasDerivWithinAt
    ring
  · refine ((((a.cosh.const_mul (-(P - p0))).add (b.cosh.const_mul (Q - p0))).div_const
      (L * sinh (d / L))).congr_deriv ?_).hasDerivWithinAt
    rw [add_sub_cancel_left]
    ring

/-- **A solution on `[0, d]` is determined by its two boundary values.** -/
theorem IsDiffusionSolution.eq_interval (hL : 0 < L) (hd : 0 < d)
    (hp : IsDiffusionSolution L p0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = Q) :
    EqOn p (fun x => p0 + ((P - p0) * sinh ((d - x) / L) + (Q - p0) * sinh (x / L))
      / sinh (d / L)) (Icc 0 d) := by
  intro x hx
  have s : sinh (d / L) ≠ 0 := (sinh_pos_iff.2 (div_pos hd hL)).ne'
  obtain ⟨a, b, c⟩ := hp.sub (isDiffusionSolution_interval L p0 P Q d)
  refine sub_eq_zero.1 (eq_zero_of_mul_nonneg_Icc a b c ?_ ?_ hx)
  · simp [h0, mul_div_assoc, div_self s]
  · simp [h1, mul_div_assoc, div_self s]

/-- The derivative of a solution is determined at each point of a half line or interval. -/
theorem IsDiffusionSolution.deriv_eq_of_eqOn {s : Set ℝ} (hp : IsDiffusionSolution L p0 s p p')
    (hq : IsDiffusionSolution L p0 s q q') (h : EqOn p q s) {x : ℝ} (hx : x ∈ s)
    (hs : UniqueDiffWithinAt ℝ s x) : p' x = q' x :=
  hs.eq_deriv _ (hp x hx).1 ((hq x hx).1.congr h (h hx))

/-- **The current into the half line**: `-D p'(0) = D (P - p₀)/L`. -/
theorem halfLine_current (hL : 0 < L) (hp : IsDiffusionSolution L p0 (Ici 0) p p')
    (h0 : p 0 = P) {M : ℝ} (hM : ∀ x ∈ Ici (0 : ℝ), |p x| ≤ M) : p' 0 = -((P - p0) / L) := by
  rw [hp.deriv_eq_of_eqOn (isDiffusionSolution_halfLine L p0 P) (hp.eq_halfLine hL h0 hM)
    self_mem_Ici (uniqueDiffWithinAt_Ici 0), zero_div, neg_zero, exp_zero, mul_one]

/-- **The current into a layer of width `d`** with the densities `P` and `Q` at its ends. -/
theorem interval_current_left (hL : 0 < L) (hd : 0 < d)
    (hp : IsDiffusionSolution L p0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = Q) :
    p' 0 = -((P - p0) * cosh (d / L) - (Q - p0)) / (L * sinh (d / L)) := by
  rw [hp.deriv_eq_of_eqOn (isDiffusionSolution_interval L p0 P Q d)
    (hp.eq_interval hL hd h0 h1) (left_mem_Icc.2 hd.le)
    (uniqueDiffOn_Icc hd 0 (left_mem_Icc.2 hd.le)), sub_zero, zero_div, cosh_zero]
  ring

/-- **The current out of a layer of width `d`** at its other end. -/
theorem interval_current_right (hL : 0 < L) (hd : 0 < d)
    (hp : IsDiffusionSolution L p0 (Icc 0 d) p p') (h0 : p 0 = P) (h1 : p d = Q) :
    p' d = -((P - p0) - (Q - p0) * cosh (d / L)) / (L * sinh (d / L)) := by
  rw [hp.deriv_eq_of_eqOn (isDiffusionSolution_interval L p0 P Q d)
    (hp.eq_interval hL hd h0 h1) (right_mem_Icc.2 hd.le)
    (uniqueDiffOn_Icc hd d (right_mem_Icc.2 hd.le)), sub_self, zero_div, cosh_zero]
  ring

end PhysicsMath.CondensedMatter.Semiconductors
