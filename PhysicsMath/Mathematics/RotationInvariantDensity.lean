module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Products of functions of the entries that rotations do not change

For a symmetric `2 × 2` matrix with entries `x, y` on the diagonal and `z` off the diagonal: if
`p x * q y * r z` is positive, differentiable and does not change when the matrix is rotated, then
`p` and `q` are Gaussians with the same coefficients and `r` is a centred Gaussian. Pure
analysis; no physical assumption is used.

## Main results
- `exists_gaussian_of_rotation_invariant_prod`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

private theorem eq_of_hasDerivAt_eq {f g d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (x : ℝ) : f x - g x = f 0 - g 0 := by
  have h : ∀ y, HasDerivAt (f - g) 0 y := fun y => by
    simpa using (hf y).sub (hg y)
  exact is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0

private theorem eq_mul_exp_of_log {p : ℝ → ℝ} (hp : ∀ x, 0 < p x) {e : ℝ → ℝ} {x : ℝ}
    (h : log (p x) - e x = log (p 0)) : p x = p 0 * exp (e x) := by
  rw [← exp_log (hp x), ← exp_log (hp 0), ← exp_add, ← h]
  congr 1
  ring

/-- **A product of functions of the entries of a symmetric `2 × 2` matrix that all rotations leave
unchanged is a Gaussian.** -/
theorem exists_gaussian_of_rotation_invariant_prod {p q r : ℝ → ℝ} (hp : ∀ x, 0 < p x)
    (hq : ∀ x, 0 < q x) (hr : ∀ x, 0 < r x) (hpd : Differentiable ℝ p)
    (hqd : Differentiable ℝ q) (hrd : Differentiable ℝ r)
    (h : ∀ θ x y z : ℝ,
      p (cos θ ^ 2 * x - 2 * cos θ * sin θ * z + sin θ ^ 2 * y)
        * q (sin θ ^ 2 * x + 2 * cos θ * sin θ * z + cos θ ^ 2 * y)
        * r (cos θ * sin θ * (x - y) + (cos θ ^ 2 - sin θ ^ 2) * z) = p x * q y * r z) :
    ∃ k b : ℝ, (∀ x, p x = p 0 * exp (k / 2 * x ^ 2 + b * x))
      ∧ (∀ y, q y = q 0 * exp (k / 2 * y ^ 2 + b * y)) ∧ ∀ z, r z = r 0 * exp (k * z ^ 2) := by
  set f : ℝ → ℝ := fun x => log (p x) with hf
  set g : ℝ → ℝ := fun x => log (q x) with hg
  set l : ℝ → ℝ := fun x => log (r x) with hl
  have hfd : ∀ x, HasDerivAt f (deriv f x) x := fun x => ((hpd x).log (hp x).ne').hasDerivAt
  have hgd : ∀ x, HasDerivAt g (deriv g x) x := fun x => ((hqd x).log (hq x).ne').hasDerivAt
  have hld : ∀ x, HasDerivAt l (deriv l x) x := fun x => ((hrd x).log (hr x).ne').hasDerivAt
  -- the derivative in the angle at zero
  have key : ∀ x y z : ℝ,
      -(2 * z) * deriv f x + 2 * z * deriv g y + (x - y) * deriv l z = 0 := by
    intro x y z
    have hc : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
    have hs : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
    have hc2 := hc.pow 2
    have hs2 := hs.pow 2
    have hcs := hc.mul hs
    have h1 : HasDerivAt
        (fun θ => cos θ ^ 2 * x - 2 * cos θ * sin θ * z + sin θ ^ 2 * y) (-(2 * z)) 0 := by
      refine (((hc2.mul_const x).sub (((hc.const_mul 2).mul hs).mul_const z)).add
        (hs2.mul_const y)).congr_deriv ?_
      simp
    have h2 : HasDerivAt
        (fun θ => sin θ ^ 2 * x + 2 * cos θ * sin θ * z + cos θ ^ 2 * y) (2 * z) 0 := by
      refine (((hs2.mul_const x).add (((hc.const_mul 2).mul hs).mul_const z)).add
        (hc2.mul_const y)).congr_deriv ?_
      simp
    have h3 : HasDerivAt
        (fun θ => cos θ * sin θ * (x - y) + (cos θ ^ 2 - sin θ ^ 2) * z) (x - y) 0 := by
      refine ((hcs.mul_const (x - y)).add ((hc2.sub hs2).mul_const z)).congr_deriv ?_
      simp
    have e1 : cos 0 ^ 2 * x - 2 * cos 0 * sin 0 * z + sin 0 ^ 2 * y = x := by simp
    have e2 : sin 0 ^ 2 * x + 2 * cos 0 * sin 0 * z + cos 0 ^ 2 * y = y := by simp
    have e3 : cos 0 * sin 0 * (x - y) + (cos 0 ^ 2 - sin 0 ^ 2) * z = z := by simp
    have H := (((e1.symm ▸ hfd x : HasDerivAt f (deriv f x) _).comp 0 h1).add
      ((e2.symm ▸ hgd y : HasDerivAt g (deriv g y) _).comp 0 h2)).add
      ((e3.symm ▸ hld z : HasDerivAt l (deriv l z) _).comp 0 h3)
    have hconst : ∀ θ, f (cos θ ^ 2 * x - 2 * cos θ * sin θ * z + sin θ ^ 2 * y)
        + g (sin θ ^ 2 * x + 2 * cos θ * sin θ * z + cos θ ^ 2 * y)
        + l (cos θ * sin θ * (x - y) + (cos θ ^ 2 - sin θ ^ 2) * z)
        = f x + g y + l z := fun θ => by
      have hlog : ∀ a b c : ℝ, f a + g b + l c = log (p a * q b * r c) := fun a b c => by
        rw [log_mul (mul_pos (hp a) (hq b)).ne' (hr c).ne', log_mul (hp a).ne' (hq b).ne']
      rw [hlog, hlog, h]
    have H0 := H.unique ((hasDerivAt_const (0 : ℝ) (f x + g y + l z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hconst))
    linear_combination H0
  have hfg : ∀ x, deriv g x = deriv f x := fun x => by
    linear_combination (1 / 2 : ℝ) * key x x 1
  set k := deriv l 1 / 2 with hk
  set b := deriv f 0 with hb
  have hf' : ∀ x, deriv f x = k * x + b := fun x => by
    have := key x 0 1
    rw [hfg] at this
    linear_combination (-1 / 2 : ℝ) * this
  have hl' : ∀ z, deriv l z = 2 * k * z := fun z => by
    have := key 1 0 z
    rw [hfg, hf', hf'] at this
    linear_combination this
  have hquad : ∀ x, HasDerivAt (fun x => k / 2 * x ^ 2 + b * x) (k * x + b) x := fun x => by
    refine (((hasDerivAt_pow 2 x).const_mul (k / 2)).add
      ((hasDerivAt_id x).const_mul b)).congr_deriv ?_
    push_cast
    ring
  have hsq : ∀ x, HasDerivAt (fun x => k * x ^ 2) (2 * k * x) x := fun x => by
    refine ((hasDerivAt_pow 2 x).const_mul k).congr_deriv ?_
    push_cast
    ring
  refine ⟨k, b, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · refine eq_mul_exp_of_log hp (e := fun x => k / 2 * x ^ 2 + b * x) ?_
    simpa [hf] using eq_of_hasDerivAt_eq (fun y => hf' y ▸ hfd y) hquad x
  · refine eq_mul_exp_of_log hq (e := fun x => k / 2 * x ^ 2 + b * x) ?_
    simpa [hg] using eq_of_hasDerivAt_eq (fun y => ((hfg y).trans (hf' y)) ▸ hgd y) hquad x
  · refine eq_mul_exp_of_log hr (e := fun x => k * x ^ 2) ?_
    simpa [hl] using eq_of_hasDerivAt_eq (fun y => hl' y ▸ hld y) hsq x

end PhysicsMath.Mathematics
