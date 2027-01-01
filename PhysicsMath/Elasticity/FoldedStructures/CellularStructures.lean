module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Elasticity.FoldedStructures.PoissonRatio

/-!
# Rotating squares and the honeycomb with hinges

Squares that are joined at their corners and turn alternately in opposite senses have the ratio of
Poisson `-1` in every state with `|θ| < π/4`
(Grima and Evans). A honeycomb with stiff ribs of the lengths `h`
(vertical) and `l` (at the angle `θ` to the horizontal) has the ratio
`cos² θ / ((h/l + sin θ) sin θ)`, which is negative for the re-entrant cell, `θ < 0`.

## Physical assumptions
Inputs that describe the system: the squares and ribs are rigid and the hinges turn freely; the
deformation keeps the periodicity and mirror symmetry of the pattern. (A honeycomb whose ribs bend
has the same ratio, Gibson et al.; bending is not treated here.)

## Main definitions
- `squareCorner a θ i j s t`: the corners of the rotating squares
- `honeycombVertex h l θ`: the six corners of a cell of the honeycomb

## Main results
- `squareCorner_hinge`, `squareCorner_period`: the squares stay joined, the pattern repeats
- `rotatingSquares_poissonRatio`: `-1`
- `honeycomb_edges`, `honeycomb_tiles`, `honeycomb_poissonRatio`

## References
- J. N. Grima, K. E. Evans, *Auxetic behavior from rotating squares*, J. Mater. Sci. Lett. **19**,
  1563 (2000)
- L. J. Gibson, M. F. Ashby, G. S. Schajer, C. I. Robertson, *The mechanics of two-dimensional
  cellular materials*, Proc. R. Soc. Lond. A **382**, 25 (1982)
-/

@[expose] public section

open Real

namespace PhysicsMath.Elasticity.FoldedStructures

/-! ### Rotating squares -/

/-- The distance of the centres of neighbouring squares of side `a` at the angle `θ`. -/
noncomputable def squareSpacing (a θ : ℝ) : ℝ := a * (cos θ - sin θ)

/-- The corner `(s, t)`, `s, t = ±1`, of the square at the site `(i, j)`, which is turned by
`(-1)^(i+j) θ`. -/
noncomputable def squareCorner (a θ : ℝ) (i j : ℤ) (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[squareSpacing a θ * i + a / 2 * (s * cos θ - t * ((-1) ^ (i + j) * sin θ)),
    squareSpacing a θ * j + a / 2 * (s * ((-1) ^ (i + j) * sin θ) + t * cos θ)]

/-- The squares have the side `a`: they are rigid. -/
theorem squareCorner_side (a θ : ℝ) (i j : ℤ) :
    ‖squareCorner a θ i j 1 1 - squareCorner a θ i j (-1) 1‖ = |a| ∧
      ‖squareCorner a θ i j 1 1 - squareCorner a θ i j 1 (-1)‖ = |a| := by
  have h1 : ((-1 : ℝ) ^ (i + j)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  constructor <;> rw [← sqrt_sq (norm_nonneg _), ← sqrt_sq_eq_abs] <;> congr 1 <;>
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;>
    simp only [squareCorner, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_eq_abs, sq_abs] <;>
    linear_combination a ^ 2 * sin_sq_add_cos_sq θ + a ^ 2 * sin θ ^ 2 * h1

/-- **The squares stay joined at their corners** for every angle: each shares a corner with its
right and with its upper neighbour. -/
theorem squareCorner_hinge (a θ : ℝ) (i j : ℤ) :
    squareCorner a θ i j 1 ((-1) ^ (i + j)) = squareCorner a θ (i + 1) j (-1) ((-1) ^ (i + j)) ∧
      squareCorner a θ i j (-(-1) ^ (i + j)) 1
        = squareCorner a θ i (j + 1) (-(-1) ^ (i + j)) (-1) := by
  have h1 : (-1 : ℝ) ^ (i + 1 + j) = -(-1) ^ (i + j) := by
    rw [add_right_comm, zpow_add_one₀ (by norm_num)]
    ring
  have h2 : (-1 : ℝ) ^ (i + (j + 1)) = -(-1) ^ (i + j) := by
    rw [← add_assoc, zpow_add_one₀ (by norm_num)]
    ring
  have h3 : (-1 : ℝ) ^ (i + j) = 1 ∨ (-1 : ℝ) ^ (i + j) = -1 := by
    rcases Int.even_or_odd (i + j) with h | h
    exacts [.inl h.neg_one_zpow, .inr h.neg_one_zpow]
  constructor <;> ext k <;> fin_cases k <;>
    simp only [squareCorner, squareSpacing, h1, h2, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast <;> rcases h3 with h | h <;> rw [h] <;> ring

/-- The pattern repeats after two sites, with the period `2 a (cos θ - sin θ)` in both
directions. -/
theorem squareCorner_period (a θ : ℝ) (i j : ℤ) (s t : ℝ) :
    squareCorner a θ (i + 2) j s t
        = squareCorner a θ i j s t + !₂[2 * squareSpacing a θ, 0] ∧
      squareCorner a θ i (j + 2) s t
        = squareCorner a θ i j s t + !₂[0, 2 * squareSpacing a θ] := by
  have h : ∀ n : ℤ, (-1 : ℝ) ^ (n + 2) = (-1) ^ n := fun n => by
    rw [zpow_add₀ (by norm_num)]
    norm_num
  have h1 : (-1 : ℝ) ^ (i + 2 + j) = (-1) ^ (i + j) := by rw [add_right_comm, h]
  have h2 : (-1 : ℝ) ^ (i + (j + 2)) = (-1) ^ (i + j) := by rw [← add_assoc, h]
  constructor <;> ext k <;> fin_cases k <;>
    simp only [squareCorner, h1, h2, Fin.zero_eta, Fin.mk_one, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast <;> ring

/-- **Rotating squares have the ratio of Poisson `-1`** in every state with
`|θ| < π/4`. For `θ ≤ 0` the centres
are at least the distance `a` apart, as in a real structure; that the squares then do not overlap
is not proved here. -/
theorem rotatingSquares_poissonRatio {a θ : ℝ} (ha : a ≠ 0) (h1 : -(π / 4) < θ)
    (h2 : θ < π / 4) :
    HasPoissonRatio (fun θ => 2 * squareSpacing a θ) (fun θ => 2 * squareSpacing a θ) θ (-1) := by
  have hc : 0 < cos (θ + π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 < cos (θ - π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  have h22 : (0 : ℝ) < √2 / 2 := by positivity
  rw [cos_add, cos_pi_div_four, sin_pi_div_four, ← sub_mul] at hc
  rw [cos_sub, cos_pi_div_four, sin_pi_div_four, ← add_mul] at hs
  have hm : cos θ - sin θ ≠ 0 := (pos_of_mul_pos_left hc h22.le).ne'
  have hp : cos θ + sin θ ≠ 0 := (pos_of_mul_pos_left hs h22.le).ne'
  have d : HasDerivAt (fun θ => 2 * squareSpacing a θ) (2 * (a * (-sin θ - cos θ))) θ :=
    (((hasDerivAt_cos θ).fun_sub (hasDerivAt_sin θ)).const_mul a).const_mul 2
  have hd : 2 * (a * (-sin θ - cos θ)) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (mul_ne_zero ha fun h => hp ?_)
    linear_combination -h
  have hL : 2 * squareSpacing a θ ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero ha hm)
  refine ⟨_, _, d, d, hd, hL, hL, ?_⟩
  rw [neg_div, div_self (div_ne_zero hd hL)]

/-! ### The honeycomb -/

/-- The six corners of a cell of the honeycomb with vertical ribs of length `h` and inclined ribs
of length `l` at the angle `θ` to the horizontal. -/
noncomputable def honeycombVertex (h l θ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[0, h], !₂[l * cos θ, h + l * sin θ], !₂[2 * (l * cos θ), h],
    !₂[2 * (l * cos θ), 0], !₂[l * cos θ, -(l * sin θ)]]

/-- The ribs keep their lengths: two have the length `|h|` and four the length `|l|`. -/
theorem honeycomb_edges (h l θ : ℝ) (k : Fin 6) :
    ‖honeycombVertex h l θ (k + 1) - honeycombVertex h l θ k‖
      = if k = 0 ∨ k = 3 then |h| else |l| := by
  have key : ‖honeycombVertex h l θ (k + 1) - honeycombVertex h l θ k‖ ^ 2
      = (if k = 0 ∨ k = 3 then h else l) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;> simp [honeycombVertex, Fin.ext_iff, two_mul, mul_pow] <;>
      linear_combination l ^ 2 * sin_sq_add_cos_sq θ
  rw [← apply_ite (fun x : ℝ => |x|), ← sqrt_sq (norm_nonneg _), key, sqrt_sq_eq_abs]

/-- The cells fit together: translated by `(2 l cos θ, 0)` and by `(l cos θ, h + l sin θ)`, a cell
shares a rib with the original one. -/
theorem honeycomb_tiles (h l θ : ℝ) :
    honeycombVertex h l θ 0 + !₂[2 * (l * cos θ), 0] = honeycombVertex h l θ 4 ∧
    honeycombVertex h l θ 1 + !₂[2 * (l * cos θ), 0] = honeycombVertex h l θ 3 ∧
    honeycombVertex h l θ 0 + !₂[l * cos θ, h + l * sin θ] = honeycombVertex h l θ 2 ∧
    honeycombVertex h l θ 5 + !₂[l * cos θ, h + l * sin θ] = honeycombVertex h l θ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp [honeycombVertex, two_mul]

/-- **The honeycomb**: with the rectangular cell of width `2 l cos θ` and height
`2 (h + l sin θ)`, the ratio of Poisson is `cos² θ / ((h/l + sin θ) sin θ)`. -/
theorem honeycomb_poissonRatio {h l θ : ℝ} (hl : l ≠ 0) (hc : cos θ ≠ 0) (hs : sin θ ≠ 0)
    (hh : h + l * sin θ ≠ 0) :
    HasPoissonRatio (fun θ => 2 * (l * cos θ)) (fun θ => 2 * (h + l * sin θ)) θ
      (cos θ ^ 2 / ((h / l + sin θ) * sin θ)) := by
  have d1 : HasDerivAt (fun θ => 2 * (l * cos θ)) (2 * (l * -sin θ)) θ :=
    ((hasDerivAt_cos θ).const_mul l).const_mul 2
  have d2 : HasDerivAt (fun θ => 2 * (h + l * sin θ)) (2 * (l * cos θ)) θ :=
    (((hasDerivAt_sin θ).const_mul l).const_add h).const_mul 2
  refine ⟨_, _, d1, d2, mul_ne_zero two_ne_zero (mul_ne_zero hl (neg_ne_zero.2 hs)),
    mul_ne_zero two_ne_zero (mul_ne_zero hl hc), mul_ne_zero two_ne_zero hh, ?_⟩
  have e : h / l + sin θ = (h + l * sin θ) / l := by
    field_simp
  rw [e]
  field_simp

/-- **The re-entrant honeycomb is auxetic**: the ratio is negative for `θ < 0`. -/
theorem honeycomb_ratio_neg {h l θ : ℝ} (hl : 0 < l) (hθ : -(π / 2) < θ) (hθ' : θ < 0)
    (hh : 0 < h + l * sin θ) : cos θ ^ 2 / ((h / l + sin θ) * sin θ) < 0 := by
  have hs : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt hθ' (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθ, by linarith [pi_pos]⟩
  have e : h / l + sin θ = (h + l * sin θ) / l := by
    field_simp
  rw [e]
  exact div_neg_of_pos_of_neg (pow_pos hc 2) (mul_neg_of_pos_of_neg (div_pos hh hl) hs)

end PhysicsMath.Elasticity.FoldedStructures
