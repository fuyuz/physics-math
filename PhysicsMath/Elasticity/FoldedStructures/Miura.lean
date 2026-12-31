module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Elasticity.FoldedStructures.PoissonRatio

/-!
# The fold of Miura

A sheet creased into parallelograms with the sides `a`, `b` and the angle `γ` folds with one
parameter `θ`, with the corners at `(i S, j L + (i mod 2) V, (j mod 2) H)` where
`H = a sin θ sin γ`, `S = b cos θ tan γ / √(1 + cos² θ tan² γ)`, `L = a √(1 - sin² θ sin² γ)` and
`V = b / √(1 + cos² θ tan² γ)`. All faces keep their shape for every `θ`: the surface folds
without bending its faces. Its ratio of Poisson in the plane of the sheet is `-cos² θ tan² γ`,
negative: the sheet unfolds in both directions at once.

## Physical assumptions
Inputs that describe the system: rigid flat faces and hinges along the creases.

## Main definitions
- `miuraPoint a b γ θ i j`: the corners
- `miuraFace a b γ θ i j`: the four corners of a face

## Main results
- `miuraFace_isParallelogram`, `miuraFace_dist_eq`: the faces are rigid
- `miuraPoint_period`
- `miura_poissonRatio`

## References
- M. Schenk, S. D. Guest, *Geometry of Miura-folded metamaterials*, Proc. Natl. Acad. Sci. USA
  **110**, 3276 (2013)
-/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace PhysicsMath.Elasticity.FoldedStructures

variable (a b γ θ : ℝ)

/-- The height `H` of the fold. -/
noncomputable def miuraH : ℝ := a * sin θ * sin γ

/-- The length `S` of the cell along the first direction. -/
noncomputable def miuraS : ℝ := b * cos θ * tan γ / √(1 + cos θ ^ 2 * tan γ ^ 2)

/-- The length `L` of the cell along the second direction. -/
noncomputable def miuraL : ℝ := a * √(1 - sin θ ^ 2 * sin γ ^ 2)

/-- The offset `V` of the zigzag. -/
noncomputable def miuraV : ℝ := b / √(1 + cos θ ^ 2 * tan γ ^ 2)

/-- The corner `(i, j)` of the folded sheet. -/
noncomputable def miuraPoint (i j : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[i * miuraS b γ θ, j * miuraL a γ θ + (i % 2 : ℤ) * miuraV b γ θ,
    (j % 2 : ℤ) * miuraH a γ θ]

/-- The corners of the face `(i, j)` in cyclic order. -/
noncomputable def miuraFace (i j : ℤ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![miuraPoint a b γ θ i j, miuraPoint a b γ θ (i + 1) j, miuraPoint a b γ θ (i + 1) (j + 1),
    miuraPoint a b γ θ i (j + 1)]

/-- The sign `±1` with which the parity changes from `n` to `n + 1`. -/
private def paritySign (n : ℤ) : ℤ := (n + 1) % 2 - n % 2

private theorem paritySign_sq (n : ℤ) : (paritySign n : ℝ) ^ 2 = 1 := by
  have h : paritySign n = 1 ∨ paritySign n = -1 := by
    unfold paritySign
    omega
  rcases h with h | h <;> rw [h] <;> norm_num

/-- The two edge vectors of a face. -/
private noncomputable def edgeW (i : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[miuraS b γ θ, paritySign i * miuraV b γ θ, 0]

private noncomputable def edgeU (j : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, miuraL a γ θ, paritySign j * miuraH a γ θ]

private theorem miuraFace_eq (i j : ℤ) :
    miuraFace a b γ θ i j = fun k => miuraPoint a b γ θ i j
      + ![0, edgeW b γ θ i, edgeW b γ θ i + edgeU a γ θ j, edgeU a γ θ j] k := by
  have h : ∀ m : ℤ, (((m + 1) % 2 : ℤ) : ℝ) = (m % 2 : ℤ) + paritySign m := fun m => by
    rw [paritySign]
    push_cast
    ring
  funext k
  fin_cases k <;> ext c <;> fin_cases c <;>
    simp [miuraFace, miuraPoint, edgeW, edgeU, h] <;> ring

/-- **The faces are parallelograms**, and so flat. -/
theorem miuraFace_isParallelogram (i j : ℤ) :
    miuraFace a b γ θ i j 2 - miuraFace a b γ θ i j 3
      = miuraFace a b γ θ i j 1 - miuraFace a b γ θ i j 0 := by
  simp only [miuraFace_eq, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  abel

/-- The edges have the lengths `a` and `b` and the angle between them is `γ` or `π - γ`. -/
private theorem gram (hγ : 0 < γ) (hγ' : γ < π / 2) (i j : ℤ) :
    ‖edgeW b γ θ i‖ ^ 2 = b ^ 2 ∧ ‖edgeU a γ θ j‖ ^ 2 = a ^ 2 ∧
      ⟪edgeW b γ θ i, edgeU a γ θ j⟫_ℝ = paritySign i * (a * b * cos γ) := by
  have hc : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hγ'⟩
  set D := 1 + cos θ ^ 2 * tan γ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hsD : √D ^ 2 = D := sq_sqrt hD0.le
  have hs1 : sin θ ^ 2 * sin γ ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) (sin_sq_le_one θ)).trans (sin_sq_le_one γ)
  have htan : tan γ * cos γ = sin γ := tan_mul_cos hc.ne'
  have root : √(1 - sin θ ^ 2 * sin γ ^ 2) = cos γ * √D := by
    rw [← sqrt_sq hc.le, ← sqrt_mul (sq_nonneg _), hD]
    congr 1
    linear_combination -(cos θ ^ 2 * (tan γ * cos γ + sin γ)) * htan
      - sin γ ^ 2 * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq γ
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [edgeW, miuraS, miuraV, ← hD, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_eq_abs, sq_abs, mul_pow,
      div_pow, hsD, paritySign_sq]
    field_simp
    rw [hD]
    ring
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [edgeU, miuraL, miuraH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_eq_abs, sq_abs, mul_pow,
      sq_sqrt (sub_nonneg.2 hs1), paritySign_sq]
    ring
  · have hr : √D ≠ 0 := (sqrt_pos.2 hD0).ne'
    simp only [PiLp.inner_apply, Fin.sum_univ_three, edgeW, edgeU, miuraV, miuraL, ← hD, root,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, add_zero, zero_add]
    field_simp

/-- **The faces keep their shape**: all distances between the corners of a face are the same for
every value of the folding angle. -/
theorem miuraFace_dist_eq {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < π / 2) (θ θ' : ℝ) (i j : ℤ)
    (k k' : Fin 4) :
    ‖miuraFace a b γ θ i j k - miuraFace a b γ θ i j k'‖
      = ‖miuraFace a b γ θ' i j k - miuraFace a b γ θ' i j k'‖ := by
  obtain ⟨w, u, p⟩ := gram a b γ θ hγ hγ' i j
  obtain ⟨w', u', p'⟩ := gram a b γ θ' hγ hγ' i j
  have key : ∀ x y : ℝ, ‖x • edgeW b γ θ i + y • edgeU a γ θ j‖ ^ 2
      = ‖x • edgeW b γ θ' i + y • edgeU a γ θ' j‖ ^ 2 := fun x y => by
    simp only [norm_add_sq_real, norm_smul, mul_pow, real_inner_smul_left, real_inner_smul_right,
      w, u, p, w', u', p']
  have corner : ∀ k : Fin 4, ∃ x y : ℝ, ∀ θ : ℝ, miuraFace a b γ θ i j k
      = miuraPoint a b γ θ i j + (x • edgeW b γ θ i + y • edgeU a γ θ j) := by
    intro k
    fin_cases k
    exacts [⟨0, 0, fun θ => by simp [miuraFace_eq]⟩, ⟨1, 0, fun θ => by simp [miuraFace_eq]⟩,
      ⟨1, 1, fun θ => by simp [miuraFace_eq]⟩, ⟨0, 1, fun θ => by simp [miuraFace_eq]⟩]
  obtain ⟨x, y, h⟩ := corner k
  obtain ⟨x', y', h'⟩ := corner k'
  have diff : ∀ θ : ℝ, miuraFace a b γ θ i j k - miuraFace a b γ θ i j k'
      = (x - x') • edgeW b γ θ i + (y - y') • edgeU a γ θ j := fun θ => by
    rw [h, h', sub_smul, sub_smul]
    abel
  rw [diff, diff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), key]

/-- The pattern repeats after two cells, with the periods `2 S` and `2 L`. -/
theorem miuraPoint_period (i j : ℤ) :
    miuraPoint a b γ θ (i + 2) j = miuraPoint a b γ θ i j + !₂[2 * miuraS b γ θ, 0, 0] ∧
      miuraPoint a b γ θ i (j + 2) = miuraPoint a b γ θ i j + !₂[0, 2 * miuraL a γ θ, 0] := by
  have h : ∀ n : ℤ, (n + 2) % 2 = n % 2 := fun n => by omega
  constructor <;> ext c <;> fin_cases c <;> simp [miuraPoint, h] <;> ring

private theorem hasDerivAt_radicand (x : ℝ) :
    HasDerivAt (fun θ => 1 + cos θ ^ 2 * tan γ ^ 2) (-(2 * cos x * sin x * tan γ ^ 2)) x := by
  refine ((((hasDerivAt_cos x).fun_pow 2).mul_const (tan γ ^ 2)).const_add 1).congr_deriv ?_
  push_cast
  ring

/-- **The ratio of Poisson of the fold of Miura** is `-cos² θ tan² γ`. -/
theorem miura_poissonRatio {a b γ θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hγ : 0 < γ)
    (hγ' : γ < π / 2) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    HasPoissonRatio (fun θ => 2 * miuraS b γ θ) (fun θ => 2 * miuraL a γ θ) θ
      (-(cos θ ^ 2 * tan γ ^ 2)) := by
  have hcθ : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ'⟩
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hcγ : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hγ'⟩
  have htγ : 0 < tan γ := tan_pos_of_pos_of_lt_pi_div_two hγ hγ'
  have htan : tan γ * cos γ = sin γ := tan_mul_cos hcγ.ne'
  set D := 1 + cos θ ^ 2 * tan γ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set E := 1 - sin θ ^ 2 * sin γ ^ 2 with hE
  have hED : E = cos γ ^ 2 * D := by
    rw [hE, hD]
    linear_combination -(cos θ ^ 2 * (tan γ * cos γ + sin γ)) * htan
      - sin γ ^ 2 * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq γ
  have hE0 : 0 < E := hED ▸ mul_pos (pow_pos hcγ 2) hD0
  have hrD : √D ≠ 0 := (sqrt_pos.2 hD0).ne'
  have hsD : √D ^ 2 = D := sq_sqrt hD0.le
  have hrE : √E ≠ 0 := (sqrt_pos.2 hE0).ne'
  have hsE : √E ^ 2 = E := sq_sqrt hE0.le
  have dS : HasDerivAt (fun θ => 2 * miuraS b γ θ)
      (-(2 * b * tan γ * sin θ / (√D * D))) θ := by
    have h1 := (((hasDerivAt_cos θ).const_mul b).mul_const (tan γ))
    have h2 := (hasDerivAt_radicand γ θ).sqrt hD0.ne'
    refine ((h1.fun_div h2 hrD).const_mul 2).congr_deriv ?_
    rw [← hD]
    field_simp
    rw [hsD, hD]
    ring
  have dL : HasDerivAt (fun θ => 2 * miuraL a γ θ)
      (-(2 * a * sin θ * cos θ * sin γ ^ 2 / √E)) θ := by
    have h1 : HasDerivAt (fun θ => 1 - sin θ ^ 2 * sin γ ^ 2)
        (-(2 * sin θ * cos θ * sin γ ^ 2)) θ := by
      refine ((((hasDerivAt_sin θ).fun_pow 2).mul_const (sin γ ^ 2)).const_sub 1).congr_deriv ?_
      push_cast
      ring
    refine (((h1.sqrt hE0.ne').const_mul a).const_mul 2).congr_deriv ?_
    rw [← hE]
    field_simp
  have hS : 2 * miuraS b γ θ = 2 * (b * cos θ * tan γ / √D) := rfl
  have hL : 2 * miuraL a γ θ = 2 * (a * √E) := rfl
  refine ⟨_, _, dS, dL, neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero hb) htγ.ne') hsθ.ne') (mul_ne_zero hrD hD0.ne')), ?_, ?_, ?_⟩
  · dsimp only
    rw [hS]
    exact mul_ne_zero two_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hb hcθ.ne') htγ.ne') hrD)
  · dsimp only
    rw [hL]
    exact mul_ne_zero two_ne_zero (mul_ne_zero ha hrE)
  · dsimp only
    rw [hS, hL]
    field_simp
    rw [sq_sqrt hE0.le, hED, ← htan]
    ring

end PhysicsMath.Elasticity.FoldedStructures
