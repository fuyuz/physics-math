module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Poisson brackets of a constant antisymmetric tensor

On a normed space `P`, a constant antisymmetric tensor `J`, seen as a map from covectors to
vectors, defines the bracket `{F, G}(x) = dF_x (J (dG_x))` of functions on `P`. It is a derivation
in each argument and satisfies the Jacobi identity. No finite dimension and no nondegeneracy is
needed. Pure analysis; no physical assumption is used.

## Main results
- `bracket_antisymm`, `bracket_add_left`, `bracket_smul_left`, `bracket_mul_left`
- `hasFDerivAt_bracket`
- `bracket_jacobi`: the Jacobi identity for `C²` functions
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The bracket `{F, G}(x) = dF_x (J (dG_x))` of the functions `F` and `G` for the tensor `J`. -/
noncomputable def bracket (J : StrongDual ℝ P →L[ℝ] P) (F G : P → ℝ) (x : P) : ℝ :=
  fderiv ℝ F x (J (fderiv ℝ G x))

variable {J : StrongDual ℝ P →L[ℝ] P} {F G H : P → ℝ} {x : P}

/-- `{F, G} = -{G, F}`. -/
theorem bracket_antisymm (hJ : ∀ α β : StrongDual ℝ P, α (J β) = -β (J α)) (F G : P → ℝ) (x : P) :
    bracket J F G x = -bracket J G F x :=
  hJ _ _

/-- `{F, F} = 0`. -/
theorem bracket_self (hJ : ∀ α β : StrongDual ℝ P, α (J β) = -β (J α)) (F : P → ℝ) (x : P) :
    bracket J F F x = 0 := by
  have := bracket_antisymm hJ F F x
  linarith

theorem bracket_add_left (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    bracket J (fun y => F y + G y) H x = bracket J F H x + bracket J G H x := by
  rw [bracket, fderiv_fun_add hF hG]
  rfl

theorem bracket_add_right (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x) :
    bracket J F (fun y => G y + H y) x = bracket J F G x + bracket J F H x := by
  rw [bracket, fderiv_fun_add hG hH, map_add, map_add]
  rfl

theorem bracket_smul_left (c : ℝ) (hF : DifferentiableAt ℝ F x) :
    bracket J (fun y => c * F y) G x = c * bracket J F G x := by
  rw [bracket, fderiv_const_mul hF]
  rfl

theorem bracket_smul_right (c : ℝ) (hG : DifferentiableAt ℝ G x) :
    bracket J F (fun y => c * G y) x = c * bracket J F G x := by
  rw [bracket, fderiv_const_mul hG, map_smul, map_smul]
  rfl

@[simp]
theorem bracket_const_left (c : ℝ) : bracket J (fun _ => c) G x = 0 := by
  simp [bracket]

@[simp]
theorem bracket_const_right (c : ℝ) : bracket J F (fun _ => c) x = 0 := by
  simp [bracket]

/-- **The product rule** `{F G, H} = F {G, H} + {F, H} G`. -/
theorem bracket_mul_left (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    bracket J (fun y => F y * G y) H x = F x * bracket J G H x + bracket J F H x * G x := by
  rw [bracket, fderiv_fun_mul hF hG]
  change F x * fderiv ℝ G x (J (fderiv ℝ H x)) + G x * fderiv ℝ F x (J (fderiv ℝ H x))
    = F x * fderiv ℝ G x (J (fderiv ℝ H x)) + fderiv ℝ F x (J (fderiv ℝ H x)) * G x
  ring

/-- **The product rule** `{F, G H} = G {F, H} + {F, G} H`. -/
theorem bracket_mul_right (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x) :
    bracket J F (fun y => G y * H y) x = G x * bracket J F H x + bracket J F G x * H x := by
  rw [bracket, fderiv_fun_mul hG hH, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  change G x * fderiv ℝ F x (J (fderiv ℝ H x)) + H x * fderiv ℝ F x (J (fderiv ℝ G x))
    = G x * fderiv ℝ F x (J (fderiv ℝ H x)) + fderiv ℝ F x (J (fderiv ℝ G x)) * H x
  ring

/-- A `C²` function has a differentiable derivative. -/
theorem hasFDerivAt_fderiv_of_contDiffAt {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : P → Q} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- The derivative of the bracket, in terms of the second derivatives. -/
theorem hasFDerivAt_bracket (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    HasFDerivAt (bracket J F G)
      ((fderiv ℝ F x).comp (J.comp (fderiv ℝ (fderiv ℝ G) x))
        + (fderiv ℝ (fderiv ℝ F) x).flip (J (fderiv ℝ G x))) x :=
  (hasFDerivAt_fderiv_of_contDiffAt hF).clm_apply
    (J.hasFDerivAt.comp x (hasFDerivAt_fderiv_of_contDiffAt hG))

/-- The bracket of two functions that are `C^{n+1}` is `C^n`. -/
theorem contDiffAt_bracket {n : ℕ∞} (hF : ContDiffAt ℝ (n + 1) F x)
    (hG : ContDiffAt ℝ (n + 1) G x) : ContDiffAt ℝ n (bracket J F G) x :=
  (hF.fderiv_right le_rfl).clm_apply (J.contDiff.contDiffAt.comp x (hG.fderiv_right le_rfl))

/-- `d{F, G} (J dH)`, expanded. -/
theorem bracket_bracket_left (hJ : ∀ α β : StrongDual ℝ P, α (J β) = -β (J α))
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    bracket J (bracket J F G) H x
      = fderiv ℝ (fderiv ℝ F) x (J (fderiv ℝ H x)) (J (fderiv ℝ G x))
        - fderiv ℝ (fderiv ℝ G) x (J (fderiv ℝ H x)) (J (fderiv ℝ F x)) := by
  rw [bracket, (hasFDerivAt_bracket hF hG).fderiv, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ]
  change -(fderiv ℝ (fderiv ℝ G) x (J (fderiv ℝ H x)) (J (fderiv ℝ F x)))
    + fderiv ℝ (fderiv ℝ F) x (J (fderiv ℝ H x)) (J (fderiv ℝ G x)) = _
  ring

/-- **The Jacobi identity** `{{F, G}, H} + {{G, H}, F} + {{H, F}, G} = 0` for functions that are
`C²` at `x`. -/
theorem bracket_jacobi (hJ : ∀ α β : StrongDual ℝ P, α (J β) = -β (J α))
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (hH : ContDiffAt ℝ 2 H x) :
    bracket J (bracket J F G) H x + bracket J (bracket J G H) F x
      + bracket J (bracket J H F) G x = 0 := by
  have symm : ∀ {f : P → ℝ}, ContDiffAt ℝ 2 f x → ∀ v w,
      fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
    fun hf v w => (hf.isSymmSndFDerivAt (by simp)).eq v w
  rw [bracket_bracket_left hJ hF hG, bracket_bracket_left hJ hG hH,
    bracket_bracket_left hJ hH hF,
    symm hF (J (fderiv ℝ H x)), symm hG (J (fderiv ℝ F x)), symm hH (J (fderiv ℝ G x))]
  ring

end PhysicsMath.Mathematics
