module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PhysicsMath.Mathematics.PiolaIdentity
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange

/-!
# Pulling back gradient fields and densities along a differentiable map

Let `F : ℝⁿ → ℝⁿ` have the Jacobian matrix `J`. A covector field is pulled back by `Jᵀ E ∘ F`, a
flux density by `adj J (D ∘ F)`, where `adj J = det J · J⁻¹`. In three dimensions
`∇ × (Jᵀ E∘F) = adj J (∇ × E)∘F` and `∇ · (adj J D∘F) = det J (∇ · D)∘F` (Piola); the second
identity also holds in the plane. The fields may take values in any real normed space. Pure
analysis; no physical assumption is used.

## Main definitions
- `matVec`, `fieldDiv`, `fieldCurl`, `pullCovector`, `pullDensity`

## Main results
- `fieldCurl_pullCovector`: the curl of a pulled back covector field
- `fieldDiv_pullDensity_two`, `fieldDiv_pullDensity_three`: the transformation of Piola
- `jacobian_comp`, `pullCovector_pullCovector`
-/

@[expose] public section

open Matrix Filter PhysicsMath.Mathematics.PseudoRiemannian
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- A real matrix acting on a vector with entries in a real vector space. -/
def matVec (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) : Fin n → V :=
  fun i => ∑ j, M i j • v j

@[simp]
theorem matVec_one (v : Fin n → V) : matVec 1 v = v := by
  funext i
  simp [matVec, Matrix.one_apply, ite_smul]

theorem matVec_mul (M N : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) :
    matVec (M * N) v = matVec M (matVec N v) := by
  funext i
  simp only [matVec, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matVec_add (M N : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) :
    matVec (M + N) v = matVec M v + matVec N v := by
  funext i
  simp [matVec, add_smul, Finset.sum_add_distrib]

theorem matVec_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) :
    matVec (c • M) v = c • matVec M v := by
  funext i
  simp [matVec, Finset.smul_sum, smul_smul]

theorem matVec_diagonal (d : Fin n → ℝ) (v : Fin n → V) :
    matVec (diagonal d) v = fun i => d i • v i := by
  funext i
  rw [matVec, Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne' _ hj, zero_smul])
    fun h => absurd (Finset.mem_univ i) h, diagonal_apply_eq]

/-- The divergence `∑ᵢ ∂ᵢDᵢ`. -/
noncomputable def fieldDiv (D : (Fin n → ℝ) → Fin n → V) (x : Fin n → ℝ) : V :=
  ∑ i, partialDeriv i (fun y => D y i) x

/-- The curl of a field in three dimensions. -/
noncomputable def fieldCurl (E : (Fin 3 → ℝ) → Fin 3 → V) (x : Fin 3 → ℝ) : Fin 3 → V :=
  ![partialDeriv 1 (fun y => E y 2) x - partialDeriv 2 (fun y => E y 1) x,
    partialDeriv 2 (fun y => E y 0) x - partialDeriv 0 (fun y => E y 2) x,
    partialDeriv 0 (fun y => E y 1) x - partialDeriv 1 (fun y => E y 0) x]

section

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]

private theorem partialDeriv_smul_field (c : 𝕜) {f : (Fin n → ℝ) → V} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    partialDeriv j (fun y => c • f y) x = c • partialDeriv j f x := by
  rw [partialDeriv, partialDeriv, fderiv_fun_const_smul hf, _root_.smul_apply]

theorem fieldDiv_const_smul (c : 𝕜) {D : (Fin n → ℝ) → Fin n → V} {x : Fin n → ℝ}
    (hD : DifferentiableAt ℝ D x) : fieldDiv (fun y => c • D y) x = c • fieldDiv D x := by
  simp only [fieldDiv, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    partialDeriv_smul_field c (differentiableAt_pi.1 hD i) i

theorem fieldCurl_const_smul (c : 𝕜) {E : (Fin 3 → ℝ) → Fin 3 → V} {x : Fin 3 → ℝ}
    (hE : DifferentiableAt ℝ E x) : fieldCurl (fun y => c • E y) x = c • fieldCurl E x := by
  have h := fun i j => partialDeriv_smul_field c (differentiableAt_pi.1 hE i) j
  funext i
  fin_cases i <;> simp [fieldCurl, h, smul_sub]

end

/-- The pull back `Jᵀ E∘F` of a covector field. -/
noncomputable def pullCovector (F : (Fin n → ℝ) → Fin n → ℝ) (E : (Fin n → ℝ) → Fin n → V)
    (x : Fin n → ℝ) : Fin n → V :=
  matVec (jacobian F x)ᵀ (E (F x))

/-- The pull back `adj J (D∘F)` of a flux density. -/
noncomputable def pullDensity (F : (Fin n → ℝ) → Fin n → ℝ) (D : (Fin n → ℝ) → Fin n → V)
    (x : Fin n → ℝ) : Fin n → V :=
  matVec (jacobian F x).adjugate (D (F x))

variable {F G : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}

theorem fderiv_apply_eq_jacobian (hF : DifferentiableAt ℝ F x) (j a : Fin n) :
    fderiv ℝ F x (Pi.single j 1) a = jacobian F x a j :=
  (partialDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a)
    hF j).symm

/-- The chain rule for partial derivatives. -/
theorem partialDeriv_comp_map {f : (Fin n → ℝ) → V} (hf : DifferentiableAt ℝ f (F x))
    (hF : DifferentiableAt ℝ F x) (j : Fin n) :
    partialDeriv j (fun y => f (F y)) x
      = ∑ b, jacobian F x b j • partialDeriv b f (F x) := by
  have h : fderiv ℝ (fun y => f (F y)) x = (fderiv ℝ f (F x)).comp (fderiv ℝ F x) :=
    (hf.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  rw [partialDeriv, h, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum f]
  exact Finset.sum_congr rfl fun b _ => by rw [fderiv_apply_eq_jacobian hF]

theorem det_jacobian (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = (jacobian F x).det :=
  det_fderiv_eq_det_partialDeriv hF

theorem jacobian_comp (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jacobian (fun y => F (G y)) x = jacobian F (G x) * jacobian G x := by
  ext a j
  have h := partialDeriv_comp_map (f := fun z => F z a) (differentiableAt_pi.1 hF a) hG j
  rw [Matrix.mul_apply]
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [smul_eq_mul, mul_comm]
  rfl

@[simp]
theorem jacobian_id (x : Fin n → ℝ) : jacobian (fun y => y) x = 1 := by
  ext a j
  have h := partialDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a)
    (f := fun y : Fin n → ℝ => y) (x := x) differentiableAt_id j
  refine h.trans ?_
  simp [partialDeriv, Matrix.one_apply, Pi.single_apply]

theorem Filter.EventuallyEq.jacobian_eq (h : F =ᶠ[𝓝 x] G) : jacobian F x = jacobian G x := by
  ext a j
  have ha : (fun z => F z a) =ᶠ[𝓝 x] fun z => G z a := h.fun_comp (· a)
  simp only [PseudoRiemannian.jacobian, of_apply, partialDeriv, ha.fderiv_eq]

/-- If `F ∘ G` is the identity near `x`, the Jacobian matrices are inverse to each other. -/
theorem jacobian_mul_jacobian_of_inverse (h : ∀ᶠ y in 𝓝 x, F (G y) = y)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jacobian F (G x) * jacobian G x = 1 := by
  rw [← jacobian_comp hF hG, ← jacobian_id x]
  exact Filter.EventuallyEq.jacobian_eq h

/-- `adj DG = DF/det DF`, with `DF` taken at `G x`. -/
theorem adjugate_jacobian_of_inverse (h : ∀ᶠ w in 𝓝 x, F (G w) = w)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    (jacobian G x).adjugate = (jacobian F (G x)).det⁻¹ • jacobian F (G x) := by
  have h1 := jacobian_mul_jacobian_of_inverse h hF hG
  have h2 : jacobian G x * jacobian F (G x) = 1 := mul_eq_one_comm.1 h1
  have hd : (jacobian G x).det = (jacobian F (G x)).det⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, ← det_mul, h1, det_one]
  rw [← hd]
  calc (jacobian G x).adjugate
      = (jacobian G x).adjugate * (jacobian G x * jacobian F (G x)) := by rw [h2, Matrix.mul_one]
    _ = (jacobian G x).det • jacobian F (G x) := by
      rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Pulling back along `G` and then along `F` gives the field back where `G (F x) = x` nearby. -/
theorem pullCovector_pullCovector (E : (Fin n → ℝ) → Fin n → V) (h : ∀ᶠ y in 𝓝 x, G (F y) = y)
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    pullCovector F (pullCovector G E) x = E x := by
  have hx : G (F x) = x := h.self_of_nhds
  rw [pullCovector, pullCovector, hx, ← matVec_mul, ← transpose_mul,
    jacobian_mul_jacobian_of_inverse h hG hF, transpose_one, matVec_one]

theorem differentiableAt_jacobian (hF : ContDiffAt ℝ 2 F x) (a j : Fin n) :
    DifferentiableAt ℝ (fun y => jacobian F y a j) x :=
  differentiableAt_partialDeriv_of_contDiffAt (contDiffAt_pi.1 hF a) j

private theorem differentiableAt_matVec {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {v : (Fin n → ℝ) → Fin n → V} (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x)
    (hv : DifferentiableAt ℝ v x) : DifferentiableAt ℝ (fun y => matVec (M y) (v y)) x :=
  differentiableAt_pi.2 fun i => DifferentiableAt.fun_sum fun j _ =>
    (hM i j).smul (differentiableAt_pi.1 hv j)

theorem differentiableAt_pullCovector {E : (Fin n → ℝ) → Fin n → V} (hF : ContDiffAt ℝ 2 F x)
    (hE : DifferentiableAt ℝ E (F x)) : DifferentiableAt ℝ (pullCovector F E) x :=
  differentiableAt_matVec (fun i j => differentiableAt_jacobian hF j i)
    (hE.comp x (hF.differentiableAt two_ne_zero))

theorem differentiableAt_adjugate_jacobian {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {x : Fin 2 → ℝ}
    (hF : ContDiffAt ℝ 2 F x) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y => (jacobian F y).adjugate i j) x := by
  have h := differentiableAt_jacobian hF
  simp only [adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem differentiableAt_adjugate_jacobian_three {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => (jacobian F y).adjugate i j) x := by
  have h := differentiableAt_jacobian hF
  simp only [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem differentiableAt_pullDensity_two {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {D : (Fin 2 → ℝ) → Fin 2 → V} {x : Fin 2 → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hD : DifferentiableAt ℝ D (F x)) : DifferentiableAt ℝ (pullDensity F D) x :=
  differentiableAt_matVec (differentiableAt_adjugate_jacobian hF)
    (hD.comp x (hF.differentiableAt two_ne_zero))

theorem differentiableAt_pullDensity_three {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) → Fin 3 → V} {x : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hD : DifferentiableAt ℝ D (F x)) : DifferentiableAt ℝ (pullDensity F D) x :=
  differentiableAt_matVec (differentiableAt_adjugate_jacobian_three hF)
    (hD.comp x (hF.differentiableAt two_ne_zero))

/-- The curl of a pulled back covector field: `∇ × (Jᵀ E∘F) = adj J (∇ × E)∘F`. -/
theorem fieldCurl_pullCovector {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {E : (Fin 3 → ℝ) → Fin 3 → V}
    {x : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F x) (hE : DifferentiableAt ℝ E (F x)) :
    fieldCurl (pullCovector F E) x = matVec (jacobian F x).adjugate (fieldCurl E (F x)) := by
  have hF1 := hF.differentiableAt two_ne_zero
  have hEc : ∀ a, DifferentiableAt ℝ (fun y => E (F y) a) x := fun a =>
    (differentiableAt_pi.1 hE a).comp x hF1
  have key : ∀ i j : Fin 3, partialDeriv j (fun y => pullCovector F E y i) x
      = ∑ a, (partialDeriv j (fun y => jacobian F y a i) x • E (F x) a
        + jacobian F x a i • ∑ b, jacobian F x b j • partialDeriv b (fun z => E z a) (F x)) := by
    intro i j
    have h : (fun y => pullCovector F E y i) = fun y => ∑ a, jacobian F y a i • E (F y) a := rfl
    rw [h]
    refine (partialDeriv_sum fun a _ => (differentiableAt_jacobian hF a i).smul (hEc a)).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    have hc := partialDeriv_comp_map (f := fun z => E z a) (differentiableAt_pi.1 hE a) hF1 j
    rw [← hc, partialDeriv, fderiv_smul (differentiableAt_jacobian hF a i) (hEc a)]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      partialDeriv]
    rw [add_comm]
  have sym : ∀ a i j : Fin 3, partialDeriv j (fun y => jacobian F y a i) x
      = partialDeriv i (fun y => jacobian F y a j) x := fun a i j =>
    partialDeriv_comm_of_contDiffAt (contDiffAt_pi.1 hF a) j i
  funext i
  fin_cases i <;>
    simp only [fieldCurl, matVec, key, adjugate_fin_three, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, of_apply, cons_val', Matrix.cons_val, cons_val_fin_one]
  · rw [sym 0 2 1, sym 1 2 1, sym 2 2 1]
    module
  · rw [sym 0 0 2, sym 1 0 2, sym 2 0 2]
    module
  · rw [sym 0 1 0, sym 1 1 0, sym 2 1 0]
    module

/-- The transformation of the divergence, given that the rows of the adjugate matrix are free of
divergence. -/
private theorem fieldDiv_pullDensity {D : (Fin n → ℝ) → Fin n → V}
    (hF : DifferentiableAt ℝ F x) (hD : DifferentiableAt ℝ D (F x))
    (ha : ∀ i a, DifferentiableAt ℝ (fun y => (jacobian F y).adjugate i a) x)
    (hp : ∀ a, ∑ i, partialDeriv i (fun y => (jacobian F y).adjugate i a) x = 0) :
    fieldDiv (pullDensity F D) x = (jacobian F x).det • fieldDiv D (F x) := by
  have hDc : ∀ a, DifferentiableAt ℝ (fun y => D (F y) a) x := fun a =>
    (differentiableAt_pi.1 hD a).comp x hF
  have key : ∀ i, partialDeriv i (fun y => pullDensity F D y i) x
      = ∑ a, (partialDeriv i (fun y => (jacobian F y).adjugate i a) x • D (F x) a
        + ∑ b, (jacobian F x b i * (jacobian F x).adjugate i a)
            • partialDeriv b (fun z => D z a) (F x)) := by
    intro i
    have h : (fun y => pullDensity F D y i)
        = fun y => ∑ a, (jacobian F y).adjugate i a • D (F y) a := rfl
    rw [h]
    refine (partialDeriv_sum fun a _ => (ha i a).smul (hDc a)).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    have hc := partialDeriv_comp_map (f := fun z => D z a) (differentiableAt_pi.1 hD a) hF i
    have : ∑ b, (jacobian F x b i * (jacobian F x).adjugate i a)
          • partialDeriv b (fun z => D z a) (F x)
        = (jacobian F x).adjugate i a • partialDeriv i (fun y => D (F y) a) x := by
      rw [hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, mul_comm]
    rw [this, partialDeriv, fderiv_smul (ha i a) (hDc a)]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      partialDeriv]
    rw [add_comm]
  have h1 : ∑ i, ∑ a, partialDeriv i (fun y => (jacobian F y).adjugate i a) x • D (F x) a = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_smul, hp a, zero_smul]
  have h2 : ∑ i, ∑ a, ∑ b, (jacobian F x b i * (jacobian F x).adjugate i a)
        • partialDeriv b (fun z => D z a) (F x)
      = (jacobian F x).det • fieldDiv D (F x) := by
    have e : ∀ a b, ∑ i, jacobian F x b i * (jacobian F x).adjugate i a
        = if b = a then (jacobian F x).det else 0 := by
      intro a b
      rw [← Matrix.mul_apply, mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one,
        mul_zero]
    rw [Finset.sum_comm, fieldDiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, e, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [fieldDiv]
  simp only [key, Finset.sum_add_distrib]
  rw [h1, h2, zero_add]

/-- **Piola** in the plane: `∇ · (adj J D∘F) = det J (∇ · D)∘F`. -/
theorem fieldDiv_pullDensity_two {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {D : (Fin 2 → ℝ) → Fin 2 → V}
    {x : Fin 2 → ℝ} (hF : ContDiffAt ℝ 2 F x) (hD : DifferentiableAt ℝ D (F x)) :
    fieldDiv (pullDensity F D) x = (jacobian F x).det • fieldDiv D (F x) := by
  refine fieldDiv_pullDensity (hF.differentiableAt two_ne_zero) hD
    (differentiableAt_adjugate_jacobian hF) fun a => ?_
  have sym : ∀ b i j : Fin 2, partialDeriv j (fun y => jacobian F y b i) x
      = partialDeriv i (fun y => jacobian F y b j) x := fun b i j =>
    partialDeriv_comm_of_contDiffAt (contDiffAt_pi.1 hF b) j i
  fin_cases a <;>
    simp only [adjugate_fin_two, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, partialDeriv_neg]
  · rw [sym 1 1 0, add_neg_cancel]
  · rw [sym 0 1 0, neg_add_cancel]

/-- **Piola** in space: `∇ · (adj J D∘F) = det J (∇ · D)∘F`. -/
theorem fieldDiv_pullDensity_three {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) → Fin 3 → V} {x : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hD : DifferentiableAt ℝ D (F x)) :
    fieldDiv (pullDensity F D) x = (jacobian F x).det • fieldDiv D (F x) := by
  refine fieldDiv_pullDensity (hF.differentiableAt two_ne_zero) hD
    (differentiableAt_adjugate_jacobian_three hF) fun a => ?_
  have h := differentiableAt_jacobian hF
  have sym : ∀ b i j : Fin 3, partialDeriv j (fun y => jacobian F y b i) x
      = partialDeriv i (fun y => jacobian F y b j) x := fun b i j =>
    partialDeriv_comm_of_contDiffAt (contDiffAt_pi.1 hF b) j i
  have prod : ∀ (a b c d : Fin 3) (i : Fin 3),
      partialDeriv i (fun y => jacobian F y a b * jacobian F y c d) x
        = jacobian F x a b * partialDeriv i (fun y => jacobian F y c d) x
          + jacobian F x c d * partialDeriv i (fun y => jacobian F y a b) x := by
    intro a b c d i
    rw [partialDeriv, fderiv_fun_mul (h a b) (h c d)]
    rfl
  have sub : ∀ (a b c d e f g k : Fin 3) (i : Fin 3),
      partialDeriv i (fun y => jacobian F y a b * jacobian F y c d
          - jacobian F y e f * jacobian F y g k) x
        = partialDeriv i (fun y => jacobian F y a b * jacobian F y c d) x
          - partialDeriv i (fun y => jacobian F y e f * jacobian F y g k) x :=
    fun a b c d e f g k i => partialDeriv_sub ((h a b).mul (h c d)) ((h e f).mul (h g k))
  have add : ∀ (a b c d e f g k : Fin 3) (i : Fin 3),
      partialDeriv i (fun y => -(jacobian F y a b * jacobian F y c d)
          + jacobian F y e f * jacobian F y g k) x
        = -partialDeriv i (fun y => jacobian F y a b * jacobian F y c d) x
          + partialDeriv i (fun y => jacobian F y e f * jacobian F y g k) x := by
    intro a b c d e f g k i
    rw [partialDeriv_add ((h a b).fun_mul (h c d)).fun_neg ((h e f).fun_mul (h g k)),
      partialDeriv_neg]
  fin_cases a <;>
    simp only [adjugate_fin_three, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      of_apply, cons_val', Matrix.cons_val, cons_val_fin_one, sub, add, prod]
  · rw [sym 1 1 0, sym 2 2 0, sym 1 2 0, sym 2 1 0, sym 1 2 1, sym 2 2 1]
    ring
  · rw [sym 0 1 0, sym 2 2 0, sym 0 2 0, sym 2 1 0, sym 0 2 1, sym 2 2 1]
    ring
  · rw [sym 0 1 0, sym 1 2 0, sym 0 2 0, sym 1 1 0, sym 0 2 1, sym 1 2 1]
    ring

end PhysicsMath.Mathematics
